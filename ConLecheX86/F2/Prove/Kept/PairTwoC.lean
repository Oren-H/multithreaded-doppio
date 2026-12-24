import ConLecheX86.F2.Prove.Kept.PairFarC
import ConLecheX86.F2.Prove.Kept.PmPutWrite
import ConLecheX86.Prove.Kept.PmGetL

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Kept.Keep ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Kept (PairImg PairCells PairOK TowerCell)

namespace ConLecheX86.F2.Prove.Kept.PairTwo

open ConLecheX86.F2.Prove.Kept.PairHome ConLecheX86.F2.Prove.Kept.PairFar
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs fCells)
open ConLecheX86.F2.Prove.Kept.TypePut (FreshOK)

/-- **The pairs' table**: its sets, its second home, the map that the second home holds. -/
structure Two where
  p : PairImg
  h : HImg
  m : Std.HashMap Key Bool

/-- Its cells. -/
def Two.Cells (S : BitVec 64) (x : Two) : SepProp := PairCells S x.p ∗ HCells S x.h

/-- The low half of a way's value word: an answer and a tag below 4. An empty way has the word 0. -/
def LowOK (v : BitVec 64) : Prop := ∃ (r : Bool) (tag : Nat), tag < 4 ∧ v.toNat % 2 ^ 32 = r.toNat + 2 ^ 8 * tag

/-- **The table stands**: the sets' geometry, the second home and its map, every way's value word. -/
structure Two.OK (x : Two) : Prop where
  pair : PairOK x.p
  rel : HRel x.h x.m
  ways : ∀ o, o < 2 * x.p.n → LowOK (x.p.word (2 * o + 1))

/-! ## The look -/

/-- The first word of the set of a pair. -/
def Two.at (x : Two) (a b : Nat) : Nat := 4 * x.p.set a b

/-- The second way of the pair's set is the mark. -/
def Two.Marked (x : Two) (a b : Nat) : Prop := x.p.word (x.at a b + 2) = markW

instance (x : Two) (a b : Nat) : Decidable (x.Marked a b) := inferInstanceAs (Decidable (_ = _))

/-- **The look for a lasting entry**: 0, or the answer and one. -/
def Two.get (x : Two) (e : Bool) (a b : Nat) : Nat :=
  if x.p.get e a b = 0 ∧ x.Marked a b then farW x.m[(((a, b), e.toNat) : Key)]? else x.p.get e a b

/-- **The look for an entry of the present phase**: 0, or the answer and one. -/
def Two.getP (x : Two) (e : Bool) (a b : Nat) : Nat :=
  if x.p.getP e x.h.num a b = 0 ∧ x.Marked a b then farW x.m[(((a, b), 2 + e.toNat) : Key)]? else x.p.getP e x.h.num a b

/-! ## The put -/

/-- The pair that the second way holds: none where it is the mark. -/
def oldWay (k v : BitVec 64) : Option (Key × Bool) :=
  if k = markW then none else some (((k.toNat % 2 ^ 32, k.toNat / 2 ^ 32), v.toNat / 2 ^ 8 % 2 ^ 8), decide (v.toNat % 2 ^ 8 = 1))

/-- A value word with the number `n` in its upper half. -/
def numW (v : BitVec 64) (n : Nat) : BitVec 64 := putW v 4 .W32 (BitVec.ofNat 32 n)

/-- The sets once a second way of the running number is the mark. -/
def markAt (p : PairImg) (j n : Nat) : PairImg := { p with ws := (p.ws.set (j + 2) markW).set (j + 3) (numW (p.word (j + 3)) n) }

/-- The sets where the room is below two and the second way is the mark: the mark stays with the number 0, the new pair takes the first way. -/
def keepMark (p : PairImg) (a b : Nat) (v : BitVec 64) : PairImg :=
  let j := 4 * p.set a b
  { p with ws := ((p.ws.set (j + 3) (numW (p.word (j + 3)) 0)).set j (PairImg.key a b)).set (j + 1) v }

/-- **Behind a put** of the pair `k.1` with the tag `k.2`. -/
def PutPost (x : Two) (k : Key) (r : Bool) (x' : Two) : Prop :=
  let j := x.at k.1.1 k.1.2
  if stamp (x.p.word (j + 3)) = x.h.num then
    if x.h.room < 2 then
      x' = { x with p := if x.p.word (j + 2) = markW then keepMark x.p k.1.1 k.1.2 (valW r k.2 x.h.num) else PmPut.putV x.p k.1.1 k.1.2 (valW r k.2 x.h.num) }
    else
      let old := oldWay (x.p.word (j + 2)) (x.p.word (j + 3))
      HRel x'.h x'.m ∧ x'.m = put hBound (putOld x.m old) k r ∧ x'.h.num = x.h.num ∧ x'.h.base = x.h.base ∧ x'.p = markAt x.p j x.h.num
  else x' = { x with p := PmPut.putV x.p k.1.1 k.1.2 (valW r k.2 x.h.num) }

/-- **The number behind a put** is the one before. -/
theorem PutPost.num {x : Two} {k : Key} {r : Bool} {x' : Two} (h : PutPost x k r x') : x'.h.num = x.h.num := by
  unfold PutPost at h
  dsimp only at h
  split at h
  · split at h
    · rw [h]
    · exact h.2.2.1
  · rw [h]

/-- The number behind a put, as a caller asks it. -/
theorem PutPost.cap {x : Two} {k : Key} {r : Bool} {x' : Two} (h : PutPost x k r x') : NumCap x.h.num x'.h.num := Or.inl h.num

theorem keepMark_length (p : PairImg) (a b : Nat) (v : BitVec 64) : (keepMark p a b v).ws.length = p.ws.length := by
  unfold keepMark; simp only [List.length_set]

theorem putV_length (p : PairImg) (a b : Nat) (v : BitVec 64) : (PmPut.putV p a b v).ws.length = p.ws.length := by
  unfold PmPut.putV; simp only [List.length_set]

/-- **The geometry behind a put**: the sets' base and length, the second home's base and length. -/
theorem PutPost.geom {x : Two} {k : Key} {r : Bool} {x' : Two} (hx : HRel x.h x.m) (h : PutPost x k r x') :
    x'.p.base = x.p.base ∧ x'.p.ws.length = x.p.ws.length ∧ x'.h.base = x.h.base ∧ x'.h.ws.length = x.h.ws.length := by
  unfold PutPost at h
  dsimp only at h
  split at h
  · split at h
    · rw [h]
      refine ⟨?_, ?_, rfl, rfl⟩
      · dsimp only; split <;> rfl
      · dsimp only; split
        · exact keepMark_length _ _ _ _
        · exact putV_length _ _ _ _
    · refine ⟨by rw [h.2.2.2.2]; rfl, ?_, h.2.2.2.1, h.1.len.trans hx.len.symm⟩
      rw [h.2.2.2.2]; unfold markAt; rw [List.length_set, List.length_set]
  · rw [h]; exact ⟨rfl, putV_length _ _ _ _, rfl, rfl⟩

variable [XHost]

/-- The access facts: the state's words, the second home, the sets. -/
def Two.Acc (x : Two) (S : BitVec 64) : Prop := FarAcc x.h S ∧ WrOK x.p.base (8 * x.p.ws.length)

/-! ## `pm_get` -/

/-- The ghost values of a look: the table, the tower, the pair. -/
structure GetArgs where
  x : Two
  e : Bool
  a : Nat
  b : Nat

/-- `pm_get(rdi = a, rsi = b)`: 0, or the answer of the lasting entry of the present tower and one. Nothing is written. -/
def getC : Contract GetArgs where
  pre g t := g.x.Cells t.regs.r14.toBitVec ∗ TowerCell t.regs.r14.toBitVec g.e
  args g t := g.x.OK ∧ t.regs.rdi.toBitVec.toNat = g.a ∧ g.a < 2 ^ 32 - 1 ∧ t.regs.rsi.toBitVec.toNat % 2 ^ 32 = g.b
  post g t s := ⌜s.regs.rax.toBitVec.toNat = g.x.get g.e g.a g.b⌝ ∗ (g.x.Cells t.regs.r14.toBitVec ∗ TowerCell t.regs.r14.toBitVec g.e)
  acc g t := g.x.Acc t.regs.r14.toBitVec

/-! ## `pm_get_l` -/

/-- The ghost values of a look for a phase entry: the length of the overlay beside those of `pm_get`. -/
structure GetLArgs where
  x : Two
  e : Bool
  ovl : BitVec 64
  a : Nat
  b : Nat

/-- The answer: 0 where no overlay is in use. -/
def GetLArgs.ans (g : GetLArgs) : Nat := if g.ovl = 0#64 then 0 else g.x.getP g.e g.a g.b

/-- The cells of a call. -/
def GetLArgs.cells (S : BitVec 64) (g : GetLArgs) : SepProp := g.x.Cells S ∗ TowerCell S g.e ∗ ((S + 536#64) ↦₆₄ g.ovl)

/-- `pm_get_l(rdi = a, rsi = b)`: 0, or the answer of the present phase's entry of the present tower and one. Nothing is written. -/
def getLC : Contract GetLArgs where
  pre g t := g.cells t.regs.r14.toBitVec
  args g t := g.x.OK ∧ t.regs.rdi.toBitVec.toNat = g.a ∧ 1 ≤ g.a ∧ g.a < 2 ^ 32 - 1 ∧ t.regs.rsi.toBitVec.toNat = g.b ∧ g.b < 2 ^ 32
  post g t s := ⌜s.regs.rax.toBitVec.toNat = g.ans⌝ ∗ g.cells t.regs.r14.toBitVec
  acc g t := g.x.Acc t.regs.r14.toBitVec

/-! ## `pm_put` -/

/-- The ghost values of a put: `kr_fresh`'s (at the key `a`), the table, the tower, the pair, the answer. -/
structure PutArgs where
  fx : FArgs
  x : Two
  e : Bool
  a : Nat
  b : Nat
  r : Bool

/-- The store and its image behind the call, as `pm_put`'s calls of `kr_fresh` leave them. -/
def PutArgs.Post (g : PutArgs) (st' : Store) (img' : StoreImg2) : Prop := PmPut.Post ⟨g.fx, g.x.p, g.e, g.a, g.b, g.r, 0⟩ st' img'

/-- **The table behind the call**: a lasting entry where both keys' `F_NRES` bits are clear in the image behind; else a phase entry while an overlay is in use; else nothing. -/
def PutArgs.After (g : PutArgs) (img' : StoreImg2) (x' : Two) : Prop :=
  if nres img'.us g.a || nres img'.us g.b then (if g.fx.ovl = 0#64 then x' = g.x else PutPost g.x ((g.a, g.b), 2 + g.e.toNat) g.r x')
  else PutPost g.x ((g.a, g.b), g.e.toNat) g.r x'

/-- `pm_put(rdi = a, rsi = b, edx = the answer)`. The run may end inside `kr_fresh`. -/
def putC : Contract PutArgs where
  pre g t := fCells t.regs.r15.toBitVec t.regs.r14.toBitVec g.fx g.fx.img (t.regs.rsp.toBitVec - 48#64) ∗ (g.x.Cells t.regs.r14.toBitVec ∗ TowerCell t.regs.r14.toBitVec g.e)
  args g t := t.regs.rdi.toBitVec.toNat = g.a ∧ t.regs.rsi.toBitVec.toNat = g.b ∧ g.a < g.fx.img.us.length ∧ g.b < g.fx.img.us.length ∧ g.fx.img.us.length ≤ 2 ^ 32 ∧
    t.regs.rdx.toBitVec.toNat % 2 = g.r.toNat ∧ g.fx.h = g.a ∧ FreshOK g.fx ∧ (g.fx.st.decodeE g.b).isSome ∧ g.x.OK ∧ g.fx.lo.toNat + 64 ≤ t.regs.rsp.toBitVec.toNat
  post g t _ := ∃∗ st' : Store, ∃∗ y : StoreImg2 × Two, ⌜g.Post st' y.1 ∧ g.After y.1 y.2⌝ ∗
    (fCells t.regs.r15.toBitVec t.regs.r14.toBitVec g.fx y.1 (t.regs.rsp.toBitVec - 48#64) ∗ (y.2.Cells t.regs.r14.toBitVec ∗ TowerCell t.regs.r14.toBitVec g.e))
  ends _ t a s := GiveUpAt t a s
  acc g t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec g.fx.img ∧ StackArea g.fx.lo t.regs.rsp.toBitVec ∧ g.x.Acc t.regs.r14.toBitVec

end ConLecheX86.F2.Prove.Kept.PairTwo
