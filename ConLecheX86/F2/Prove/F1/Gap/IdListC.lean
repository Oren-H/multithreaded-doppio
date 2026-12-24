import ConLecheX86.F2.Prove.F1.Gap.FarOK
import ConLecheX86.Prove.F1.NatList
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model.Renum
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F1 (LineArgs LineInv line)
open ConLecheX86.Prove.F1.Apply (IdImg)
open ConLecheX86.Prove.F1.NatList (Args put Cells AccX numJ)
open ConLecheX86.Hand.Prove.F1.Far (FarImg FarCells)

namespace ConLecheX86.F2.Prove.F1.Gap

/-! ## The bytes of the line in the input's pieces -/

/-- Every stretch of `L` at `p` is read in the pieces. -/
def Spans (cs : Chunks) (p : BitVec 64) (L : List (BitVec 8)) : Prop :=
  ∀ c n, c + n ≤ L.length → readAt cs (p + BitVec.ofNat 64 c) n = some ((L.drop c).take n)

theorem Spans.drop {cs : Chunks} {p : BitVec 64} {L : List (BitVec 8)} (h : Spans cs p L) {c : Nat} (hc : c ≤ L.length) :
    Spans cs (p + BitVec.ofNat 64 c) (L.drop c) := by
  intro d n hd
  rw [List.length_drop] at hd
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, List.drop_drop]
  exact h (c + d) n (by omega)

theorem Spans.here {cs : Chunks} {p : BitVec 64} {L : List (BitVec 8)} (h : Spans cs p L) (n : Nat) (hn : n ≤ L.length) : readAt cs p n = some (L.take n) := by
  simpa using h 0 n (by omega)

/-! ## Two lists, element by element -/

/-- `P` holds of the two lists element by element. -/
inductive Pairs {α β : Type} (P : α → β → Prop) : List α → List β → Prop
  | nil : Pairs P [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : P a b → Pairs P as bs → Pairs P (a :: as) (b :: bs)

theorem Pairs.snoc {α β : Type} {P : α → β → Prop} {as : List α} {bs : List β} {a : α} {b : β} (h : Pairs P as bs) (h' : P a b) : Pairs P (as ++ [a]) (bs ++ [b]) := by
  induction h with
  | nil => exact .cons h' .nil
  | cons h1 _ ih => exact .cons h1 ih

theorem Pairs.length {α β : Type} {P : α → β → Prop} {as : List α} {bs : List β} (h : Pairs P as bs) : as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg (· + 1) ih

theorem Pairs.mono {α β : Type} {P P' : α → β → Prop} {as : List α} {bs : List β} (h : Pairs P as bs) (hp : ∀ a b, P a b → P' a b) : Pairs P' as bs := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (hp _ _ h1) ih

/-- Two functions that agree on the pairs give one list. -/
theorem Pairs.map_eq {α β γ : Type} {f : α → γ} {g : β → γ} {as : List α} {bs : List β} (h : Pairs (fun a b => f a = g b) as bs) : as.map f = bs.map g := by
  induction h with
  | nil => rfl
  | cons h1 _ ih => rw [List.map_cons, List.map_cons, h1, ih]

/-! ## The reader's state -/

/-- The state: the renumbering `m` of the stream's numbers, the same asked by places `r`, the id maps, the mark, the input's pieces, the list of far numbers. -/
structure Rd where
  m : RenMap
  r : RenMap
  ids : IdImg
  g : Bool
  cs : Chunks
  F : FarImg
  fs : Fars

/-- Its cells. -/
def Rd.cells (q : Rd) (S : BitVec 64) : SepProp := chunkCells q.cs ∗ GCells S q.ids q.g ∗ FarCells S q.F

/-- Its law. -/
def Rd.ok (q : Rd) : Prop := FarOK q.m q.r q.ids q.g q.cs q.F q.fs

/-- **The operand `u` of the kind `κ` stands at the place `v`.** -/
def Rd.stands (q : Rd) (κ u v : Nat) : Prop := Stands (renAt q.m κ) (renAt q.r κ) u v

variable [XHost]

/-- Its accesses. -/
def Rd.acc (q : Rd) (S : BitVec 64) : Prop := (∀ c ∈ q.cs, RdOK c.1 c.2.length) ∧ WrOK S 4096 ∧ q.F.acc

/-! ## One operand -/

/-- The ghost values of a call for an operand. -/
structure OpA where
  a : LineArgs
  κ : Nat
  q : Rd

/-- What a return gives: the number `v`, read off the line, stands at `rax`. -/
def OpRes (x : OpA) (rax rdx : BitVec 64) : Prop :=
  ∃ n v : Nat, rdx = x.a.p + BitVec.ofNat 64 n ∧ x.q.stands x.κ v rax.toNat ∧ n ≤ x.a.L.length ∧ 0x0A#8 ∉ x.a.L.take n ∧
    ConLeche.Json.parseNumber (line x.a.L) = some ((v : Int), (line x.a.L).drop n)

/-- **`ps_id` at an operand**: the state is given back as it was. -/
def opIdC : Contract OpA where
  pre x t := (x.a.p ↦ᵣ x.a.L) ∗ x.q.cells t.regs.r14.toBitVec
  args x t := t.regs.rdi.toBitVec = x.a.p ∧ LineInv x.a.L ∧ 1 ≤ x.κ ∧ x.κ ≤ 3 ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.κ ∧ x.q.ok ∧ Spans x.q.cs x.a.p x.a.L
  post x t _ := (x.a.p ↦ᵣ x.a.L) ∗ x.q.cells t.regs.r14.toBitVec
  res x t s := OpRes x s.regs.rax.toBitVec s.regs.rdx.toBitVec ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.r8 = t.regs.r8 ∧
    s.regs.r9 = t.regs.r9 ∧ s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK x.a.p x.a.L.length ∧ x.q.acc t.regs.r14.toBitVec

/-! ## A list of operands -/

structure ListA where
  x : Args
  κ : Nat
  q : Rd

/-- What a return gives, besides the cells: the array read, its numbers `xs`, for each of them its place in `ps`; the fuel used. -/
def ListRes (y : ListA) (rdx : BitVec 64) (ps : List Nat) (f : BitVec 64) : Prop :=
  ∃ (n : Nat) (xs : List Nat), rdx = y.x.p + BitVec.ofNat 64 n ∧ n ≤ y.x.L.length ∧ 0x0A#8 ∉ y.x.L.take n ∧
    ConLeche.Json.parseValue (line y.x.L) = some (.arr (xs.map numJ), (line y.x.L).drop n) ∧
    Pairs (y.q.stands y.κ) xs ps ∧ (∀ v ∈ ps, v < 2 ^ 64) ∧ y.x.top + ps.length ≤ y.x.LW.length ∧ f.toNat + (ps.length - 1) = y.x.fuel.toNat

/-- **The contract of `pi_natlist`** with the kind of its numbers in `rdx`. -/
def idListC : Contract ListA where
  pre y _ := (y.x.p ↦ᵣ y.x.L) ∗ y.q.cells y.x.S ∗ Cells y.x y.x.d0 y.x.d1 y.x.LW y.x.top y.x.fuel
  args y t := t.regs.rdi.toBitVec = y.x.p ∧ LineInv y.x.L ∧ t.regs.rsi.toBitVec = y.x.d ∧ t.regs.r14.toBitVec = y.x.S ∧ y.x.top ≤ y.x.LW.length ∧
    8 * y.x.LW.length < 2 ^ 64 ∧ 1 ≤ y.κ ∧ y.κ ≤ 3 ∧ t.regs.rdx.toBitVec.setWidth 32 = BitVec.ofNat 32 y.κ ∧ y.q.ok ∧ Spans y.q.cs y.x.p y.x.L
  post y _ s := ∃∗ ps : List Nat, ∃∗ f : BitVec 64, ⌜ListRes y s.regs.rdx.toBitVec ps f⌝ ∗
    ((y.x.p ↦ᵣ y.x.L) ∗ y.q.cells y.x.S ∗ Cells y.x (y.x.lb + BitVec.ofNat 64 (8 * y.x.top)) (BitVec.ofNat 64 ps.length) (put y.x.LW y.x.top ps) (y.x.top + ps.length) f)
  ends _ t a s := GiveUpAt t a s
  acc y _ := AccX y.x ∧ y.q.acc y.x.S

end ConLecheX86.F2.Prove.F1.Gap
