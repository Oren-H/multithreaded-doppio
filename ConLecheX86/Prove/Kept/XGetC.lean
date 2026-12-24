import ConLecheX86.Prove.Kept.View
import ConLecheX86.Prove.Kept.LmGetC
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp

namespace ConLecheX86.Prove.Kept.XGet

/-- S_OVL_N (R0 536): the overlay entries in use, `0` outside a phase. The joined `kr_x_get` reads it on
its miss path and probes `lm_get` only when it is nonzero. Spelled as the env cells spell it, so a caller can split it
out of `KCells` without a rewrite. -/
def OvlNCell (S : BitVec 64) (n : Nat) : SepProp := (S + 536#64) ↦₆₄ BitVec.ofNat 64 n

structure Args where
  t : XImg
  e : Bool
  f : Nat
  h : Nat
  n : Nat
  l : LImg

/-- The record slot of a call: memo 4 in the plain tower (the type that a term was accepted at) has slot 6 outside a phase, none inside one (`n` the overlay count); every
other pair has its slot whatever the phase (`XImg.xslot`). -/
def slotN (e : Bool) (f n : Nat) : Option Nat := if e = false ∧ f = 4 then (if n = 0 then some 6 else none) else XImg.xslot e f

def Args.sl (x : Args) : Option Nat := slotN x.e x.f x.n

/-- Slot `k` of the key's record, `0` when the key has none. -/
def getS (t : XImg) (k h : Nat) : Nat :=
  match t.find h with
  | none => 0
  | some i => t.recAt (hi32 (t.slot i)) k

/-- **`kr_x_get`'s answer at every memo number**: by the call's slot. -/
def ansN (x : Args) : Nat :=
  match x.sl with
  | none => 0
  | some k => if getS x.t k x.h ≠ 0 then getS x.t k x.h else if x.n ≠ 0 then x.l.get k x.h else 0

def ans (x : Args) : Nat :=
  match XImg.xslot x.e x.f with
  | none => 0
  | some k =>
    if x.t.get x.e x.f x.h ≠ 0 then x.t.get x.e x.f x.h
    else if x.n ≠ 0 then x.l.get k x.h else 0

/-- The memory a call hands over: `lm_get`'s own cells FIRST - `LCells` beside the generation's own `u32`
cell, exactly as `lmGetC.pre` has them - then the X-map and the X-records, the tower flag and the overlay
count. The T15 group leads so that the tail jump on the miss path hands the callee its pre without
reassociating anything; the conjuncts and their addresses are the same whatever the order. -/
def cells (S : BitVec 64) (x : Args) : SepProp :=
  (LCells S x.l ∗ ((S + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)) ∗
    (XCells S x.t ∗ TowerCell S x.e ∗ OvlNCell S x.n)

variable [XHost]

/-- **The contract of `kr_x_get` at every memo number.** -/
def xGetNC : Contract Args where
  pre x t := cells t.regs.r14.toBitVec x
  args x t := XOK x.t ∧ LOK x.l ∧ t.regs.rdi.toBitVec.toNat = x.h ∧ x.h < 2 ^ 32 ∧
    t.regs.rsi.toBitVec.toNat % 2 ^ 32 = x.f ∧ x.n < 2 ^ 64
  post x t s := ⌜s.regs.rax.toBitVec.toNat = ansN x⌝ ∗ cells t.regs.r14.toBitVec x
  acc x t := RdOK t.regs.r14.toBitVec 4096 ∧ RdOK x.t.mbase (8 * x.t.slots.length) ∧
    RdOK x.t.rbase (8 * x.t.recs.length) ∧ RdOK x.l.base (8 * x.l.ws.length)

theorem xGetNC_pre (x : Args) (t : MachineData) : xGetNC.pre x t = cells t.regs.r14.toBitVec x := rfl

/-- The contract of `kr_x_get` at the memos of the towers (not memo 4 of the plain one). `x.n < 2 ^ 64` is needed, not decoration: the overlay count is in the
machine only as the `u64` at `S + 536`, so without it a ghost `n = 2 ^ 64` would read as nonzero in `ans`
and as zero in the text. Every caller holds the same cell and so can supply it. -/
def xGetC : Contract Args where
  pre x t := cells t.regs.r14.toBitVec x
  args x t := XOK x.t ∧ LOK x.l ∧ t.regs.rdi.toBitVec.toNat = x.h ∧ x.h < 2 ^ 32 ∧
    t.regs.rsi.toBitVec.toNat % 2 ^ 32 = x.f ∧ x.n < 2 ^ 64 ∧ ¬ (x.e = false ∧ x.f = 4)
  post x t s := ⌜s.regs.rax.toBitVec.toNat = ans x⌝ ∗ cells t.regs.r14.toBitVec x
  acc x t := RdOK t.regs.r14.toBitVec 4096 ∧ RdOK x.t.mbase (8 * x.t.slots.length) ∧
    RdOK x.t.rbase (8 * x.t.recs.length) ∧ RdOK x.l.base (8 * x.l.ws.length)

theorem xGetC_pre (x : Args) (t : MachineData) :
    xGetC.pre x t = cells t.regs.r14.toBitVec x := rfl

omit [XHost] in
theorem ansN_eq {x : Args} (h : ¬ (x.e = false ∧ x.f = 4)) : ansN x = ans x := by
  have hs : x.sl = XImg.xslot x.e x.f := by unfold Args.sl slotN; rw [if_neg h]
  unfold ansN ans
  rw [hs]
  cases hx : XImg.xslot x.e x.f with
  | none => rfl
  | some k =>
    have hg : x.t.get x.e x.f x.h = getS x.t k x.h := by simp only [XImg.get, getS, hx]; rfl
    simp only [hg]

theorem ansN_want {x : Args} (he : x.e = false) (hf : x.f = 4) : ansN x = if x.n = 0 then getS x.t 6 x.h else 0 := by
  have hs : x.sl = if x.n = 0 then some 6 else none := by unfold Args.sl slotN; rw [if_pos ⟨he, hf⟩]
  unfold ansN
  rw [hs]
  by_cases hn : x.n = 0
  · simp only [hn, ↓reduceIte, ne_eq, not_true_eq_false]
    split
    · rfl
    · rename_i h; exact (Decidable.not_not.mp h).symm
  · simp only [hn, ↓reduceIte]

end ConLecheX86.Prove.Kept.XGet
