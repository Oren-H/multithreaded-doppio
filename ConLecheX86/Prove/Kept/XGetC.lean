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

/-- The contract of `kr_x_get`. `x.n < 2 ^ 64` is needed, not decoration: the overlay count is in the
machine only as the `u64` at `S + 536`, so without it a ghost `n = 2 ^ 64` would read as nonzero in `ans`
and as zero in the text. Every caller holds the same cell and so can supply it. -/
def xGetC : Contract Args where
  pre x t := cells t.regs.r14.toBitVec x
  args x t := XOK x.t ∧ LOK x.l ∧ t.regs.rdi.toBitVec.toNat = x.h ∧ x.h < 2 ^ 32 ∧
    t.regs.rsi.toBitVec.toNat % 2 ^ 32 = x.f ∧ x.n < 2 ^ 64
  post x t s := ⌜s.regs.rax.toBitVec.toNat = ans x⌝ ∗ cells t.regs.r14.toBitVec x
  acc x t := RdOK t.regs.r14.toBitVec 4096 ∧ RdOK x.t.mbase (8 * x.t.slots.length) ∧
    RdOK x.t.rbase (8 * x.t.recs.length) ∧ RdOK x.l.base (8 * x.l.ws.length)

theorem xGetC_pre (x : Args) (t : MachineData) :
    xGetC.pre x t = cells t.regs.r14.toBitVec x := rfl

theorem ans_of_n_zero (x : Args) (hn : x.n = 0) : ans x = x.t.get x.e x.f x.h := by
  unfold ans XImg.get
  cases h : XImg.xslot x.e x.f with
  | none => rfl
  | some k => simp only [hn]; split <;> simp_all

end ConLecheX86.Prove.Kept.XGet
