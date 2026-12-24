import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.Whnf
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F7 (KView KArgs KRep KGeom KCells KPadsKept rmC)
open ConLecheX86.Prove.F7 (HD LiveE KnotWords)

namespace ConLecheX86.Hand.Prove.F7.WhnfCoreUaC

/-- The model of `whnf_core_ua(i, d)`: `unfold_def`'s model on `i`; on `some A`, the knot's `whnfCore false d A`. -/
noncomputable def uaH (k : KnotH) (fe : EnvV) (d : Nat) (i : Handle) : RM (Option Handle) := do
  match ← M3c.unfoldFusedHF2 fe i with
  | none => pure none
  | some A => some <$> k.whnfCore false d A

/-- The arguments: `rdi` the handle (zero-extended), `rdx` the depth, the handle a live expression node. -/
def uaRegs (σ : RState) (x : HD) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat = x.i ∧ t.regs.rdx.toBitVec.toNat = x.d ∧ LiveE σ.store x.i

/-- A round's compare: `S_FUEL` holds two. -/
theorem fuel_two {φ : Nat} (h : (BitVec.ofNat 64 φ).ult 2#64 = false) (h2 : φ < 2 ^ 64) : 2 ≤ φ := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h
  omega

/-- `S_FUEL` less a round. -/
theorem fuel_sub2 {φ : Nat} (h1 : 2 ≤ φ) (h2 : φ < 2 ^ 64) : BitVec.ofNat 64 φ - 2#64 = BitVec.ofNat 64 (φ - 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

section Contract

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The signature of the call: `uaRegs`, the answer `resOH` (0 for none, else a live handle), the stack need. -/
def uaSig (nua : Nat) : ConLecheX86.Prove.F7.KSig HD (Option Handle) :=
  { regs := uaRegs, res := ConLecheX86.Prove.F7.resOH, need := nua }

/-- **`whnf_core_ua` at rank `f`**: `rmC` of `uaH` over `K fe f e`, and a nonzero answer leaves `S_FUEL` at least
two below the call's: a round of the head reduction is two. -/
noncomputable def uaC (nua f : Nat) : Contract (KArgs V HD) :=
  { rmC V (uaSig nua) (fun x fe e => uaH (K fe f e) fe x.d x.i) f with
    post := fun a t s => ∃∗ v : Option Handle, ∃∗ σ' : RState, ∃∗ x' : ConLecheX86.F2.Prove.F7.KImg V, ∃∗ φ' : Nat,
      ⌜uaH (K a.fe f a.e) a.fe a.a.d a.a.i a.σ = .ok (v, σ') ∧ ConLecheX86.Prove.F7.resOH v σ' s ∧
        KRep V a.fe x' σ' ∧ KGeom V a.x x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ (v = none ∨ φ' + 2 ≤ a.φ) ∧
        KPadsKept a.σ.store σ'.store a.x.img x'.img⌝ ∗
      (KCells V a.S a.B x' ∗ KnotWords a.S a.lim φ' a.e ∗ (uaSig nua).xcells a.a ∗
        memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) }

end Contract

end ConLecheX86.Hand.Prove.F7.WhnfCoreUaC
