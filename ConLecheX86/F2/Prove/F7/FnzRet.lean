import ConLecheX86.F2.Prove.F7.FormerNeverZero
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aCode
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.KZero
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.FnzRet

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7.FnzFrame (ret_mem40)

namespace ConLecheX86.F2.Prove.F7.FormerNeverZero
open_if_ns ConLecheX86.Prove
open_if_ns ConLecheX86.Prove.F7.FormerNeverZero

section Ret

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **The return of `former_never_zero`** (`former_never_zero__out`), for either arm. -/
theorem ret_out40 {n : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) FNZB} {R : SepProp} {ra : Int64}
    {t st : MachineData} {b : BitVec 64}
    (v : Bool) (σ' : RState) (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ' : Nat)
    (hb : t.regs.rsp.toBitVec = b + 40#64) (hlo1 : x.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = b + 48#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : modelFNZ K n x.a x.fe x.e x.σ = .ok (v, σ') ∧ resB v σ' st.noMem ∧
      KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe x' σ' ∧ KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x' ∧ x.σ.store.Ext σ'.store ∧ φ' ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    {P : SepProp} (hm : st.dmem ⊨ P)
    (hP : P ⊢ ((b + 40#64) ↦₆₄ ra.toBitVec) ∗ ((b + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((b + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((b + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (b ↦₆₄ x.a.D) ∗ memRegion x.lo (b.toNat - x.lo.toNat) ∗
      KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x' ∗ KnotWords x.S x.lim φ' x.e ∗ x.a.vs.cells ∗ R) :
    (formerNeverZeroC W K n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  rw [outcomeCL]
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret (ConLecheX86.F2.Prove.F7.KView.withEnv W) v σ' x' φ' (by rw [hrsp, hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf hsaved hkept hres ?_
  rw [hb]
  exact ret_mem40 (by rw [← hb]; unfold cStackSlack at hlo1; lia) (SepProp.Satisfies.mono (SepProp.entails_trans hP
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _)))))))) hm)

end Ret

end ConLecheX86.F2.Prove.F7.FormerNeverZero
