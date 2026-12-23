import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
namespace ConLecheX86.F2.Prove.F9.Arms
open_if_ns ConLecheX86.Prove.F9.Arms ConLecheX86.Prove.F9 ConLecheX86.Prove
variable [XHost] (A : ArmsIR)
/-- R copy of `amC_ret` (the marking resolve step). -/

theorem amC_retR {α β : Type} {sig : ASigR A α β} {m : AArgsR A α → Except Exit (β × DS A.C)} {x : AArgsR A α}
    {R : SepProp} {ra : Int64} {t st : MachineData} {v : β} {σ' : DS A.C} {g' : A.G}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hm : m x = .ok (v, σ')) (hres : sig.res v σ' st.noMem) (hg : A.Grows x.σ x.g σ' g')
    (hmem : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((ACellsR A x.S x.B x.d σ' g' ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) :
    (amCR A sig m).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  refine Satisfies.mono ?_ hmem
  refine sepConj_mono (pointsTo64_memRegion _ _) ?_
  rw [show memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 = emp from memRegion_zero _, emp_sepConj]
  refine sepConj_mono_left ?_
  simp only [amCR]
  refine entails_trans ?_ (sepExists_intro v)
  refine entails_trans ?_ (sepExists_intro (σ', g'))
  exact pure_intro ⟨hm, hres, hg⟩

end ConLecheX86.F2.Prove.F9.Arms
