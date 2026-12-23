import ConLecheX86.F2.Prove.Kept.PmGetLC
import ConLecheX86.Prove.Kept.PmGetL
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Kept.PmGetL

/-- The code proof's ghost of a call. -/
def toLen (x : Args) : ConLecheX86.Prove.Kept.PmGetL.Args := ⟨x.p, x.e, x.ovl.toNat, x.gen, x.a, x.b⟩

theorem ans_eq (x : Args) : ConLecheX86.Prove.Kept.PmGetL.ans (toLen x) = ans x := by
  unfold ConLecheX86.Prove.Kept.PmGetL.ans ans toLen
  by_cases h : x.ovl = 0#64
  · simp only [h, BitVec.toNat_ofNat, Nat.zero_mod, ↓reduceIte]
  · have h' : x.ovl.toNat ≠ 0 := fun h0 => h (BitVec.eq_of_toNat_eq h0)
    simp only [h, h', ↓reduceIte]

variable [XHost]

/-- The two contracts have the same cells. -/
theorem cells_eq (x : Args) (t : MachineData) :
    ConLecheX86.Prove.Kept.PmGetL.pmGetLC.pre (toLen x) t = cells t.regs.r14.toBitVec x := by
  rw [ConLecheX86.Prove.Kept.PmGetL.pmGetLC_pre]
  unfold cells ConLecheX86.Prove.Kept.PmGetL.OvlWords toLen
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **`pm_get_l` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem pm_get_l_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.Prove.Kept.PmGetL.code k) :
    pmGetLC.Meets 0 (Kraken.Labels.label! "pm_get_l") := by
  refine Contract.Meets.refine (ConLecheX86.Prove.Kept.PmGetL.pmGetL_meets_code hk) ?_
  intro x t _ _ hargs hacc _
  obtain ⟨hok, hv, hg, h1, h2, h3, h4, h5⟩ := hargs
  refine ⟨toLen x, emp, ?_, ⟨hok, fun j hj hw => ⟨(hv j hj hw).1, (hv j hj hw).2.2⟩, h1, h2, h3, h4, h5, x.ovl.isLt, hg⟩,
    hacc, ?_, fun _ h => h, fun _ _ h => h⟩
  · rw [sepConj_emp, cells_eq]
    exact Entails.refl _
  · intro s
    rw [sepConj_emp]
    show (⌜s.regs.rax.toBitVec.toNat = ConLecheX86.Prove.Kept.PmGetL.ans (toLen x)⌝ ∗
      ConLecheX86.Prove.Kept.PmGetL.pmGetLC.pre (toLen x) t.noMem) ⊢ _
    rw [ans_eq, cells_eq]
    exact Entails.refl _

end ConLecheX86.F2.Prove.Kept.PmGetL
