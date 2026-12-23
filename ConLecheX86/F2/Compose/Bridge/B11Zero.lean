import ConLecheX86.Compose.Bridge.B11Gen
import ConLecheX86.Prove.F10.ResetIds
import ConLecheX86.Prove.F10.Mk0
import ConLecheX86.F2.Compose.Bridge.B11Gen
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.F10.ResetIds

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Compose.Bridge.B11 (meets_any)

namespace ConLecheX86.F2.Compose.Bridge.B11

variable [XHost]

/-- **`st_mk_lzero` keeping the fresh word** (`mkVC2 ... [2]`), second form, at every view with a T_GEN part and
every reservation. -/
theorem mkLZeroVC2_of_native {V : Tables2} (G : GenPart V) {e : Int64}
    (h : ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC.Meets 0 e) {d : Nat} :
    (mkVC2 V (fun _ _ _ => True) (fun st _ => st.mkLZero2) [2]).Meets d e := by
  refine mkVC_of_genMaker G (c := ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC) (fun _ => .l .zero)
    (fun st img g _ => ⟨st, img, g⟩) (fun _ _ _ s => s.regs.rax.toBitVec.toNat)
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ he => he) (padsZero_fixed fun _ _ _ _ hi => hi) (meets_any h d)
  · intro _ _ _ _ hi; exact Or.inl hi
  · intro _; rfl
  · intro _ _ _ _; rw [sepConj_emp]; exact entails_refl _
  · intro _ _ _ _ hg _; exact hg
  · intro _ _ _ _ hs hg _; exact ⟨hs, hg⟩
  · intro _ _ _ _ _; rw [sepConj_emp]; exact entails_refl _

/-- **`st_mk_nanon` keeping the fresh word** (`mkVC2 ... [2]`), second form, at every view with a T_GEN part and
every reservation. -/
theorem mkNAnonVC2_of_native {V : Tables2} (G : GenPart V) {e : Int64}
    (h : ConLecheX86.F2.Prove.F10.Mk0.mkNAnonC.Meets 0 e) {d : Nat} :
    (mkVC2 V (fun _ _ _ => True) (fun st _ => st.mkNAnon2) [2]).Meets d e := by
  refine mkVC_of_genMaker G (c := ConLecheX86.F2.Prove.F10.Mk0.mkNAnonC) (fun _ => .n .anonymous)
    (fun st img g _ => ⟨st, img, g⟩) (fun _ _ _ s => s.regs.rax.toBitVec.toNat)
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ he => he) (padsZero_fixed fun _ _ _ _ hi => hi) (meets_any h d)
  · intro _ _ _ _ hi; exact Or.inl hi
  · intro _; rfl
  · intro _ _ _ _; rw [sepConj_emp]; exact entails_refl _
  · intro _ _ _ _ hg _; exact hg
  · intro _ _ _ _ hs hg _; exact ⟨hs, hg⟩
  · intro _ _ _ _ _; rw [sepConj_emp]; exact entails_refl _

end ConLecheX86.F2.Compose.Bridge.B11
