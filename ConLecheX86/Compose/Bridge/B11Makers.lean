import ConLecheX86.Compose.Bridge.B11Gen
import ConLecheX86.Prove.Store.GenMakersVC
import ConLecheX86.Prove.Store.MakersVC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Compose.Bridge.B11

variable [XHost]

/-- **`st_mk_sort`** in the tables form, at every reservation. -/
theorem mkSortVC_of_native {V : Tables} (G : GenPart V) {e : Int64} (h : MkSort.mkSortC.Meets 0 e) {d : Nat} :
    (mkSortVC V).Meets d e := by
  refine mkVC_of_genMaker G (c := MkSort.mkSortC) (fun t => .e (.sort t.regs.rdi.toBitVec.toNat))
    (fun st img g t => ⟨st, img, g, t.regs.rdi.toBitVec.toNat⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ he => he) (meets_any h d)
  · intro _ _; rfl
  · intro _; rfl
  · intro _ _ _ _; rw [sepConj_emp]; exact entails_refl _
  · intro _ _ _ _ hg hn; exact ⟨hg, hn, rfl⟩
  · intro _ _ _ _ hs hg he; exact ⟨hs, hg⟩
  · intro _ _ _ _ _; rw [sepConj_emp]; exact entails_refl _

/-- **`st_mk_const`** in the tables form, at every reservation. -/
theorem mkConstVC_of_native {V : Tables} (G : GenPart V) {e : Int64} (h : MkConst.mkConstC.Meets 0 e) {d : Nat} :
    (mkConstVC V).Meets d e := by
  refine mkVC_of_genMaker G (c := MkConst.mkConstC)
    (fun t => .e (.const t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat))
    (fun st img g t => ⟨st, img, g, t.regs.rdi.toBitVec.toNat, t.regs.rsi.toBitVec.toNat⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ he => he) (meets_any h d)
  · intro _ _; rfl
  · intro _; rfl
  · intro _ _ _ _; rw [sepConj_emp]; exact entails_refl _
  · intro _ _ _ _ hg hn; exact ⟨hg, hn.1, hn.2.1, hn.2.2, rfl, rfl⟩
  · intro _ _ _ _ hs hg he; exact ⟨hs, hg⟩
  · intro _ _ _ _ _; rw [sepConj_emp]; exact entails_refl _

/-- **`st_mk_fvar`** in the tables form, at every reservation. -/
theorem mkFVarVC_of_native {V : Tables} (G : GenPart V) {e : Int64} (h : MkFVar.mkFVarC.Meets 0 e) {d : Nat} :
    (mkFVarVC V).Meets d e := by
  refine mkVC_of_genMaker G (c := MkFVar.mkFVarC)
    (fun t => .e (.fvar t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat))
    (fun st img g t => ⟨st, img, g, t.regs.rdi.toBitVec.toNat, t.regs.rsi.toBitVec.toNat⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ he => he) (meets_any h d)
  · intro _ _; rfl
  · intro _; rfl
  · intro _ _ _ _; rw [sepConj_emp]; exact entails_refl _
  · intro _ _ _ _ hg hn; exact ⟨hg, hn, rfl, rfl⟩
  · intro _ _ _ _ hs hg he; exact ⟨hs, hg⟩
  · intro _ _ _ _ _; rw [sepConj_emp]; exact entails_refl _

/-- **`st_mk_llist`** in the tables form, for every list of level handles, at every reservation. -/
theorem mkLListVC_of_native {V : Tables} (G : GenPart V) {e : Int64} (h : MkLList.mkLListC.Meets 0 e) {d : Nat} :
    ∀ hs, (mkLListVC V hs).Meets d e := by
  intro hs
  refine mkVC_of_genMaker G (c := MkLList.mkLListC) (fun _ => .ls (hs.map (·.toNat)))
    (fun st img g _ => ⟨st, img, g, hs⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ he => he) (meets_any h d)
  · intro _ _; rfl
  · intro _; rfl
  · intro _ _ _ _; rw [sepConj_assoc]; exact entails_refl _
  · intro _ _ _ _ hg hn; exact ⟨hg, hn.1, hn.2⟩
  · intro _ _ _ _ hs hg he; exact ⟨hs, hg, he⟩
  · intro _ _ _ _ _; exact entails_refl _

/-- **`st_mk_let`** in the tables form, at every reservation. -/
theorem mkLetVC_of_native {V : Tables} (G : GenPart V) {e : Int64} (h : MkLet.mkLetC.Meets 0 e) {d : Nat} :
    (mkLetVC V).Meets d e := by
  refine mkVC_of_genMaker G (c := MkLet.mkLetC)
    (fun t => .e (.letE t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat))
    (fun st img g t => ⟨st, img, g, t.regs.rdi.toBitVec.toNat, t.regs.rsi.toBitVec.toNat,
      t.regs.rdx.toBitVec.toNat⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ he => he) (meets_any h d)
  · intro _ _; rfl
  · intro _; rfl
  · intro _ _ _ _; rw [sepConj_emp]; exact entails_refl _
  · intro _ _ _ _ hg hn; exact ⟨hg, hn.1, hn.2.1, hn.2.2, rfl, rfl, rfl⟩
  · intro _ _ _ _ hs hg he; exact ⟨hs, hg⟩
  · intro _ _ _ _ _; rw [sepConj_emp]; exact entails_refl _

/-- **`st_mk_proj`** in the tables form, at every reservation. -/
theorem mkProjVC_of_native {V : Tables} (G : GenPart V) {e : Int64} (h : MkProj.mkProjC.Meets 0 e) {d : Nat} :
    (mkProjVC V).Meets d e := by
  refine mkVC_of_genMaker G (c := MkProj.mkProjC)
    (fun t => .e (.proj t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat))
    (fun st img g t => ⟨st, img, g, t.regs.rdi.toBitVec.toNat, t.regs.rsi.toBitVec.toNat,
      t.regs.rdx.toBitVec.toNat⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ he => he) (meets_any h d)
  · intro _ _; rfl
  · intro _; rfl
  · intro _ _ _ _; rw [sepConj_emp]; exact entails_refl _
  · intro _ _ _ _ hg hn; exact ⟨hg, hn.1, hn.2.1, hn.2.2, rfl, rfl, rfl⟩
  · intro _ _ _ _ hs hg he; exact ⟨hs, hg⟩
  · intro _ _ _ _ _; rw [sepConj_emp]; exact entails_refl _

end ConLecheX86.Compose.Bridge.B11
