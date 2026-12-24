import ConLecheX86.Compose.Bridge.B11Makers
import ConLecheX86.F2.Compose.Bridge.B11Gen
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.MkProjC2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Compose.Bridge.B11 (meets_any)

namespace ConLecheX86.F2.Compose.Bridge.B11

variable [XHost]

/-- **`st_mk_sort`** in the tables form, second form, at every reservation. -/
theorem mkSortVC_of_native {V : Tables2} (G : GenPart V) {e : Int64}
    (h : ConLecheX86.F2.Prove.Store.MkSort.mkSortC.Meets 0 e) {d : Nat} :
    (ConLecheX86.F2.Prove.Store.mkSortVC V).Meets d e := by
  refine mkVC_of_genMaker G (c := ConLecheX86.F2.Prove.Store.MkSort.mkSortC)
    (fun t => .e (.sort t.regs.rdi.toBitVec.toNat))
    (fun st img g t => ⟨st, img, g, t.regs.rdi.toBitVec.toNat⟩) (fun _ _ _ s => s.regs.rax.toBitVec.toNat)
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ he => he) (padsZero_fixed fun _ _ _ _ hi => hi) (meets_any h d)
  · intro _ _ _ _ hi; exact Or.inl hi
  · intro _; rfl
  · intro _ _ _ _; rw [sepConj_emp]; exact entails_refl _
  · intro _ _ _ _ hg hn; exact ⟨hg, hn, rfl⟩
  · intro _ _ _ _ hs hg _; exact ⟨hs, hg⟩
  · intro _ _ _ _ _; rw [sepConj_emp]; exact entails_refl _

/-- **`st_mk_const`** in the tables form, second form, at every reservation. -/
theorem mkConstVC_of_native {V : Tables2} (G : GenPart V) {e : Int64}
    (h : ConLecheX86.F2.Prove.Store.MkConst.mkConstC.Meets 0 e) {d : Nat} :
    (ConLecheX86.F2.Prove.Store.mkConstVC V).Meets d e := by
  refine mkVC_of_genMaker G (c := ConLecheX86.F2.Prove.Store.MkConst.mkConstC)
    (fun t => .e (.const t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat))
    (fun st img g t => ⟨st, img, g, t.regs.rdi.toBitVec.toNat, t.regs.rsi.toBitVec.toNat⟩)
    (fun _ _ _ s => s.regs.rax.toBitVec.toNat)
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ he => he) (padsZero_fixed fun _ _ _ _ hi => hi) (meets_any h d)
  · intro _ _ _ _ hi; exact Or.inl hi
  · intro _; rfl
  · intro _ _ _ _; rw [sepConj_emp]; exact entails_refl _
  · intro _ _ _ _ hg hn; exact ⟨hg, hn.1, hn.2.1, hn.2.2, rfl, rfl⟩
  · intro _ _ _ _ hs hg _; exact ⟨hs, hg⟩
  · intro _ _ _ _ _; rw [sepConj_emp]; exact entails_refl _

/-- What the guarded maker of a variable makes is what the unguarded one makes. -/
theorem mkFVar2_intern {st : Store} {i : Nat} {T h : Handle} {st' : Store} (hm : st.mkFVar2 i T = some (h, st')) :
    st.intern2 (.e (.fvar i T)) = some (h, st') := by
  unfold Store.mkFVar2 at hm
  split at hm
  · exact hm
  · cases hm

/-- **`st_mk_fvar`** in the tables form, second form, at every reservation. -/
theorem mkFVarVC_of_native {V : Tables2} (G : GenPart V) {e : Int64}
    (h : ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 e) {d : Nat} :
    (ConLecheX86.F2.Prove.Store.mkFVarVC V).Meets d e := by
  refine mkVC_of_genMaker G (c := ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC)
    (fun t => .e (.fvar t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat))
    (fun st img g t => ⟨st, img, g, t.regs.rdi.toBitVec.toNat, t.regs.rsi.toBitVec.toNat⟩)
    (fun _ _ _ s => s.regs.rax.toBitVec.toNat)
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ he => he) (padsZero_fixed fun _ _ _ _ hi => mkFVar2_intern hi) (meets_any h d)
  · intro _ _ _ _ hi; exact Or.inl (mkFVar2_intern hi)
  · intro _; rfl
  · intro _ _ _ _; rw [sepConj_emp]; exact entails_refl _
  · intro _ _ _ _ hg hn; exact ⟨hg, hn, rfl, rfl⟩
  · intro _ _ _ _ hs hg _; exact ⟨hs, hg⟩
  · intro _ _ _ _ _; rw [sepConj_emp]; exact entails_refl _

/-- **`st_mk_fvar_n`** in the tables form, second form, at every reservation: the entry for every number below `2^32`. -/
theorem mkFVarNVC_of_native {V : Tables2} (G : GenPart V) {e : Int64}
    (h : ConLecheX86.F2.Prove.Store.MkFVar.mkFVarNC.Meets 0 e) {d : Nat} :
    (ConLecheX86.F2.Prove.Store.mkFVarNVC V).Meets d e := by
  refine mkVC_of_genMaker G (c := ConLecheX86.F2.Prove.Store.MkFVar.mkFVarNC)
    (fun t => .e (.fvar t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat))
    (fun st img g t => ⟨st, img, g, t.regs.rdi.toBitVec.toNat, t.regs.rsi.toBitVec.toNat⟩)
    (fun _ _ _ s => s.regs.rax.toBitVec.toNat)
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ he => he) (padsZero_fixed fun _ _ _ _ hi => hi) (meets_any h d)
  · intro _ _ _ _ hi; exact Or.inl hi
  · intro _; rfl
  · intro _ _ _ _; rw [sepConj_emp]; exact entails_refl _
  · intro _ _ _ _ hg hn; exact ⟨hg, hn.1, hn.2, rfl, rfl⟩
  · intro _ _ _ _ hs hg _; exact ⟨hs, hg⟩
  · intro _ _ _ _ _; rw [sepConj_emp]; exact entails_refl _

/-- **`st_mk_let`** in the tables form, second form, at every reservation. -/
theorem mkLetVC_of_native {V : Tables2} (G : GenPart V) {e : Int64}
    (h : ConLecheX86.F2.Prove.Store.MkLet.mkLetC.Meets 0 e) {d : Nat} :
    (ConLecheX86.F2.Prove.Store.mkLetVC V).Meets d e := by
  refine mkVC_of_genMaker G (c := ConLecheX86.F2.Prove.Store.MkLet.mkLetC)
    (fun t => .e (.letE t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat))
    (fun st img g t => ⟨st, img, g, t.regs.rdi.toBitVec.toNat, t.regs.rsi.toBitVec.toNat,
      t.regs.rdx.toBitVec.toNat⟩)
    (fun _ _ _ s => s.regs.rax.toBitVec.toNat)
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ he => he) (padsZero_fixed fun _ _ _ _ hi => hi) (meets_any h d)
  · intro _ _ _ _ hi; exact Or.inl hi
  · intro _; rfl
  · intro _ _ _ _; rw [sepConj_emp]; exact entails_refl _
  · intro _ _ _ _ hg hn; exact ⟨hg, hn.1, hn.2.1, hn.2.2, rfl, rfl, rfl⟩
  · intro _ _ _ _ hs hg _; exact ⟨hs, hg⟩
  · intro _ _ _ _ _; rw [sepConj_emp]; exact entails_refl _

/-- **`st_mk_proj`** in the tables form, second form, at every reservation. -/
theorem mkProjVC_of_native {V : Tables2} (G : GenPart V) {e : Int64}
    (h : ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 e) {d : Nat} :
    (ConLecheX86.F2.Prove.Store.mkProjVC V).Meets d e := by
  refine mkVC_of_genMaker G (c := ConLecheX86.F2.Prove.Store.MkProj.mkProjC)
    (fun t => .e (.proj t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat))
    (fun st img g t => ⟨st, img, g, t.regs.rdi.toBitVec.toNat, t.regs.rsi.toBitVec.toNat,
      t.regs.rdx.toBitVec.toNat⟩)
    (fun _ _ _ s => s.regs.rax.toBitVec.toNat)
    ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ he => he) (padsZero_fixed fun _ _ _ _ hi => hi) (meets_any h d)
  · intro _ _ _ _ hi; exact Or.inl hi
  · intro _; rfl
  · intro _ _ _ _; rw [sepConj_emp]; exact entails_refl _
  · intro _ _ _ _ hg hn; exact ⟨hg, hn.1, hn.2.1, hn.2.2, rfl, rfl, rfl⟩
  · intro _ _ _ _ hs hg _; exact ⟨hs, hg⟩
  · intro _ _ _ _ _; rw [sepConj_emp]; exact entails_refl _

end ConLecheX86.F2.Compose.Bridge.B11
