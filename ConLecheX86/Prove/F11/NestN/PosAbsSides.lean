import ConLecheX86.Prove.F11.NestN.RootFlat
import ConLecheX86.Prove.F11.G2.Forms
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.Prove.F11.KCallees

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F11.NestN.PosAbs

open ConLecheX86.Prove.F11

/-! ## The group shapes -/

section Model

variable {σ : Type} [IndCtx σ]

/-- **Equal group shapes give equal flat lengths**: `css.flatten` and `oss.flatten` are as long when the groups are pairwise as long. -/
theorem flatten_len_of_shapes {α β : Type} {css : List (List α)} {oss : List (List β)}
    (hl : css.length = oss.length)
    (hg : ∀ i (h1 : i < css.length) (h2 : i < oss.length), (css[i]).length = (oss[i]).length) :
    css.flatten.length = oss.flatten.length := by
  rw [List.length_flatten, List.length_flatten]
  congr 1
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp only [List.getElem_map]
  exact hg i (by simpa using h1) (by simpa using h2)

end Model

/-! ## The CS array's entries as read-only records -/

/-- **Every CS entry is a run of the chunk `(C, cw)`**: the three words at `C + 24 j`, the low half of the second
the entry's field count (`CS_NF`). -/
theorem cs_inRO {C : BitVec 64} {cs : List (CValH × Nat)} {cw : List (BitVec 64)} {R : RO}
    (hc : (C, cw) ∈ R) (hrep : CsRep cs cw) :
    ∀ j (hj : j < cs.length), ∃ rec, InRO R (C + BitVec.ofNat 64 (24 * j)) rec ∧ rec.length = 3 ∧
      (lo32 rec 1).toNat = (cs[j]).2 := by
  intro j hj
  obtain ⟨hlen, hent⟩ := hrep
  have h3 : 3 * j + 3 ≤ cw.length := by rw [hlen]; omega
  have hrl : ((cw.drop (3 * j)).take 3).length = 3 := by
    simp only [List.length_take, List.length_drop]; omega
  refine ⟨(cw.drop (3 * j)).take 3, ?_, hrl, ?_⟩
  · unfold InRO
    refine ⟨(C, cw), hc, 3 * j, ?_, ?_, ?_⟩
    · show C + BitVec.ofNat 64 (24 * j) = C + BitVec.ofNat 64 (8 * (3 * j))
      rw [show 8 * (3 * j) = 24 * j by omega]
    · show 3 * j + ((cw.drop (3 * j)).take 3).length ≤ cw.length
      rw [hrl]; exact h3
    · show (cw.drop (3 * j)).take 3 = (cw.drop (3 * j)).take ((cw.drop (3 * j)).take 3).length
      rw [hrl]
  · have h := (hent j hj).2.2
    have hg : ((cw.drop (3 * j)).take 3).getD 1 0#64 = cw.getD (3 * j + 1) 0#64 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
      simp
    show (BitVec.setWidth 32 (((cw.drop (3 * j)).take 3).getD 1 0#64)).toNat = _
    rw [hg]
    exact h

variable [XHost]

/-- **The CS array as one read-only chunk**: its words `cw` (with `CsRep`, `CsLps` and the read permission) and
the chunk `(C, cw)`'s `ROCells`; `ROAcc [(C, cw)]` is the read permission. -/
theorem csRO_chunk (C : BitVec 64) (cs : List (CValH × Nat)) (Loc : BitVec 64 → List Handle → Prop) :
    CsRO C cs Loc ⊢ ∃∗ cw : List (BitVec 64), ⌜CsRep cs cw ∧ CsLps Loc cs cw ∧ ROAcc [(C, cw)]⌝ ∗
      ROCells [(C, cw)] := by
  unfold CsRO
  refine sepExists_elim fun cw => Entails.sepExists_right cw ?_
  refine Entails.pure_left fun h => Entails.pure_right
    ⟨h.1, h.2.1, (show RdOK C (8 * cw.length) ∧ True from ⟨h.2.2, trivial⟩)⟩ ?_
  show _ ⊢ (C ↦₆₄ᵣ* cw) ∗ emp
  rw [sepConj_emp]
  first | done | exact SepProp.entails_refl _

/-- **The chunk back as the `CsRO` cells** (after the call hands `ROCells` back). -/
theorem chunk_csRO (C : BitVec 64) (cs : List (CValH × Nat)) (Loc : BitVec 64 → List Handle → Prop)
    (cw : List (BitVec 64)) (hrep : CsRep cs cw) (hloc : CsLps Loc cs cw) (hacc : ROAcc [(C, cw)]) :
    ROCells [(C, cw)] ⊢ CsRO C cs Loc := by
  unfold CsRO
  refine Entails.sepExists_right cw
    (Entails.pure_right ⟨hrep, hloc, (show RdOK C (8 * cw.length) ∧ True from hacc).1⟩ ?_)
  show (C ↦₆₄ᵣ* cw) ∗ emp ⊢ _
  rw [sepConj_emp]
  first | done | exact SepProp.entails_refl _

/-! ## Both families for an `AbsA` ghost -/

end ConLecheX86.Prove.F11.NestN.PosAbs
