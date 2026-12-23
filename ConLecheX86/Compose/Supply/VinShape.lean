import ConLecheX86.Prove.F11.Drv.TailFA
import ConLecheX86.Prove.F11.Drv.ROCoh
import ConLecheX86.Prove.F11.StreamKCheckC
import ConLecheX86.Prove.F11.Iota.FlagsAtForms

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.Compose.Supply.VinShape

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Drv (ShapeRd)
open ConLecheX86.Prove.F11.Iota.FlagsAt.Forms (fl_take fl_give shapeV_take inRO_take
  three_csEnd_le_of_shapeIn)

variable [XHost]

/-- **The SHAPE's three word lists, with the facts `shapeV.cells` asks of them**, out of the tail's own SHAPE
reading and the chunks' access facts. -/
theorem flView_flAcc_of_shapeRd {R : RO} {b : Blk} {a : BitVec 64} {p : BlockShape} (hacc : ROAcc R)
    (h : ShapeRd R b a p) :
    ∃ hdr mw cw, InRO R a hdr ∧ InRO R (shMembers hdr) mw ∧ InRO R (shCtors hdr) cw ∧
      FlView p hdr mw cw ∧ FlAcc a hdr mw cw := by
  obtain ⟨hdr, mw, cw, h1, h2, h3, hfv⟩ := ConLecheX86.Prove.F11.Drv.TailFA.faView_of_shapeRd h
  exact ⟨hdr, mw, cw, h1, h2, h3, hfv,
    ConLecheX86.Prove.F11.Drv.BlockFlagsCheck.InRO.rd hacc h1,
    ConLecheX86.Prove.F11.Drv.BlockFlagsCheck.InRO.rd hacc h2,
    ConLecheX86.Prove.F11.Drv.BlockFlagsCheck.InRO.rd hacc h3⟩

theorem vIn_take_shapeV_of_shapeRd {R : RO} {b : Blk} {a : BitVec 64} {p : BlockShape} (hacc : ROAcc R)
    (h : ShapeRd R b a p) :
    ROCells R ⊢ shapeV.cells p a ∗ ROCells R := by
  obtain ⟨hdr, mw, cw, h1, h2, h3, hfv, hfa⟩ := flView_flAcc_of_shapeRd hacc h
  exact shapeV_take h1 h2 h3 hfv hfa

omit [XHost] in
/-- **A read-only run beside the chunks, at an address they hold, of their length, is theirs.** The heap step of
`VIn`'s second entailment. -/
theorem words_eq_of_cells {R : RO} {a : BitVec 64} {ws ws0 : List (BitVec 64)} {G : SepProp} {h : Heap}
    (hh : (((a ↦₆₄ᵣ* ws) ∗ (ROCells R ∗ G))).holds h) (hin : InRO R a ws0)
    (hlen : ws.length = ws0.length) :
    ws = ws0 := by
  apply List.ext_getElem hlen
  intro j hj hj0
  apply ConLecheX86.Prove.F11.Drv.ROCohProof.word_of_bytes
  intro k hk
  have h1 := (ConLecheX86.Prove.F11.Drv.ROCohProof.CellAt.left
    (ConLecheX86.Prove.F11.Drv.ROCohProof.cellAt_words ws a j hj k hk)) h hh
  have h2 := (ConLecheX86.Prove.F11.Drv.ROCohProof.CellAt.right
    (ConLecheX86.Prove.F11.Drv.ROCohProof.CellAt.left
      (ConLecheX86.Prove.F11.Drv.ROCohProof.cellAt_run hin j hj0 k hk))) h hh
  rw [h1] at h2
  exact HeapCell.ro.inj (Option.some.inj h2)

omit [XHost] in
/-- The first run in front, the chunks next. -/
theorem perm_fst (A B C D : SepProp) : ((A ∗ (B ∗ C)) ∗ D) = (A ∗ (D ∗ (B ∗ C))) := by
  rw [sepConj_assoc, sepConj_comm (B ∗ C) D]

omit [XHost] in
/-- The second run in front, the chunks next. -/
theorem perm_snd (A B C D : SepProp) : ((A ∗ (B ∗ C)) ∗ D) = (B ∗ (D ∗ (A ∗ C))) := by
  rw [sepConj_assoc, sepConj_assoc B C D, sepConj_left_comm A B (C ∗ D),
    ← sepConj_assoc A C D, sepConj_comm (A ∗ C) D]

omit [XHost] in
/-- The third run in front, the chunks next. -/
theorem perm_thd (A B C D : SepProp) : ((A ∗ (B ∗ C)) ∗ D) = (C ∗ (D ∗ (A ∗ B))) := by
  rw [sepConj_assoc, sepConj_assoc B C D, sepConj_left_comm B C D,
    sepConj_left_comm A C (B ∗ D), ← sepConj_assoc A B D, sepConj_comm (A ∗ B) D]

/-- **THE SECOND HALF OF `VIn shapeV`**: whatever three word lists a heap offers as `shapeV`'s cells beside the
chunks, they are the chunks' own records - the header and the member array by their pinned lengths, the CS array
by `FlTight` and the drivers' `MsEntry.cbound` - so the chunks absorb them again. From the SHAPE record the
drivers read out of the chunks; no access fact is needed in this direction. -/
theorem vIn_give_shapeV_of_shapeIn {R : RO} {pa : BitVec 64} {p : BlockShape}
    {hdr0 mw0 cw0 : List (BitVec 64)} (hs : ConLecheX86.Prove.F11.Drv.ShapeIn R pa p hdr0 mw0 cw0) :
    shapeV.cells p pa ∗ ROCells R ⊢ ROCells R := by
  have hcs : 3 * csEnd p mw0 ≤ cw0.length := three_csEnd_le_of_shapeIn hs
  have h3' : InRO R (shCtors hdr0) (cw0.take (3 * csEnd p mw0)) := inRO_take hs.cwIn
  show ((∃∗ hdr : List (BitVec 64), ∃∗ mw : List (BitVec 64), ∃∗ cw : List (BitVec 64),
      ⌜FlView p hdr mw cw ∧ FlAcc pa hdr mw cw ∧ FlTight p mw cw⌝ ∗ flCells pa hdr mw cw) ∗ ROCells R)
    ⊢ ROCells R
  rw [sepExists_sepConj]
  refine sepExists_elim fun hdr => ?_
  rw [sepExists_sepConj]
  refine sepExists_elim fun mw => ?_
  rw [sepExists_sepConj]
  refine sepExists_elim fun cw => ?_
  rw [sepConj_assoc]
  refine pure_elim fun hpure => ?_
  obtain ⟨hv, -, ht⟩ := hpure
  intro h hH
  have hhdr : hdr0 = hdr := by
    have hH' := hH
    rw [show flCells pa hdr mw cw ∗ ROCells R
        = ((pa ↦₆₄ᵣ* hdr) ∗ (ROCells R ∗ (((shMembers hdr) ↦₆₄ᵣ* mw) ∗ ((shCtors hdr) ↦₆₄ᵣ* cw))))
      from perm_fst _ _ _ _] at hH'
    exact (words_eq_of_cells hH' hs.hdrIn (by rw [hv.hlen, hs.hlen])).symm
  subst hhdr
  have hmw : mw0 = mw := by
    have hH' := hH
    rw [show flCells pa hdr0 mw cw ∗ ROCells R
        = (((shMembers hdr0) ↦₆₄ᵣ* mw) ∗ (ROCells R ∗ ((pa ↦₆₄ᵣ* hdr0) ∗ ((shCtors hdr0) ↦₆₄ᵣ* cw))))
      from perm_snd _ _ _ _] at hH'
    exact (words_eq_of_cells hH' hs.mwIn (by rw [hv.nctors.1, hs.mlen])).symm
  subst hmw
  have hcw : cw = cw0.take (3 * csEnd p mw0) := by
    have hH' := hH
    rw [show flCells pa hdr0 mw0 cw ∗ ROCells R
        = (((shCtors hdr0) ↦₆₄ᵣ* cw) ∗ (ROCells R ∗ ((pa ↦₆₄ᵣ* hdr0) ∗ ((shMembers hdr0) ↦₆₄ᵣ* mw0))))
      from perm_thd _ _ _ _] at hH'
    refine words_eq_of_cells hH' h3' ?_
    show cw.length = _
    rw [show cw.length = 3 * csEnd p mw0 from ht, List.length_take]
    omega
  subst hcw
  rw [sepConj_comm] at hH
  exact fl_give hs.hdrIn hs.mwIn h3' h hH

/-- **`VIn shapeV` AT THE TAIL'S OWN SHAPE READING** (the field's side condition at `shapeV`, both entailments):
from `ShapeRd R b pa p` and the chunks' access facts `ROAcc R`. -/
theorem vIn_shapeV_of_shapeRd {R : RO} {b : Blk} {pa : BitVec 64} {p : BlockShape} (hacc : ROAcc R)
    (h : ShapeRd R b pa p) :
    ConLecheX86.Prove.F11.StreamKCheck.VIn shapeV R p pa := by
  refine ⟨vIn_take_shapeV_of_shapeRd hacc h, ?_⟩
  obtain ⟨hdr, mw, cw, hs, -⟩ := h
  exact vIn_give_shapeV_of_shapeIn hs

end ConLecheX86.Compose.Supply.VinShape
