import ConLecheX86.F2.Prove.F1.PsLines2List
import ConLecheX86.F2.Prove.F1.PsLines2Cuts

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Parse
open ConLecheX86.Link.Parse.Grow (Inv applyLineM_growsF2)
open ConLecheX86.F2.Prove.F1.Lines (lineStep)
open ConLecheX86.F2.Prove.F1.Masks (NTab Covers NamesOf)

namespace ConLecheX86.F2.Prove.F1.PsLines2

/-- What the table of level lists says of a text, its handle, its length and its mask. -/
def lgMask : LGT := fun p T t v n k => lgList p t v n ∧ Covers T k (NamesOf p.st v.toNat)

/-- The list's handle is a node. -/
theorem lgList_node {p : PState} (hp : p.st.WF) {t : BitVec 64} {v n : BitVec 32} (h : lgList p t v n) : ∃ w, p.st.node? v.toNat = some w := by
  obtain ⟨d, us, l, -, -, -, -, -, -, h7⟩ := h
  exact ⟨_, (hp.index _ _).mp h7⟩

/-- **The table of level lists stays right over a line.** -/
theorem lgMask_keep : LGKeep lgMask := by
  intro room p p' l hp h T T' hT t v n k hg
  refine ⟨lgList_keep hp h t v n hg.1, ?_⟩
  obtain ⟨w, hw⟩ := lgList_node hp.wf hg.1
  have hX : ConLecheX86.Model.Store.Ext p.st p'.st := by
    unfold lineStep at h
    cases hr : ConLeche.Frontend.lineRecord l with
    | none => rw [hr] at h; cases h
    | some r => rw [hr] at h; exact (applyLineM_growsF2 hp h).2.ext
  exact (hg.2.grow hT).ext hp.wf hX hw

/-- **A level list made by `st_mk_llist`**: one mask that covers every level of it. -/
theorem lcov_list {T : NTab} {st st' : Store} {us : List Handle} {h : Handle} {m : BitVec 32} (hwf : st.WF) (hu : ∀ u ∈ us, (st.decodeL u).isSome)
    (hi : st.internLsC2 us = some (h, st')) (hc : ∀ u ∈ us, Covers T m (NamesOf st u)) : Covers T m (NamesOf st' h) := by
  have hk : st.KidsOK (.ls us) := hu
  obtain ⟨-, hX, hN, -⟩ := ConLecheX86.Link.internC2_spec (v := .ls us) hwf hk hi
  by_cases hb : m.getLsbD 31 = true
  · exact .inl hb
  refine .inr fun n hn => ?_
  rcases (ConLecheX86.F2.Prove.F1.Masks.nameIn_node hN).mp hn with e | ⟨c, hcv, hnc⟩
  · cases e
  · have hpres := ConLecheX86.Link.kidsOK_present hk c (ConLecheX86.F2.Prove.F1.Masks.kidsU_kids hcv)
    obtain ⟨ent, he⟩ := Option.isSome_iff_exists.mp hpres
    have hnode : st.node? c = some ent.node := by unfold Store.node?; rw [he]; rfl
    exact ((hc c hcv).resolve_left hb) n (hnc.back hwf hX hnode)

end ConLecheX86.F2.Prove.F1.PsLines2
