import ConLecheX86.Prove.F11.G4T.FieldsAgree
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.G4T.K53ESpec
import ConLecheX86.Prove.F11.G4T.ACallees

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.Prove.F11.G4T.FieldsAgree

open ConLecheX86.Prove.F11

variable (T : TierI)

namespace NodesE

open ConLecheX86.Prove.F11.G4T.ACallees
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s)

variable [XHost]

/-- The read copies of the CX words and the entries' table, with the NFS cells opened. -/
theorem cx_reads {c : Cx} {F : SepProp} {m : Mem 64} (h : m ⊨ c.cells ∗ F) :
    ∃ w : List (BitVec 64) × List (List (BitVec 64)), (w.1.length = c.es.length ∧ NfsW w.1 c.es w.2 ∧
      RdOK c.cx (8 * c.cw.length) ∧ RdOK (cxEs c.cw) (8 * w.1.length)) ∧
      m ⊨ ((c.cx ↦₆₄ᵣ* c.cw) ∗ ((cxEs c.cw ↦₆₄ᵣ* w.1) ∗ nfsOpenRO w.1 w.2)) ∗ (c.cells ∗ F) := by
  have h0 : m ⊨ ((c.cx ↦₆₄ᵣ* c.cw) ∗ NfsTblRO (cxEs c.cw) c.es) ∗
      (⌜RdOK c.cx (8 * c.cw.length) ∧ RdOK (cxKinds c.cw) (8 * c.kinds.length)⌝ ∗
        ShapeRO (cxP c.cw) c.hdr c.mws ∗ HsRO (cxFT c.cw) c.formerTys ∗ msRO (cxMS c.cw) c.ms ∗
        HsRO (cxFvs c.cw) c.fvs ∗ (cxKinds c.cw ↦₆₄ᵣ* c.kinds.map kindWord) ∗ F) :=
    Satisfies.mono (by simp only [Cx.cells]; xent) h
  have hrd : RdOK c.cx (8 * c.cw.length) :=
    (sat_pure_l (Satisfies.mono (show _ ⊢ ⌜RdOK c.cx (8 * c.cw.length) ∧
      RdOK (cxKinds c.cw) (8 * c.kinds.length)⌝ ∗ _ by xent) h0)).1.1
  have h1 : m ⊨ ((c.cx ↦₆₄ᵣ* c.cw) ∗ NfsTblRO (cxEs c.cw) c.es) ∗ (c.cells ∗ F) :=
    Satisfies.mono (sepConj_mono_right (by simp only [Cx.cells]; xent))
      (sat_dup ((ROPlain.pointsToWords64RO c.cx c.cw).sepConj (ro_NfsTblRO (cxEs c.cw) c.es)) h0)
  simp only [NfsTblRO] at h1
  rw [sepConj_assoc, sepExists_sepConj, sepConj_sepExists] at h1
  obtain ⟨hh, ⟨as, h1⟩, hk⟩ := h1
  have h2 : m ⊨ (⌜as.length = c.es.length ∧ RdOK (cxEs c.cw) (8 * as.length)⌝ ∗
      ((c.cx ↦₆₄ᵣ* c.cw) ∗ (cxEs c.cw ↦₆₄ᵣ* as) ∗ nfsCellsRO as c.es ∗ (c.cells ∗ F))) :=
    Satisfies.mono (by xent) ⟨hh, h1, hk⟩
  obtain ⟨⟨hl, hrt⟩, h2⟩ := sat_pure_l h2
  obtain ⟨nws, hnw, h3⟩ := nfs_open as c.es hl (Satisfies.mono (by xent) h2)
  exact ⟨(as, nws), ⟨hl, hnw, hrd, hrt⟩, Satisfies.mono (by xent) h3⟩

end NodesE

end ConLecheX86.Prove.F11.G4T.FieldsAgree
