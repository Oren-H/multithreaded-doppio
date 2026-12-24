import ConLecheX86.F2.Prove.F9.RetopLink
import ConLecheX86.Hand.Model.ResolveMark
import ConLecheX86.Hand.M4a.MarkOK
import ConLecheX86.Hand.M4a.ArmLinksR
import ConLecheX86.Hand.F2.Model2.CopyR

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Arms ConLecheX86.Link

namespace ConLecheX86.F2.Link

theorem theLinksR {C : CoreI} {KOK : Env → Env → EnvV → C.CS → Prop} (K : ColdI C)
    (indArm : List CInfoH → Nat → AM C Unit)
    (front : ByteArray → ByteArray → Except Exit (DS C × List DeclH))
    (hC : CoreSpec C KOK) (hK : ColdSpec C KOK K) (hM : MarkOK C KOK) (hInd : IndOK C indArm KOK)
    (hFront : FrontOKRF2 C K indArm front KOK) :
    Links (thePartsRF2 C K indArm front) (theViewsRF2 C K indArm front KOK) := by
  refine links_of_kindLinks (K := kindPartsHRF2 C K indArm) rfl
    (theKindLinksRF2 C K indArm front hC hK hM hInd) hFront ?_ ?_ ?_ ?_
  · exact fun hI hp hx h => gateBefore_linkRF2 C K indArm front hC hK hI hp hx h
  · intro σ x hI hx h hs
    obtain ⟨P, hB⟩ := hI
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hx
    simp only [theViewsRF2, hd, hB.dec, Option.getD_some] at hs ⊢
    exact hK.strGateAfterH (hC.wf hB.kok) (hC.view hB.kok) hd h hs
  · intro σ x hI hx b' hb
    obtain ⟨P, hB⟩ := hI
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hx
    show b' = basisNamesOk (((C.store σ.core).decD x).getD dummyDecl)
    rw [hd, Option.getD_some]
    exact hK.basisNamesOkH (hC.wf hB.kok) hd hb
  · intro σ σ' x hI hp hx hk hb hf y hy
    obtain ⟨P, hB⟩ := hI
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hx
    have hbd : basisNamesOk d = true := (hK.basisNamesOkH (hC.wf hB.kok) hd hb).symm
    have hxt : (C.store σ.core).Ext (C.store σ'.core) := by
      have hk' : (kindPartsHRF2 C K indArm).kind x σ = .ok ((), σ') := hk
      unfold KindParts.kind at hk'
      cases x with
      | defnDecl cvF2 v hint => exact (defnM_linkS C K hC hK hM hB hp hd hk' hbd hf).choose_spec.2.2.2.1
      | thmDecl cvF2 v => exact (thmM_linkSF2 C K hC hK hM hB hp hd hk' hbd hf).choose_spec.2.2.2.1
      | opaqueDecl cvF2 v => exact (opaqueM_linkS C K hC hK hM hB hp hd hk' hbd hf).choose_spec.2.2.2.1
      | axiomDecl cvF2 => exact (axiomM_linkR C K hC hK hM hB hp hd hk' hbd hf).choose_spec.2.2.2.1
      | quotDecl k cvF2 => exact (quotM_link C K hC hK hB hp hd hk' hbd hf).choose_spec.2.2.2.1
      | indDecl b nP => exact (hInd b nP hB hp hd hk' hbd hf).choose_spec.2.2.2.1
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hy
    have he' := Kept.decD_ext hxt he
    refine ⟨by simp only [theViewsRF2, he', Option.isSome_some], ?_⟩
    simp only [theViewsRF2, he, he']

end ConLecheX86.F2.Link
