import ConLecheX86.F2.Prove.F9.DeclStepInl
import ConLecheX86.Hand.Prove.F9.DeclStepInlR
import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.Hand.F2.Prove.F9.M3RU5R

open Kraken.X64

namespace ConLecheX86.F2.Prove.Cap16.Inl

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms

variable {C : CoreI} {K : ColdI C}

theorem thmM_inlR {cvF2 : CValH} {v : Handle} {σ σ' : DS C} (h : thmMRF2 C K cvF2 v σ = .ok ((), σ')) :
    σ'.inl = σ.inl := by
  unfold thmMRF2 at h
  split at h
  next => cases h
  next σ1 h1 =>
    split at h
    next => cases h
    next σ2 h2 =>
      split at h
      next => cases h
      next σ3 h3 =>
        rw [ConLecheX86.Prove.Cap16.Inl.installH_inl h, ConLecheX86.Prove.Cap16.Inl.valueM_inlR h3,
          propM_inl h2, ConLecheX86.Prove.Cap16.Inl.checkConstantValM_inlR h1]

theorem indArmH_inlR {b : List CInfoH} {nP : Nat} {σ σ' : DS C} (h : indArmHRF2 C K b nP σ = .ok ((), σ')) :
    σ'.inl = σ.inl := by
  unfold indArmHRF2 at h
  split at h
  next => cases h
  next L Q c' _ =>
    dsimp only at h
    split at h
    next => cases h
    next σ₂ h2 =>
      cases h
      have e := ConLecheX86.Prove.Cap16.Inl.foldInstall_inl L _ σ₂ h2
      exact e

theorem kind_inlR {r : DeclH} {σ σ' : DS C}
    (h : (kindPartsHRF2 C K (indArmHRF2 C K)).kind r σ = .ok ((), σ')) : σ'.inl = σ.inl := by
  unfold KindParts.kind at h
  split at h <;> (simp only [kindPartsHRF2] at h; split at h) <;>
    first
      | (cases h; done)
      | exact ConLecheX86.Prove.Cap16.Inl.defnM_inlR (C := C) (K := K) (σ := markM C _ _ σ) h
      | exact thmM_inlR (C := C) (K := K) (σ := markM C _ _ σ) h
      | exact ConLecheX86.Prove.Cap16.Inl.opaqueM_inlR (C := C) (K := K) (σ := markM C _ _ σ) h
      | exact ConLecheX86.Prove.Cap16.Inl.axiomM_inlR h
      | exact ConLecheX86.Prove.Cap16.Inl.quotM_inl h
      | exact indArmH_inlR h

theorem declStep_theParts_inlR {front : ByteArray → ByteArray → Except Exit (DS C × List DeclH)} {r : DeclH}
    {σ σ' : DS C} (h : declStep (thePartsRF2 C K (indArmHRF2 C K) front) r σ = .ok ((), σ')) :
    σ'.inl = σ.inl := by
  obtain ⟨_, hg, hk, -, -, -⟩ := declStep_inv h
  exact (kind_inlR hk).trans (ConLecheX86.Prove.Cap16.Inl.pinC_inl hg)

theorem declStep_inlR {L2 : Lim2} {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room}
    {cap : Nat} {preB : ByteArray} {r : (ConLecheX86.F2.Link.theCheckerM3RU5R L2 rd room cap preB).Rec}
    {s s' : F2.Prove.F9.IfaceWhole.St L2}
    (h : ConLecheX86.Model.declStep (ConLecheX86.F2.Link.theCheckerM3RU5R L2 rd room cap preB) r s =
      .ok ((), s')) :
    s'.inl = s.inl :=
  declStep_theParts_inlR h

end ConLecheX86.F2.Prove.Cap16.Inl
