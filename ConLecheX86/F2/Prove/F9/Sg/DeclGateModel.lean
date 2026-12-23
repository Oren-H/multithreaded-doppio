import ConLecheX86.F2.Prove.F9.Sg.DeclGate
import ConLecheX86.F2.Prove.F9.Sg.StoresString
import ConLecheX86.M4a.StrGate

open Kraken.X64

open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Model.StrGate

namespace ConLecheX86.F2.Prove.F9.Sg

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9

/-- **`GateModel` from the parts' own gates.** -/
theorem gateModel_of [XHost] {A : ArmsIR}
    (hB : ∀ (σ : DS A.C) (r : DeclH), A.P.gateBefore r σ =
      pinC A.C (strGateBeforeHF2 A.C σ.pins σ.pst σ.inl (view σ) r) σ)
    (hA : ∀ (σ : DS A.C) (r : DeclH), A.P.gateAfter σ r = strGateAfterH (stOR A σ) (view σ) r) : GateModel A where
  before_no σ r env hw hV hd hs := by
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hd
    rw [storesStringH_eq hw hV.wk hd] at hs
    have e : strGateBeforeHF2 A.C σ.pins σ.pst σ.inl (view σ) r σ.core = .ok (σ.pst, σ.core) := by
      unfold strGateBeforeHF2
      simp only [show (A.C.store σ.core).decD r = some d from hd, hs, Bool.false_eq_true, ite_false]
    rw [hB]
    unfold pinC
    rw [e]
    rfl
  before_yes σ r env hw hV hd hs := by
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hd
    rw [storesStringH_eq hw hV.wk hd] at hs
    have e : strGateBeforeHF2 A.C σ.pins σ.pst σ.inl (view σ) r σ.core =
        strCertPinHF2 A.C σ.pins σ.pst σ.inl (view σ) σ.core := by
      unfold strGateBeforeHF2
      simp only [show (A.C.store σ.core).decD r = some d from hd, hs, ite_true]
    rw [hB]
    unfold pinC
    rw [e]
  after_no σ r env hw hV hd hs := by
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hd
    rw [storesStringH_eq hw hV.wk hd] at hs
    rw [hA]
    unfold strGateAfterH
    simp only [hd, hV.decode, hs, Bool.false_and, Bool.false_eq_true, ite_false]
  after_yes σ r env _ hV hd h1 h2 h3 h4 := by
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hd
    rw [hA]
    unfold strGateAfterH
    have hg : strGateOk env = true := by
      simp only [strGateOk, strLitStored, h1, h2, h3, h4, Bool.and_self]
    simp only [hd, hV.decode, hg, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]

end

end ConLecheX86.F2.Prove.F9.Sg
