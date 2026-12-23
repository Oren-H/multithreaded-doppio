import ConLecheX86.F2.Prove.F9.Sg.TryRegsEntry
import ConLecheX86.F2.Prove.F9.Sg.TryRegsGuard
import ConLecheX86.F2.Prove.F9.Sg.TryRegsPins
import ConLecheX86.F2.Prove.F9.Sg.TryRegsTypes
import ConLecheX86.F2.Prove.F9.Sg.TryRegsCheck

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclAcc DeclCells DeclImg)
open ConLecheX86.Model.StrGate

namespace ConLecheX86.F2.Prove.F9.Sg

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

variable [XHost] (A : ArmsIR)

open Try in
/-- **`sg_try` meets `tryA A W S`**: for every call the routine returns, and `eax` is the answer of `gateTryHF2` on the
statements, the stored value with the variant's pin, the type pins and the proofs, the state being the model's. -/
theorem sg_try_meets {k : Nat} (hk : XInfixAt Try.code k) (W S : BitVec 64) {T : Tables2} (hP : PinsCIR A T)
    (hV : PinsVIR A T W) (hFL : DmCertCheck.FvLiftR A) (hGE : DivModPin.GrowsExt A)
    (hCG : (certGuardA A).Meets 0 (Kraken.Labels.label! "sg_cert_guard"))
    (hCC : (certCheckA A).Meets 0 (Kraken.Labels.label! "sg_cert_check"))
    (hTG : (tpGuardA A W).Meets 0 (Kraken.Labels.label! "dm_tp_guard"))
    (hTC : (tpCheckA A W).Meets 0 (Kraken.Labels.label! "dm_tp_check"))
    (hMG : (termGuardA A).Meets 0 (Kraken.Labels.label! "pin_term_guard"))
    (hD : (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq")) :
    (tryA A W S).Meets 0 (Kraken.Labels.label! "sg_try") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have ha : ArgOK A W S x t := argOK A W S hargs hacc hal
  exact (cuts A W S x R ra t).runs_label
    (fun
      | .entry => r_entry hk hV x R ra t ha
      | .cg σ g i => r_cg hk hV hFL hGE x R ra t ha hCG σ g i
      | .pins σ g => r_pins hk hP hV hFL hGE x R ra t ha hTG hMG σ g
      | .types σ g => r_types hk hP hV hFL x R ra t ha hTC hD σ g
      | .cc σ g i => r_cc hk hV hFL hGE x R ra t ha hCC σ g i)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ hmem

end

end ConLecheX86.F2.Prove.F9.Sg
