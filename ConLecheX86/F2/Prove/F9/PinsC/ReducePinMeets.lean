import ConLecheX86.F2.Prove.F9.PinsC.ReducePinBool
import ConLecheX86.F2.Prove.F9.PinsC.ReducePinNat
import ConLecheX86.F2.Prove.F9.PinsC.ReducePinValN
import ConLecheX86.F2.Prove.F9.PinsC.ReducePinApp
import ConLecheX86.F2.Prove.F9.PinsC.ReducePinId
import ConLecheX86.F2.Prove.F9.PinsC.ReducePin
import ConLecheX86.F2.Prove.F9.PinsC.InternHit
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.ArmsRead
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.ReducePinCuts
import ConLecheX86.F2.Prove.F9.PinsC.ReducePinIface
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F7.MajorIsProof
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.ReducePinAppR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.ReducePinAssemblyR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.ReducePinBoolR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.ReducePinCutsR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.ReducePinIdR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.ReducePinIfaceR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.ReducePinNatR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.ReducePinValNR
import ConLecheX86.F2.Prove.F9.PinsC.ReducePinText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F9.Arms

namespace ConLecheX86.F2.Prove.F9.PinsC.ReducePin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.ReducePin

variable [XHost] (A : ArmsIR)

/-- **`reduce_pin` meets `reducePinC A`** on every host that holds the blocks, at every placement `k`. -/
theorem reduce_pin_meets_code {k : Nat} (hk : XInfixAt code k) (T : Tables2)
    (hT : TablesKeep2 T) (hP : PinsCIR A T) (hfv : AtDeclR A)
    (hK : ∀ wk V ciF2 v, A.K.reducePinH wk V ciF2 v = NatPins.checkReducePinHF2 A.C V ciF2 ciF2.cv.name v)
    (hL : CoreLaws A.C) (hQM : MkQ T) (hR : RecFactsR A)
    (hPM : pinMatchesOC.Meets 0 (Kraken.Labels.label! "pin_matches"))
    (hEF : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hTG : (termGuardC T).Meets 0 (Kraken.Labels.label! "pin_term_guard"))
    (hD : (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq"))
    (hM : MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app")) :
    (reducePinCR A).Meets 0 (Kraken.Labels.label! "reduce_pin") :=
  have hNH : NameHitF2 := ConLecheX86.F2.Prove.F9.PinsC.internNameT_hitWF2
  have hEH : ExprHitF2 := ConLecheX86.F2.Prove.F9.PinsC.internExprT_hitWF2
  have H : RPHR A T := ⟨hT, hP, hfv, hK, hL, hQM, hR, hPM, hEF, hTG, hD, hM, hNH, hEH⟩
  Asm.reduce_pin_meets_of_regionsR A hk H (kr_entry_pfR hk H)
    (kr_stored_bool_pfR hk H) (krn_storedR hk H)
    (kr_find_bool_pfR hk H) (krn_findR hk H)
    (kr_guard_bool_pfR hk H) (krn_guardR hk H)
    (kr_val_bool_pfR hk H) (kr_val_nat_pfR hk H)
    (kr_app_bool_pfR hk H) (kr_app_nat_pfR hk H)
    (fun x R ra t => kr_id_bool_pfR hk H x R ra t hNH hEH)
    (fun x R ra t => kr_id_nat_pfR hk H x R ra t hNH hEH)

theorem reduce_pin_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.reduce_pin k) (T : Tables2)
    (hT : TablesKeep2 T) (hP : PinsCIR A T) (hfv : AtDeclR A)
    (hK : ∀ wk V ciF2 v, A.K.reducePinH wk V ciF2 v = NatPins.checkReducePinHF2 A.C V ciF2 ciF2.cv.name v)
    (hL : CoreLaws A.C) (hQM : MkQ T) (hR : RecFactsR A)
    (hPM : pinMatchesOC.Meets 0 (Kraken.Labels.label! "pin_matches"))
    (hEF : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hTG : (termGuardC T).Meets 0 (Kraken.Labels.label! "pin_term_guard"))
    (hD : (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq"))
    (hM : MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app")) :
    (reducePinCR A).Meets 0 (Kraken.Labels.label! "reduce_pin") :=
  reduce_pin_meets_code A (code_eq_text2 ▸ hk) T hT hP hfv hK hL hQM hR hPM hEF hTG hD hM

end ConLecheX86.F2.Prove.F9.PinsC.ReducePin
