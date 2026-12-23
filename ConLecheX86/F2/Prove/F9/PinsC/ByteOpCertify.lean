import ConLecheX86.F2.Prove.F9.PinsC.ByteOpEntry
import ConLecheX86.F2.Prove.F9.PinsC.ByteOpStored
import ConLecheX86.F2.Prove.F9.PinsC.ByteOpTyp
import ConLecheX86.F2.Prove.F9.PinsC.ByteOpSubst
import ConLecheX86.F2.Prove.F9.PinsC.ByteOpCert

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.Arms

namespace ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertify
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC

variable [XHost]

theorem byteOpCertify_meets_code (A : ArmsIR) (F : Wk → EnvV → CInfoH → WM A.C.CS Unit) {k : Nat} (T : Tables2)
    (hk : XInfixAt code k)
    (hK : ∀ wk V ci, F wk V ci = ByteOps.byteOpArmHF2 A.C V ci ci.cv.name)
    (hP : PinsCIR A T) (hB : ByteFacts) (hL : ConLecheX86.Prove.F9.PinsC.NatOpCertify.CoreLaws A.C)
    (hFL : NatOpCertify.FvLiftQ A)
    (hLNe : ∀ env : Env, litNameOk env uint8Name = uint8TyOk (env.find? uint8Name))
    (hBA : (byteArrC T).Meets 0 (Kraken.Labels.label! "byte_arr_ok"))
    (hNL : (natLitC T).Meets 0 (Kraken.Labels.label! "nat_lit_ok"))
    (hLN : (litNameC T).Meets 0 (Kraken.Labels.label! "lit_name_ok"))
    (hTW : (byteTowerC T).Meets 0 (Kraken.Labels.label! "byte_tower_ok"))
    (hEF : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hS : (substConst0C T).Meets 0 (Kraken.Labels.label! "subst_const0"))
    (hD : (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq")) :
    (byteOpCR A F).Meets 0 (Kraken.Labels.label! "byte_op_certify") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨cv, v, hh, hrec, -⟩ := hargs.2.2.1.2.2.2.2.2
  exact (cuts A F x cv v (byteOpNames.getD x.a.2 .anonymous) (byteOpEquations 0 (byteOpNames.getD x.a.2 .anonymous))
      R ra t).runs_label
    (fun
      | .entry => r_entry hk hP hB hFL hBA x cv v _ _ rfl hh hrec R ra t hargs hacc hal
      | .ofnat g fw => r_ofnat hk hP hB hFL hLNe hEF hNL hLN x cv v _ _ R ra t hargs hacc hal g fw
      | .tower g fw => r_tower hk hP hB hFL hEF hTW x cv v _ _ R ra t hargs hacc hal g fw
      | .stored g fw => r_stored hk hP hB x cv v _ _ hh hrec R ra t hargs hacc hal g fw
      | .typ g fw => r_typ hk hP hB x cv v _ _ rfl hh hrec R ra t hargs hacc hal g fw
      | .subst σ g ps fw => r_subst hk hP hB hL hS x cv v _ _ rfl hh hrec R ra t hargs hacc hal σ g ps fw
      | .cert σ1 σ g ps e fw => r_cert hk hK hL hFL hD x cv v _ _ rfl hh hrec R ra t hargs hacc hal σ1 σ g ps e fw)
    .entry rfl ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal⟩ hmem

end ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertify
