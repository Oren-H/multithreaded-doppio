import ConLecheX86.F2.Prove.F7.IotaCaseAt
import ConLecheX86Text.Version29

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.IotaB.CaseAt

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.IotaB

theorem code_eq_text : code = ConLecheX86.Text.Version29.fn.iota_case_at := by rfl

theorem iota_case_at_meets [XHost] (K : EnvV → Nat → Bool → KnotH) (W : KView) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version29.fn.iota_case_at k) (n : Nat) (hX : ULExtraOK W)
    (hf : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hfnz : (formerNeverZeroC W K n).Meets 0 (Kraken.Labels.label! "former_never_zero")) :
    (iotaCaseAtK (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "iota_case_at") :=
  iota_case_at_meets_code W K (code_eq_text ▸ hk) n hX hf hfnz

end ConLecheX86.F2.Prove.F7.IotaB.CaseAt
