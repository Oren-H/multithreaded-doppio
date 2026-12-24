import ConLecheX86.F2.Prove.F7.IotaCertsFull
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.IotaB.Certs

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.IotaB

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.iota_certs_full := by rfl

section Cuts

variable (V : KView) (K : EnvV → Nat → Bool → KnotH) [XHost]

theorem iota_certs_full_meets (n : Nat) {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.iota_certs_full k)
    (hkm : KnotMeets V K n) {ndl : Nat} (hndl : ndl + 80 ≤ cStackSlack)
    (hil : (instListK V ndl).Meets 0 (Kraken.Labels.label! "inst_list")) :
    (iotaCertsFullK V K n).Meets 0 (Kraken.Labels.label! "iota_certs_full") :=
  iotaCertsFull_meets_code V K (code_eq_text ▸ hk) n hkm hndl hil

end Cuts

end ConLecheX86.F2.Prove.F7.IotaB.Certs
