import ConLecheX86.F2.Prove.F11.Iota.RecOfTele
import ConLecheX86Text.F2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.RecOf.Tele

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.RecOf
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Iota
variable [XHost] (T : TierI)

theorem code_eq_text : ConLecheX86.F2.Prove.F11.Iota.IotaRecOf.code ++ ConLecheX86.F2.Prove.F11.Iota.PiTele.code = ConLecheX86.Text.F2.fn.ib_iota_rec_of := by rfl

theorem ib_pi_tele_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_iota_rec_of k) :
    (piTeleC T).Meets 0 (Kraken.Labels.label! "ib_pi_tele") :=
  pt_meets_code T (XInfixAt.append_right (code_eq_text ▸ hk))

end ConLecheX86.F2.Prove.F11.Iota.RecOf.Tele
