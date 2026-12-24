import ConLecheX86.F2.Prove.F9.PinsC.ByteEnvMeets
import ConLecheX86.F2.Prove.Env.NameTestText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Env.Tests

namespace ConLecheX86.F2.Prove.F9.PinsC

variable [XHost]
variable (T : Tables2) {entry : Int64}
open ConLecheX86.Text.Version26
variable {k ks kp kl ke ki kz : Nat}

theorem nat_lit_ok_check (hk : XInfixAt fn.byte_env k) (hs : XInfixAt fn.nat_shape ks)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")) :
    (natLitC T).Meets 0 (Kraken.Labels.label! "nat_lit_ok") :=
  natLitC_of_eC T (nat_lit_ok_meets hk hs hef)

theorem lit_name_ok_check (hk : XInfixAt fn.byte_env k) (hl : XInfixAt fn.lit_shape_ok kl)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hE : ConLecheX86.F2.Prove.F9.PinEq.RO.eqeC.Meets 0 (Kraken.Labels.label! "pin_eqe")) :
    (litNameC T).Meets 0 (Kraken.Labels.label! "lit_name_ok") :=
  litNameC_of_eC T (lit_name_ok_meets hk hl hef hE)

theorem byte_arr_ok_check (hk : XInfixAt fn.byte_env k) (hs : XInfixAt fn.nat_shape ks)
    (hl : XInfixAt fn.lit_shape_ok kl)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hE : ConLecheX86.F2.Prove.F9.PinEq.RO.eqeC.Meets 0 (Kraken.Labels.label! "pin_eqe")) :
    (byteArrC T).Meets 0 (Kraken.Labels.label! "byte_arr_ok") :=
  byteArrC_of_eC T (byte_arr_ok_meets hk hs hl hef hE)

theorem byte_tower_ok_check (hk : XInfixAt fn.byte_env k) (hp : XInfixAt fn.env_find_proj kp)
    (he : XInfixAt fn.env_find ke) (hi : XInfixAt fn.ib_strip_pis ki) (hz : XInfixAt fn.lvl_zeroness kz) :
    (byteTowerC T).Meets 0 (Kraken.Labels.label! "byte_tower_ok") :=
  byteTowerC_of_eC T (byte_tower_ok_meets hk hp he hi hz)

end ConLecheX86.F2.Prove.F9.PinsC
