import ConLecheX86.F2.Prove.F11.Iota.RecOf
import ConLecheX86.F2.Prove.F11.Iota.RecOfTeleText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11 (ibAllocC)
open ConLecheX86.F2.Prove.F5.Spine (spineLenC2 spineFillC2)
open ConLecheX86.F2.Prove.F11.Iota.RecOfC

namespace ConLecheX86.F2.Prove.F11.Iota.RecOf

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota
variable [XHost] (T : TierI)

theorem ib_iota_rec_of_meets (L : F2.Prove.F11.Leaf.EnvLink T.V) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_iota_rec_of k) (nd nd1 nd2 : Nat) (h64 : 64 ≤ nd)
    (hnd1 : nd1 ≤ nd) (hnd2 : nd2 ≤ nd)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsl : spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hmf : (minorsFromC T 0).Meets 0 (Kraken.Labels.label! "ib_minors_from"))
    (hsp : (PA.stripPisKW T nd1).Meets 0 (Kraken.Labels.label! "ib_strip_pis"))
    (hdv : (dropVarsKWC T nd2).Meets 0 (Kraken.Labels.label! "ib_drop_vars")) :
    (iotaRecOfC T L nd).Meets 0 (Kraken.Labels.label! "ib_iota_rec_of") :=
  iro_meets_code T L (XInfixAt.append_left (ConLecheX86.F2.Prove.F11.Iota.RecOf.Tele.code_eq_text ▸ hk)) nd nd1 nd2 h64 hnd1 hnd2
    hal hsl hsf hmf hsp hdv

end ConLecheX86.F2.Prove.F11.Iota.RecOf
