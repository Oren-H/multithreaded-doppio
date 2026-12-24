import ConLecheX86.F2.Prove.F11.Iota.MinorsFromLoop
import ConLecheX86.F2.Prove.F11.Iota.CodeText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.MinorsFrom

open_if_ns ConLecheX86.Prove.F11.Iota.MinorsFrom
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Iota
open ConLecheX86.Prove.F11.G4.P2 (wpS_sat_ex wpS_sat_pure wpS_sat_ent callEntry_r14' callEntry_rdi
  callEntry_rdi' callEntry_r15' end_any')
variable [XHost] (T : TierI)

theorem ib_minors_from_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_minors_from k)
    (nd : Nat)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hpt : (piTeleC T).Meets 0 (Kraken.Labels.label! "ib_pi_tele")) :
    (minorsFromXC T nd).Meets 0 (Kraken.Labels.label! "ib_minors_from") :=
  mf_meets_code T (code_eq_text ▸ hk) nd hal hsl hpt

end ConLecheX86.F2.Prove.F11.Iota.MinorsFrom

namespace ConLecheX86.F2.Prove.F11.Iota.MinorsFrom

open_if_ns ConLecheX86.Prove.F11.Iota.MinorsFrom
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

theorem ib_minors_from_meetsC [XHost] (T : TierI) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_minors_from k) (nd : Nat)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hpt : (piTeleC T).Meets 0 (Kraken.Labels.label! "ib_pi_tele")) :
    (minorsFromC T nd).Meets 0 (Kraken.Labels.label! "ib_minors_from") :=
  ib_minors_from_meets T hk nd hal hsl hpt

end ConLecheX86.F2.Prove.F11.Iota.MinorsFrom
