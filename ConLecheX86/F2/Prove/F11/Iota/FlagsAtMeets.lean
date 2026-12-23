import ConLecheX86.Prove.F11.Iota.FlagsAt
import ConLecheX86.Prove.F11.Iota.FlagsAtText
import ConLecheX86.F2.Prove.F11.Iota.FlagsAtForms
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F7.MajorIsProof
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Iota.FlagsAtMeets

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Iota.FlagsAt
open_if_ns ConLecheX86.Prove.F11.Iota.FlagsAt
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.FlagsAt

variable [XHost]

theorem code_eq_text_f2 : ConLecheX86.Prove.F11.Iota.FlagsAt.code = ConLecheX86.Text.F2.fn.ib_flags_at := by rfl

theorem core_meets_checker2 {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_flags_at k) :
    flagsAtCoreC.Meets 0 (Kraken.Labels.label! "ib_flags_at") :=
  flags_at_core_meets (k := k) (code_eq_text_f2 ▸ hk)

theorem flagsAtG_meets_checker2 {k : Nat} (T : TierI) (nd : Nat)
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_flags_at k) :
    (ConLecheX86.F2.Prove.F11.G2.flagsAtG T ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nd).Meets 0 (Kraken.Labels.label! "ib_flags_at") :=
  Forms.flags_at_g_meets_of_core T nd (core_meets_checker2 hk)

theorem flagsProjG_meets_checker2 {k : Nat} (T : TierI) (nd : Nat)
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_flags_at k) :
    (ConLecheX86.F2.Prove.F11.Tbl.flagsProjG T ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nd).Meets 0 (Kraken.Labels.label! "ib_flags_at") :=
  Forms.flags_proj_g_meets_of_core T nd (core_meets_checker2 hk)

end ConLecheX86.F2.Prove.F11.Iota.FlagsAt
