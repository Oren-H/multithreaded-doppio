import ConLecheX86Text.F2
import ConLecheX86.Prove.F11.Iota.FlagsAtMeets
import ConLecheX86.F2.Prove.F11.Iota.FlagsAtMeets
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.F2.Prove.F11.G4Callees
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
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Compose.Supply.Part229
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Supply ConLecheX86.Compose.Supply.Part229

open X86WP
open X86WP (XHost XInfixAt)

set_option maxRecDepth 1000000 in
theorem flags_at_placed_c2 [XHost] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_flags_at k) :
    XInfixAt ConLecheX86.Text.F2.fn.ib_flags_at k :=
  (show ConLecheX86.Text.F2.fn.ib_flags_at = ConLecheX86.Text.F2.fn.ib_flags_at from rfl) ▸ hk

theorem flags_proj_g_of_field [XHost] (T : F2.Prove.F11.TierI) (nd : Nat) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_flags_at k) :
    (F2.Prove.F11.Tbl.flagsProjG T
        ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nd).Meets 0
      (Kraken.Labels.label! "ib_flags_at") :=
  ConLecheX86.F2.Prove.F11.Iota.FlagsAt.flagsProjG_meets_checker2 T nd (flags_at_placed_c2 hk)

end ConLecheX86.F2.Compose.Supply.Part229
