import ConLecheX86.Compose.Views
import ConLecheX86.Prove.F9.ArmsIface
import ConLecheX86.Compose.TierF11
import ConLecheX86.Prove.F11.Iota.FlagsAtForms
import ConLecheX86.Prove.F11.G0.Contracts2
import ConLecheX86.Prove.F11.Drv.PushersSpec
import ConLecheX86.Prove.F11.Blk.ReadBlockC
import ConLecheX86.Prove.F11.Iota.ParamsOkIForm
import ConLecheX86.Prove.F11.Drv.CheckBlockSpec
import AsmRead
import ConLecheX86.Prove.F11.NestN.NctxForms
import ConLecheX86.Prove.F11.MentionsC
import ConLecheX86.Prove.F11.NestOccForms
import ConLecheX86Text.F11Nest2
import ConLecheX86.Prove.F11.RfvC
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.Prove.Walk.Wrap
import X86WP.Loop.Tactic
import X86WP.Mech.Conseq
import ConLecheX86.Prove.F11.RfvGoCuts
import ConLecheX86.Prove.Walk.LiftModel
import ConLecheX86.Prove.F11.RfvGoArm
import ConLecheX86.Prove.F11.RfvGoArm2
import ConLecheX86.Prove.F11.HoleM
import ConLecheX86.Prove.F11.RappC
import ConLecheX86.Prove.F11.RappsCode
import ConLecheX86.Prove.F11.RappGoREntry
import ConLecheX86.Prove.F11.PhCsM
import ConLecheX86.Prove.F11.DepthC
import ConLecheX86Text.F11Nroot1
import ConLecheX86Text.F11Nest1
import ConLecheX86Text.F11G0_1
import ConLecheX86.Prove.F11.NestState.Contracts
import ConLecheX86.Prove.F11.G4.P3SpecSF
import ConLecheX86.Prove.F11.G4.P4BlockSpec
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR10
import ConLecheX86.Prove.F11.Nest.Keeps158
import ConLecheX86.Compose.Bridge.RfvK
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G2.BoundE

open Kraken.X64

namespace ConLecheX86.F2.Compose.F11Edges.PartBound

open X86WP (XHost XInfixAt)

variable [XHost]

theorem edge_ib_check_block_tail__ib_check_boundE
    (f_ib_flags_at : ∀ (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_flags_at k →
      ∀ nd : Nat, (ConLecheX86.F2.Prove.F11.G2.flagsAtG T ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nd).Meets 0
        (Kraken.Labels.label! "ib_flags_at"))
    (T : ConLecheX86.F2.Prove.F11.TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_bound k) (nB : Nat)
    {k_fl : Nat} (p_ib_flags_at : XInfixAt ConLecheX86.Text.F2.fn.ib_flags_at k_fl)
    (hct : (ConLecheX86.F2.Prove.F11.G2.ctorsC T nB).Meets 0 (Kraken.Labels.label! "ib_check_ctors")) :
    (ConLecheX86.F2.Prove.F11.G2.Bound.boundEC T L ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nB).Meets 0
      (Kraken.Labels.label! "ib_check_bound") :=
  ConLecheX86.F2.Prove.F11.G2.Bound.ib_check_bound_meetsE T hk L
    ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView nB (f_ib_flags_at T p_ib_flags_at (144 + nB)) hct

end ConLecheX86.F2.Compose.F11Edges.PartBound
