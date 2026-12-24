import ConLecheX86Text.Version37
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Supply.ArmsAtMap
import ConLecheX86.F2.Compose.Bridge.CcvArmsAM
import ConLecheX86.F2.Compose.Placed3C16.Part1
import ConLecheX86.F2.Prove.F5.HasLooseBVarStated2
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.F2.Compose.Supply.ArmsAtMapText

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.ValueM (MapAt)
open ConLecheX86.F2.Compose.Supply.ArmsAtMap (armsAt)

namespace ConLecheX86.F2.Compose.Supply.HlbMapC16

theorem p_has_loose_bvar : ConLecheX86.Text.F2.fn.has_loose_bvar <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3C16.inf3_has_loose_bvar

variable {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro]

include ro

theorem hlb_at (P : MapAt) (n : Nat) :
    (ConLecheX86.F2.Prove.F9.Arms.hlbCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) p_has_loose_bvar
  exact ConLecheX86.F2.Compose.Bridge.CcvArmsAM.hlb_bridge _ P.M _ P.is
    (ConLecheX86.F2.Prove.F5.HLB.has_loose_bvar_in_meets_f2 hk)

end ConLecheX86.F2.Compose.Supply.HlbMapC16
