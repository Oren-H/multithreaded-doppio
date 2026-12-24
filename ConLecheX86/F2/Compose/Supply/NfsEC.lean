import ConLecheX86Text.Version26
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.Bridge.SatWalk
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Bridge.RfvK
import ConLecheX86.F2.Prove.F11.G0.Alloc
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4.P3NfsE
import ConLecheX86.F2.Prove.F11.G4T.MajorNfsE
import ConLecheX86.F2.Prove.F11.DmatchTcmEC
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.F11.Tpd3Hlb
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.EquivN
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Compose.Supply.EquivList
import ConLecheX86.F2.Compose.BridgeF4ListK
import ConLecheX86.F2.Compose.Closed.F1184
import ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq
import ConLecheX86.F2.Prove.F11.G4T.MajorNfsEText
import ConLecheX86.F2.Prove.F11.DmatchTcmECText
import ConLecheX86.F2.Prove.F11.G4.P3NfsEText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Model (Lim2)
open ConLecheX86.Model.Ind (IndCtx)

namespace ConLecheX86.F2.Compose.Supply.NfsEC

/-! ## The theorems -/

theorem nfs_supply_c3 {ro : Program} :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ro] (T : ConLecheX86.F2.Prove.F11.TierI) (n : Nat), 336 ≤ n →
      (ConLecheX86.F2.Prove.F11.lvlEqListK T 96).Meets 0 (Kraken.Labels.label! "lvl_equiv_list") →
      (ConLecheX86.F2.Prove.F7.mkFVarK T.V 0).Meets 0 (Kraken.Labels.label! "st_mk_fvar") →
      (ConLecheX86.F2.Prove.F11.Dmatch.TcmEC.tpdEC T 192).Meets 0
        (Kraken.Labels.label! "ib_target_params_defeq") →
      (ConLecheX86.F2.Prove.F11.G4.P3.ClassesNfsE.nfsEC T n).Meets 0 (Kraken.Labels.label! "ib_classes_nfs") := by
  intro _ _ T n hn hlv hfv htpd
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_classes_nfs
  obtain ⟨_, hal⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_alloc
  obtain ⟨_, hmnk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_target_major_nfs
  obtain ⟨_, htcmk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_ib_target_class_match
  have halloc := ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 hal
  have htcm : (ConLecheX86.F2.Prove.F11.Dmatch.TcmEC.tcmEC T 272).Meets 0
      (Kraken.Labels.label! "ib_target_class_match") :=
    ConLecheX86.F2.Prove.F11.Dmatch.TcmEC.tcm_meets_env htcmk T 272 96 0 192 (by omega) (by omega) (by omega)
      hlv halloc hfv htpd
  have hmn : (ConLecheX86.F2.Prove.F11.G4T.MajorNfs.majorNfsEC T n).Meets 0
      (Kraken.Labels.label! "ib_target_major_nfs") :=
    ConLecheX86.F2.Prove.F11.G4T.MajorNfs.ib_target_major_nfs_meetsE T hmnk n 272 (by omega) halloc htcm
  exact ConLecheX86.F2.Prove.F11.G4.P3.ClassesNfsE.ib_classes_nfs_meetsEC T hk n halloc hmn

end ConLecheX86.F2.Compose.Supply.NfsEC
