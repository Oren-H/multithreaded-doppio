import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Closed.InferBodyM
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.Env.EnvFindProj
import ConLecheX86.F2.Prove.Env.EnvFindTable
import ConLecheX86.F2.Prove.F5.SpineText2
import ConLecheX86.F2.Prove.Lvl.ZeronessMeets
import ConLecheX86.F2.Prove.Lvl.ZwwMeets

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Compose.Supply (cNeed cNeed_slack)

namespace ConLecheX86.F2.Compose.Closed.InferBodyMDis

open ConLecheX86.F2.Compose.Closed.InferBodyM (C3 RO KVm)

variable {V : ConLecheX86.F2.Compose.Views}

theorem hef_c3 : ∀ [XHost] [HostOf C3 RO], ConLecheX86.F2.Prove.Env.envFindC.Meets 0
    (Kraken.Labels.label! "env_find") := by
  intro _ _
  obtain ⟨k, hk⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3t_G6a1_env_find
  exact ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets hk

theorem hz_c3 : ∀ [XHost] [HostOf C3 RO], ConLecheX86.F2.Prove.Lvl.Zeroness.zC.Meets 0
    (Kraken.Labels.label! "lvl_zeroness") := by
  intro _ _
  obtain ⟨k, hk⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3t_Lvl1_lvl_zeroness
  exact ConLecheX86.F2.Prove.Lvl.Zeroness.lvl_zeroness_meets hk

theorem hzww_c3 : ∀ [XHost] [HostOf C3 RO], ConLecheX86.F2.Prove.Lvl.Zww.zwwC.Meets 0
    (Kraken.Labels.label! "lvl_zero_where_zero") := by
  intro _ _
  obtain ⟨k, hk⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3t_Lvl2_lvl_zero_where_zero
  exact ConLecheX86.F2.Prove.Lvl.Zww.lvl_zero_where_zero_meets hk hz_c3

end ConLecheX86.F2.Compose.Closed.InferBodyMDis
