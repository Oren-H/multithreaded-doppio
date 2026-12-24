import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86.F2.Compose.Placed3.LeqText
import ConLecheX86.Carry.Tie
import ConLecheX86Text.Version37
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F5.SpineText2
import ConLecheX86.F2.Prove.F5.HasLooseBVarStated2
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.Lvl.Zww
import ConLecheX86.Compose.Supply.PartFields
import ConLecheX86.F2.Compose.Placed3.New

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Values.F7iCalleesC3

set_option maxRecDepth 100000 in
theorem f2_spine_infix : ConLecheX86.Text.F2.fn.spine <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.Carry.Tie.spine]
  delta ConLecheX86.Text.Version37.code
  infix_tree

set_option maxRecDepth 100000 in
theorem f2_env_find_infix : ConLecheX86.Text.F2.fn.env_find <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.Carry.Tie.env_find]
  delta ConLecheX86.Text.Version37.code
  infix_tree

set_option maxRecDepth 100000 in
theorem f2_env_find_table_infix : ConLecheX86.Text.F2.fn.env_find_table <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.Carry.Tie.env_find_table]
  delta ConLecheX86.Text.Version37.code
  infix_tree

theorem spineLen_c3 {ro : Program}
    [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro] :
    ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len") := by
  obtain ⟨_, hk_spine⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) f2_spine_infix
  exact ConLecheX86.F2.Prove.F5.Spine.spine_len_meets_f2 hk_spine

theorem spineFill_c3 {ro : Program}
    [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro] :
    ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill") := by
  obtain ⟨_, hk_spine⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) f2_spine_infix
  exact ConLecheX86.F2.Prove.F5.Spine.spine_fill_meets_f2 hk_spine

theorem envFind_c3 {ro : Program}
    (env_find_meets : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro],
      ConLecheX86.Text.F2.fn.env_find <:+: ConLecheX86.Text.Version37.code → ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro] :
    ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find") :=
  env_find_meets f2_env_find_infix

theorem envFindTable_c3 {ro : Program}
    (env_find_table_meets : ∀ [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro],
      ConLecheX86.Text.F2.fn.env_find_table <:+: ConLecheX86.Text.Version37.code → ConLecheX86.F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table"))
    [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version37.code ro] :
    ConLecheX86.F2.Prove.Env.envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table") :=
  env_find_table_meets f2_env_find_table_infix

end ConLecheX86.F2.Compose.Values.F7iCalleesC3
