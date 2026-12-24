import ConLecheX86Text.Version26
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Prove.Env.EnvFindX
import ConLecheX86.F2.Prove.F7.LitOk
import ConLecheX86.F2.Prove.F7.ByteLit.LitStored
import ConLecheX86.F2.Prove.F7.ByteLit.Text
import ConLecheX86.F2.Prove.F7.LitOkText
import ConLecheX86.F2.Prove.Env.EnvFindXText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.LitFlagsAt

variable [XHost]

/-- **`lit_ok` at a host of the text**, at every mask. -/
theorem lit_ok_at {ro : Program} [HostOf ConLecheX86.Text.Version26.code ro] (μ : Nat) :
    (ConLecheX86.F2.Prove.F7.LitC.litOkX μ).Meets 16 (Kraken.Labels.label! "lit_ok") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_lit_ok
  obtain ⟨_, he⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_env_find
  exact ConLecheX86.F2.Prove.F7.LitOk.lit_ok_meets hk μ (ConLecheX86.F2.Prove.Env.EnvFindX.env_find_meetsX he)

/-- **`lit_stored` at a host of the text**, at every node and word. -/
theorem lit_stored_at {ro : Program} [HostOf ConLecheX86.Text.Version26.code ro] (h w : Nat) :
    (ConLecheX86.F2.Prove.F7.LitC.litStoredX h w).Meets 16 (Kraken.Labels.label! "lit_stored") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_byte_lit
  obtain ⟨⟨_, hs⟩, -⟩ := ConLecheX86.F2.Prove.F7.ByteLit.byte_lit_placed hk
  exact ConLecheX86.F2.Prove.F7.LitC.Stored.lit_stored_meets_code hs (lit_ok_at (ro := ro) 2)
    (lit_ok_at (ro := ro) 4) h w

end ConLecheX86.F2.Compose.Supply.LitFlagsAt
