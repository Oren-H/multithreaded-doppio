import ConLecheX86Text.Version26
import ConLecheX86.Compose.HostOf
import ConLecheX86.Check.Final
import ConLecheX86.Prove.Cap16.ZeroSide.Seen
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Flush.TiersZ

open Kraken.X64

open X86WP

namespace ConLecheX86.F2.Flush.ZeroSeenPin

set_option maxRecDepth 20000 in
/-- Behind the routine the file has `cap_tiers_2` alone. -/
theorem seen_split : ConLecheX86.Text.Version26.fn.cap_again
    = ConLecheX86.Text.Version26.fn.cap_again.take (ConLecheX86.Text.Version26.fn.cap_again.length - (ConLecheX86.Prove.Cap16.ZeroSide.Seen.code ++ ConLecheX86.F2.Flush.Tiers.Z.code2).length) ++
      (ConLecheX86.Prove.Cap16.ZeroSide.Seen.code ++ ConLecheX86.F2.Flush.Tiers.Z.code2) := by rfl

/-- **`cap_zero_seen` meets its contract** at a placement of its file. -/
theorem zs_meets_text [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.cap_again k) :
    ConLecheX86.Prove.Cap16.ZeroSide.zwC.Meets 0 (Kraken.Labels.label! "cap_zero_seen") := by
  rw [seen_split] at hk
  exact ConLecheX86.Prove.Cap16.ZeroSide.Seen.zs_meets_code (XInfixAt.append_left (ConLecheX86.Check.Final.xinfix_append_right hk))

theorem zs_meets_f2 {ro : Program} [XHost] [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version26.code ro] :
    ConLecheX86.Prove.Cap16.ZeroSide.zwC.Meets 0 (Kraken.Labels.label! "cap_zero_seen") :=
  let ⟨_, h⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_cap_again
  zs_meets_text h

end ConLecheX86.F2.Flush.ZeroSeenPin
