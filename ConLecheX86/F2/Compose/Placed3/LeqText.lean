import ConLecheX86.F2.Prove.Lvl.SplitAll
import ConLecheX86Text.Version14
import ConLecheX86.Compose.Placed3.Base
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Compose.Placed3
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Placed3

theorem inf_pair {a b l r : Program} (h : a <:+ l) (k : b <+: r) : a ++ b <:+: List.append l r := by
  obtain ⟨s, rfl⟩ := h
  obtain ⟨t, rfl⟩ := k
  exact ⟨s, t, by simp⟩

theorem pre_l {a l r : Program} (h : a <+: l) : a <+: List.append l r := h.trans (List.prefix_append l r)

/-- The two files are neighbours: their programs lie in the whole code as one piece. -/
theorem inf3_leqText : ConLecheX86.F2.Prove.Lvl.Leq.leqText <:+: ConLecheX86.Text.Version14.code := by
  unfold ConLecheX86.F2.Prove.Lvl.Leq.leqText
  delta ConLecheX86.Text.Version14.code
  exact inf_r (inf_l (inf_l (inf_l (inf_l (inf_r (inf_r (inf_pair (List.suffix_refl _) (pre_l (List.prefix_refl _)))))))))

end ConLecheX86.F2.Compose.Placed3
