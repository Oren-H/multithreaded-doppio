import ConLecheX86Text.Version9
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F9.EnsureSort
import ConLecheX86.Compose.HostOf
import ConLecheX86.Check.Final
import ConLecheX86Text.Checker5
import ConLecheX86.F2.Compose.CutTieC3
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.F10.B3Read
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.EsCode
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

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Compose.Closed.PartESort
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Closed

open ConLecheX86.Compose (HostOf)

/-- **`ensure_sort`'s closing theorem** at the pinned text G9C-ES-1: the one placement, and `whnf` at the same
rank left to the composition. -/
theorem ensure_sort_closed : ∀ [XHost] {k : Nat} (V : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (n : Nat),
    XInfixAt ConLecheX86.Text.F2.fn.ensure_sort k →
    (F2.Prove.F7.whnfC V K n).Meets 0 (Kraken.Labels.label! "whnf") →
    (F2.Prove.F9.ESort.ensureSortC V K n).Meets 0 (Kraken.Labels.label! "ensure_sort") := by
  intro _ k V K n hk hw
  exact F2.Prove.F9.ESort.ensure_sort_meets_text V K hw hk

theorem ensure_sort_closed_c3 {ro : Program} :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version9.code ro] (V : ConLecheX86.F2.Prove.F7.KView)
      (K : EnvV → Nat → Bool → KnotH) (n : Nat),
      (F2.Prove.F7.whnfC V K n).Meets 0 (Kraken.Labels.label! "whnf") →
      (F2.Prove.F9.ESort.ensureSortC V K n).Meets 0 (Kraken.Labels.label! "ensure_sort") := by
  intro _ _ V K n hw
  obtain ⟨k, hk⟩ := HostOf.placed (ro := ro)
    (F2.Compose.CutTieC3.G9cEs1_ensure_sort_c3 ▸ F2.Compose.Placed3.inf3_ensure_sort)
  exact ensure_sort_closed V K n hk hw

end ConLecheX86.F2.Compose.Closed.PartESort
