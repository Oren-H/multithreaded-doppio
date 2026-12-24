import ConLecheX86.Hand.Prove.F7.DomMatch.GoEntry
import ConLecheX86.Hand.Prove.F7.DomMatch.GoBvar

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Exit

namespace ConLecheX86.Hand.Prove.F7.DomMatch.Go

open ConLecheX86.Hand.Prove.F7.DomMatch.Code

variable [XHost]

/-- The regions of the arms past the entry: `app`, `bin` and `let` call `dom_match_go` on a child (below the
node, so one bound down); `app_f`, `bin_b` and `proj` end in tail jumps or returns. -/
structure ArmsOK (k : Nat) : Prop where
  app : ∀ n, (goBelow n).Meets 0 (Kraken.Labels.label! "dom_match_go") → ∀ x R ra t,
    (cuts (n + 1) x R ra t).Region ((goBelow (n + 1)).Outcome 0 x R ra t) .app
  app_f : ∀ n x R ra t, (cuts n x R ra t).Region ((goBelow n).Outcome 0 x R ra t) .app_f
  bin : ∀ n, (goBelow n).Meets 0 (Kraken.Labels.label! "dom_match_go") → ∀ x R ra t,
    (cuts (n + 1) x R ra t).Region ((goBelow (n + 1)).Outcome 0 x R ra t) .bin
  bin_b : ∀ n x R ra t, (cuts n x R ra t).Region ((goBelow n).Outcome 0 x R ra t) .bin_b
  lett : ∀ n, (goBelow n).Meets 0 (Kraken.Labels.label! "dom_match_go") → ∀ x R ra t,
    (cuts (n + 1) x R ra t).Region ((goBelow (n + 1)).Outcome 0 x R ra t) .lett
  proj : ∀ n x R ra t, (cuts n x R ra t).Region ((goBelow n).Outcome 0 x R ra t) .proj

theorem meets_below {k : Nat} (hk : XInfixAt codeG k) (A : ArmsOK k) :
    ∀ n, (goBelow n).Meets 0 (Kraken.Labels.label! "dom_match_go")
  | 0 => by
    intro x R ra t hcall hargs hacc hstk
    exact absurd hargs.2 (Nat.not_lt_zero _)
  | n + 1 => by
    intro x R ra t hcall hargs hacc hstk
    have hrec := meets_below hk A n
    have hmem := sysv_call_heap (by decide) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    obtain ⟨⟨hok, hlim, hneed⟩, hn⟩ := hargs
    obtain ⟨hrB, hrS, hrA, hsa⟩ := hacc
    exact (cuts (n + 1) x R ra t).runs_label
      (fun | .go => r_go hk (n + 1) x R ra t | .top => r_top hk (n + 1) x R ra t
           | .bvar => r_bvar hk (n + 1) x R ra t
           | .app => A.app n hrec x R ra t | .app_f => A.app_f (n + 1) x R ra t
           | .bin => A.bin n hrec x R ra t | .bin_b => A.bin_b (n + 1) x R ra t
           | .lett => A.lett n hrec x R ra t | .proj => A.proj (n + 1) x R ra t) .go rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, Kept.intro, hal, hok, hlim, hneed, hn, hrB, hrS, hrA, hsa, hstk,
        rfl, rfl, rfl⟩ hmem

/-- **`dom_match_go` meets its contract** (reservation 0). -/
theorem goC_meets_code {k : Nat} (hk : XInfixAt codeG k) (A : ArmsOK k) :
    goC.Meets 0 (Kraken.Labels.label! "dom_match_go") := by
  intro x R ra t hcall hargs hacc hstk
  exact meets_below hk A (t.regs.rdi.toBitVec.toNat + 1) x R ra t hcall ⟨hargs, Nat.lt_succ_self _⟩ hacc hstk

end ConLecheX86.Hand.Prove.F7.DomMatch.Go
