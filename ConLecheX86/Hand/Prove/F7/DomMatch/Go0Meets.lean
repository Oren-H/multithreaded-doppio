import ConLecheX86.Hand.Prove.F7.DomMatch.Go0Entry
import ConLecheX86.Hand.Prove.F7.DomMatch.Go0App
import ConLecheX86.Hand.Prove.F7.DomMatch.Go0AppF

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Exit

namespace ConLecheX86.Hand.Prove.F7.DomMatch.Go

open ConLecheX86.Hand.Prove.F7.DomMatch.Code0

variable [XHost]

theorem meets0_below {k : Nat} (hk : XInfixAt code0 k) (hc : goC.Meets 0 (Kraken.Labels.label! "dom_match_go")) :
    ∀ n, (go0Below n).Meets 0 (Kraken.Labels.label! "dom_match_go0")
  | 0 => by
    intro x R ra t hcall hargs hacc hstk
    exact absurd hargs.1.2 (Nat.not_lt_zero _)
  | n + 1 => by
    intro x R ra t hcall hargs hacc hstk
    have hrec := meets0_below hk hc n
    have hmem := sysv_call_heap (by decide) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    obtain ⟨⟨⟨hok, hlim, hneed⟩, hn⟩, hd0, hft⟩ := hargs
    obtain ⟨hrB, hrS, hrA, hsa⟩ := hacc
    exact (cuts0 (n + 1) x R ra t).runs_label
      (fun | .go => r0_go hk hc (n + 1) x R ra t | .app => r0_app hk n hrec x R ra t
           | .app_f => r0_app_f hk hc (n + 1) x R ra t) .go rfl
      ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, Kept.intro, hal, hok, hlim, hneed, hn, hrB, hrS, hrA, hsa, hstk,
        rfl, rfl, rfl⟩, hd0, hft⟩ hmem

/-- **`dom_match_go0` meets its contract** (reservation 0), wherever `dom_match_go` meets `goC`. -/
theorem go0C_meets_code {k : Nat} (hk : XInfixAt code0 k)
    (hc : goC.Meets 0 (Kraken.Labels.label! "dom_match_go")) :
    go0C.Meets 0 (Kraken.Labels.label! "dom_match_go0") := by
  intro x R ra t hcall hargs hacc hstk
  exact meets0_below hk hc (t.regs.rdi.toBitVec.toNat + 1) x R ra t hcall ⟨⟨hargs.1, Nat.lt_succ_self _⟩, hargs.2⟩
    hacc hstk

end ConLecheX86.Hand.Prove.F7.DomMatch.Go
