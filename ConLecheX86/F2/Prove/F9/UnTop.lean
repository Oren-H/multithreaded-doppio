import ConLecheX86.F2.Prove.F9.UnTopEntry
import ConLecheX86.F2.Prove.F9.UnTopTurn
import ConLecheX86.F2.Prove.F9.UnTopGo
import ConLecheX86.F2.Prove.F9.UnTopFull
import ConLecheX86.F2.Prove.F9.UnGo

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.F2.Prove.F9.UwCode
open ConLecheX86.F2.Prove.F9.Uc (ucTopC)
open ConLecheX86.F2.Prove.Walk.Wn.Key (bwClearC)
open ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW)

namespace ConLecheX86.F2.Prove.F9.Un

variable [XHost]

theorem top_meets {k : Nat} (hk : XInfixAt code_top k) (hL : (ConLecheX86.F2.Prove.F7.LitC.litOkX 2).Meets 16 (Kraken.Labels.label! "lit_ok"))
    (hcl : bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear")) (hG : ∀ ans, MeetsW (unGoC ans) Full 0 (Kraken.Labels.label! "uw_go"))
    (hB : ucTopC.Meets 0 (Kraken.Labels.label! "unres_class")) : ucTopN.Meets 0 (Kraken.Labels.label! "unres_walk") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, -⟩ := hcall
  exact (Top.cuts x R ra t).runs_label (fun
    | .entry => Top.r_entry hk hL x R ra t
    | .str c f => Top.r_str hk hcl x R ra t c f
    | .go1 c f => Top.r_go1 hk hG x R ra t c f
    | .men c f => Top.r_men hk hcl x R ra t c f
    | .go2 c f => Top.r_go2 hk hG x R ra t c f
    | .full c f => Top.r_full hk hB x R ra t c f)
    .entry rfl ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hal, hstk.ret (by decide)⟩ hmem

theorem unres_walk_meets {k : Nat} (hk : XInfixAt (code_top ++ code_go) k) (hL : (ConLecheX86.F2.Prove.F7.LitC.litOkX 2).Meets 16 (Kraken.Labels.label! "lit_ok"))
    (look : Wn.Key.KLookRuns) (hcl : bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear")) (hB : ucTopC.Meets 0 (Kraken.Labels.label! "unres_class")) :
    ucTopN.Meets 0 (Kraken.Labels.label! "unres_walk") :=
  top_meets hk.append_left hL hcl (fun ans => uw_go_meets hk.append_right look ans) hB

end ConLecheX86.F2.Prove.F9.Un
