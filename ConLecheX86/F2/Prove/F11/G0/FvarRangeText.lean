import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F11.G0.FvarRange
import ConLecheX86.F2.Prove.F11.G0.FvarGoMeetsText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.G0.FvarRange

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0
open ConLecheX86.Prove.F11.G0.Fvar
open ConLecheX86.F2.Prove.F11.G0.FvarRangeCode ConLecheX86.F2.Prove.F11.G0.FvarGo
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.Walk.Wn.Key (KLookRuns bwClearC)
variable [XHost]

theorem ib_fvar_range_met {σ : Type} [IndCtx σ] {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.ib_fvar_range k)
    (hbw : bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear")) (look : KLookRuns) :
    ConLecheX86.F2.Prove.Walk.Whole.MeetsW (fvarRangeC σ) FvarDoor 0 (Kraken.Labels.label! "ib_fvar_range__door") := by
  obtain ⟨_, hleaf⟩ := look.2
  exact ib_fvar_range_met_of (code_eq_text ▸ hk) hleaf (ConLecheX86.F2.Prove.F11.G0.FvarGo.fvr_go_met_f2 hk look) hbw

end ConLecheX86.F2.Prove.F11.G0.FvarRange
