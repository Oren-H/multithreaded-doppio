import ConLecheX86.F2.Prove.F1.Gap.ResetMeets
import ConLecheX86Text.Version30

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1.Apply (IdImg MapImg IdCells IdAcc any_absorb Kept.trans' StackAt.call16)
open ConLecheX86.Prove.F10.ResetIds (IdsRoom grantPad sat_open3 wpS_open3 mapOK_one mapOK_empty)
open ConLecheX86.Prove.Twin (IdKeep)
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.F1.Apply (ImgOK)
open ConLecheX86.F2.Prove.F10.ResetIds (mkNAnonVC mkLZeroVC intern_lt)

namespace ConLecheX86.F2.Prove.F1.Gap.Reset

theorem code_eq_text : code = ConLecheX86.Text.Version30.fn.fr_reset_ids := by rfl

variable {c : List (BitVec 32)} {i n : Nat}
variable [XHost] {V : Tables2}

/-- **`fr_reset_ids` meets its contract** (`frResetG V`, reservation `dg + 16`: the pad, the makers' return slot, their reservation `dg`): the code that the reader reads from the
text, placed anywhere in any host program, for any view `V` of the store's other tables, given the contracts of `st_mk_nanon` and `st_mk_lzero` over `V`. For every store image that
stands for a store and id maps as `ResetOK` asks, the call returns with the System V registers kept, `startMF2 st = .ok p` and the law of the id maps of `p` at the start of the
renumbering, with the mark 0; or it ends at a give-up (`GiveUpAt`: the mark was set, or a maker's exhaustion). -/
theorem fr_reset_ids_meetsG {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.fr_reset_ids k) {dg : Nat} (hdg : dg + 16 < 2 ^ 64)
    (hna : (mkNAnonVC V).Meets dg (Kraken.Labels.label! "st_mk_nanon")) (hlz : (mkLZeroVC V).Meets dg (Kraken.Labels.label! "st_mk_lzero")) :
    (frResetG V).Meets (dg + 16) (Kraken.Labels.label! "fr_reset_ids") :=
  frReset_meets_codeG (code_eq_text ▸ hk) hdg hna hlz

end ConLecheX86.F2.Prove.F1.Gap.Reset
