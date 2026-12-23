import ConLecheX86.F2.Prove.F1.Rn.RnParse
import ConLecheX86.Prove.F1.Rn.RnFront
import ConLecheX86.Prove.F1.Rn.RnInd
import ConLecheX86.Prove.F1.Rn.RnLineC
import ConLecheX86Text.Version14

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.Rn
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (lineFcB)

namespace ConLecheX86.F2.Prove.F1.Rn

theorem rn_front_eq_text : ConLecheX86.Prove.F1.Rn.RnFront.code = ConLecheX86.Text.Version14.fn.rn_front := by rfl

theorem rn_parse_eq_text : RnParse.code = ConLecheX86.Text.Version14.fn.rn_parse := by rfl

theorem rn_line_eq_text : ConLecheX86.Prove.F1.Rn.RnLine.code = ConLecheX86.Text.Version14.fn.rn_line := by rfl

theorem rn_ids_eq_text : ConLecheX86.Prove.F1.Rn.RnIds.code = ConLecheX86.Text.Version14.fn.rn_ids := by rfl

theorem rn_ind_eq_text : ConLecheX86.Prove.F1.Rn.RnInd.code = ConLecheX86.Text.Version14.fn.rn_ind := by rfl

variable [XHost]

/-- **`rn_ids`, the pinned text**, meets its contract. -/
theorem rn_ids_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.rn_ids k) :
    RnIds.rnIdsC.Meets 0 (Kraken.Labels.label! "rn_ids") :=
  RnIds.rn_ids_meets_code (rn_ids_eq_text ▸ hk)

/-- **`rn_ind`, the pinned text**, meets its contract; `ki` is where `rn_ids` lies. -/
theorem rn_ind_meets {k ki : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.rn_ind k)
    (hki : XInfixAt ConLecheX86.Text.Version14.fn.rn_ids ki) : indC.Meets 48 (Kraken.Labels.label! "rn_ind") :=
  RnInd.rn_ind_meets_code (rn_ind_eq_text ▸ hk) (rn_ids_meets hki)

/-- **`rn_front`, the pinned text**, meets every contract that `fr_parse` and `rn_parse` both meet (`rn_parse` for an input
of 1 byte to 16 MiB). -/
theorem rn_front_meets {α : Type} {c : Contract α} {d : Nat} (hd : d ≤ 2 ^ 64) (hs : RnFront.ReadsSame c)
    (hl : RnFront.LendsInput c) {args' : α → MachineData → Prop}
    (ha : ∀ x t, c.args x t → 0 < t.regs.rsi.toBitVec.toNat → t.regs.rsi.toBitVec.toNat ≤ 16777216 → args' x t)
    (hfr : c.Meets d (Kraken.Labels.label! "fr_parse"))
    (hrn : ({ c with args := args' } : Contract α).Meets d (Kraken.Labels.label! "rn_parse"))
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.rn_front k) : c.Meets d (Kraken.Labels.label! "rn_front") :=
  RnFront.rn_front_meets_code hd hs hl ha hfr hrn (rn_front_eq_text ▸ hk)

/-- **`rn_parse`, the pinned text**, meets its contract, given those of `pg_line`'s read, of `rn_line` and of
`pg_apply`. -/
theorem rn_parse_meets (V : Tables2) (cap : Nat) (pre : Array DeclH) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.rn_parse k) (room : Room) {dc : Nat} (hdc : dc + 40 < 2 ^ 64)
    (hV : ∀ S vi, SepProp.NoRO (V.cells S vi))
    (hpg : (pgReadCT V cap pre).Meets dc (Kraken.Labels.label! "pg_line"))
    (hrl : lineC.Meets dc (Kraken.Labels.label! "rn_line"))
    (hap : (pgApplyCT V cap pre room).Meets dc (Kraken.Labels.label! "pg_apply")) :
    (rnParseCT V ((lineFcB cap).view pre) room).Meets (dc + 32) (Kraken.Labels.label! "rn_parse") :=
  RnParse.rn_parse_meets_code V cap pre (rn_parse_eq_text ▸ hk) room hdc hV hpg hrl hap

end ConLecheX86.F2.Prove.F1.Rn
