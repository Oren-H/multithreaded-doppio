import ConLecheX86.Compose.FrPost.Cells
import ConLecheX86.Compose.OuterPins
import ConLecheX86.Compose.Values.PartFrAcc

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Model.Layout (W_PN W_STRBUF W_END)
open ConLecheX86.Prove.F0.Layout (at')
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK GrantAcc)
open ConLecheX86.Prove.F9.ClCheck.EL (ElOK)
open ConLecheX86.Prove.F9.IfaceWhole (St)
open ConLecheX86.Compose.Values.PartFrAcc (work_wr rd_of_image)

namespace ConLecheX86.Compose.FrPost

variable [XHost]

/-- The pin reader's seven read-only tables as (address, length) runs, in `PinTabsAcc`'s order. -/
def pinTabRuns : List (BitVec 64 × Nat) :=
  [((Kraken.Labels.label! "pn_dump__lits").toBitVec, 205),
   ((Kraken.Labels.label! "pn_op__hoff").toBitVec, 22),
   ((Kraken.Labels.label! "pn_op__hlen").toBitVec, 11),
   ((Kraken.Labels.label! "pn_op__field").toBitVec, 11),
   ((Kraken.Labels.label! "pn_op__lits").toBitVec, 407),
   ((Kraken.Labels.label! "pn_blob__lits").toBitVec, 27),
   ((Kraken.Labels.label! "pn_idname__cls").toBitVec, 256)]

/-- Every byte of every run of `rs` is in the text's image. -/
def RunsInImage (code ro : Program) (k0 k1 : Nat) (rs : List (BitVec 64 × Nat)) : Prop :=
  ∀ r ∈ rs, ∀ j, j < r.2 → ConLecheX86.Check.V2.ImageSet code ro k0 k1 ((r.1.toNat + j) % 2 ^ 64)

end ConLecheX86.Compose.FrPost
