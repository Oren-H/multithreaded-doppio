import ConLecheX86.Compose.FrPost.PostJ
import ConLecheX86.Prove.F1.PgViewC
import ConLecheX86.Compose.FrPost.Assemble
import ConLecheX86.Compose.FrPost.FrMainPinJ5
import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.Compose.FrPost.FrameJ5
import ConLecheX86.Prove.View.EntryLogs
import ConLecheX86.Compose.FrPost.HalfM
import ConLecheX86.Compose.FrPost.FrontGrows

open Kraken.X64

open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Parse
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F1.Decl (DeclsOK)
open ConLecheX86.Prove.F1.PgView (LImg LOKc lineFc)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Compose.FrPost.PostJ (postFactsJ)

namespace ConLecheX86.Compose.FrPost.HdbJ

/-- **DECL does not wrap**, from the two fields the parsed view carries: its word array is `4 * cap` words long
and its base plus `32 * cap` bytes stays below `2 ^ 64`. No post and no cap appear in the conclusion, so this
is the step every caller shares. -/
theorem db_no_wrap {cap : Nat} {pre : Array ConLecheX86.Model.DeclH} {p : ConLecheX86.Model.Parse.PState}
    {wi : LImg} (hd : DeclsOK (pre ++ p.decls) wi.d) (hl : LOKc cap p wi) :
    wi.d.db.toNat + 8 * wi.d.dw.length < 2 ^ 64 := by
  have hdl : wi.d.dw.length = 4 * wi.d.cap := hd.dlen
  have hwr : wi.d.db.toNat + 32 * wi.d.cap < 2 ^ 64 := hl.db64
  rw [hdl]
  omega

variable [XHost]

end ConLecheX86.Compose.FrPost.HdbJ
