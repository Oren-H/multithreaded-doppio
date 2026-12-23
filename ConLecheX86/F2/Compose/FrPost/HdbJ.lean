import ConLecheX86.F2.Compose.FrPost.PostJ
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.M4a.IfaceWholeFacts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F0.LayoutCapM
import ConLecheX86.F2.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Prove.F0.LayoutJoinM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCC16
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ClPartsELJ
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.Compose.FrPost.HdbJ
import ConLecheX86.Prove.F1.PgViewC
import ConLecheX86.Compose.FrPost.Assemble
import ConLecheX86.Compose.FrPost.PostJ
import ConLecheX86.Compose.FrPost.FrMainPinJ5
import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.Compose.FrPost.FrameJ5
import ConLecheX86.Prove.View.EntryLogs
import ConLecheX86.Compose.FrPost.HalfM
import ConLecheX86.Compose.FrPost.FrontGrows
import ConLecheX86.F2.Compose.FrPost.HqJ5Stmt
import ConLecheX86.F2.Prove.F1.PgViewC

open Kraken.X64

open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Parse
open_if_ns ConLecheX86.F2.Model
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F1.Decl (DeclsOK)
open ConLecheX86.Prove.F1.PgView (LImg LOKc)
open ConLecheX86.F2.Prove.F1.PgView (lineFc)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.F2.Compose.FrPost.PostJ (postFactsJ)

namespace ConLecheX86.F2.Compose.FrPost.HdbJ
open_if_ns ConLecheX86.Compose.FrPost.HdbJ
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.FrPost

variable [XHost]

/-- **`hdb` at the J form**, at any room and any prelude: at the capped post and the capped line family, DECL's
no-wrap holds at every return ghost. The call's premises are not read. -/
theorem hdb_j {T : F2.Prove.F10.BiInit.BiTabs} {H : F2.Prove.F10.Prep.HoistSpec}
    {c : Nat} {room : ConLecheX86.Model.Parse.Room} {preB : List (BitVec 8)}
    (a : CallArgs) (x : F2.Prove.F10.FrMainC16.Args T (lineFc c) H)
    (g : F2.Prove.F10.FrMainC16.Out T (lineFc c) H)
    (hg : postFactsJ room preB x g (Wof a) (F2.Prove.F9.ClCheck.ELM.B a)) :
    ((lineFc c).d g.wi).db.toNat + 8 * ((lineFc c).d g.wi).dw.length < 2 ^ 64 :=
  ConLecheX86.Compose.FrPost.HdbJ.db_no_wrap (hg.2.2.2.2.2.2.2.2.2.1).1 (hg.2.2.2.2.2.2.2.2.2.1).2

theorem hdb_JS : ConLecheX86.F2.Compose.FrPost.HqJ5.HdbJS :=
  fun a x g hg => hdb_j a x g hg

end ConLecheX86.F2.Compose.FrPost.HdbJ
