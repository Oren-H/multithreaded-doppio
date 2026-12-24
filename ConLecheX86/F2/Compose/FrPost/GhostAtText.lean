import ConLecheX86.F2.Compose.FrPost.GhostAt
import ConLecheX86.F2.Compose.FrPost.HqJ5At
import ConLecheX86.F2.Compose.Supply.TwinModelAt

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf)
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.F2.Compose.ValueM (mapAtOf)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.FrPost.HqJ5At (QJSAt)
open ConLecheX86.F2.Compose.FrPost.HqJ5 (rsJ)
open ConLecheX86.F2.Compose.FrPostM (g0OfM)
open ConLecheX86.F2.Compose.FrPost.CellsHalfJ5 (lZ liZ)

namespace ConLecheX86.F2.Compose.FrPost.GhostAt

open_if_ns ConLecheX86.Compose.FrPost.GhostAt
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.FrPost
variable [XHost]

noncomputable def qAtG (a : CallArgs) (l : ConLecheX86.Prove.Kept.LImg)
    (li : ConLecheX86.Prove.F5.Read.LbvImg) (mi : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg)
    (cg : ConLecheX86.Compose.OuterCap.CapG) (g : OutJ a) :
    FrontGhost (MMi a).I :=
  ⟨ConLecheX86.F2.Compose.FrPost.FrontTopJ5At.σTopJ5At (iniAt a) a g,
    g0OfM (mapAtOf a).M (mapAtOf a).Lw (Wof a) a.b.size g.p3.st g.img g.vi.1 g.vi.2 g.hs g.wi a.pins
      l li mi cg,
    rsJ g,
    (g.wi : ConLecheX86.Prove.F1.PgView.LImg).d,
    (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).o.ob,
    g.ord.map (BitVec.ofNat 32)⟩

/-- **The ghost at the four values of the interface's OWN map**: the entry's two tables, the kept memo tables'
entry image `tblEntry` and the stage-5 cap ghost at the `mapAtOf` spelling. -/
noncomputable def qAt (a : CallArgs) (g : OutJ a) : FrontGhost (MMi a).I :=
  qAtG a (lZ (mapAtOf a).M a) (liZ (mapAtOf a).M a)
    (ConLecheX86.Hand.KeptTblEntry.tblEntry (mapAtOf a).M (Wof a) a.b.size)
    (ConLecheX86.F2.Compose.FrPost.FrameJ5.capGJ (mapAtOf a).M (Wof a) a.b.size (Lof a)) g

/-- **The six equations of `QJSAt` at the ghost, for ANY `l`, `li`, `mi` and `cg`**, at the
block's ghost `xgJ5 a` and the state `σTopJ5At (iniAt a) a g`. -/
theorem qAtG_QJSAt (a : CallArgs) (l : ConLecheX86.Prove.Kept.LImg)
    (li : ConLecheX86.Prove.F5.Read.LbvImg) (mi : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg)
    (cg : ConLecheX86.Compose.OuterCap.CapG) (g : OutJ a) :
    QJSAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size (iniAt a)
      (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g a
      (ConLecheX86.F2.Compose.FrPost.FrontTopJ5At.σTopJ5At (iniAt a) a g) (qAtG a l li mi cg g) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The six equations at the ghost over the interface's own map**. -/
theorem qAt_QJSAt (a : CallArgs) (g : OutJ a) :
    QJSAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size (iniAt a)
      (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g a
      (ConLecheX86.F2.Compose.FrPost.FrontTopJ5At.σTopJ5At (iniAt a) a g) (qAt a g) :=
  qAtG_QJSAt a _ _ _ _ g

/-- **The `hQ` binder of `hq_at` and `hpostT_at`, filled**: the same
six equations with the call's `ElOK` premise in place and unused, at `qAt`. -/
theorem hQAt : ∀ (a : CallArgs) (_hok : ElOK a) (g : OutJ a),
    QJSAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size (iniAt a)
      (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a) g a
      (ConLecheX86.F2.Compose.FrPost.FrontTopJ5At.σTopJ5At (iniAt a) a g) (qAt a g) :=
  fun a _ g => qAt_QJSAt a g

end ConLecheX86.F2.Compose.FrPost.GhostAt
