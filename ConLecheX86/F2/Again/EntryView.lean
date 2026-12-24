import ConLecheX86.F2.Compose.FrPost.HalfM
import ConLecheX86.F2.Compose.FrPost.CellsHalfJ5
import ConLecheX86.Hand.KeptTblEntry

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View.EntryCellsM (keptEntry)
open ConLecheX86.F2.Prove.F9.IfaceWhole (DG)
open ConLecheX86.F2.Compose.FrPostM (g0OfM OFM)
open ConLecheX86.F2.Compose.FrPost.CellsHalfJ5 (lZ liZ)

namespace ConLecheX86.F2.Again

variable [XHost] {L2 : ConLecheX86.Model.Lim2}

/-- The memo field at the entry, with the entries `lw` in the room of the questions asked later (none of them counts). -/
def mE (M : LMap) (S : BitVec 64) (inl : Nat) (lw : List (BitVec 32)) : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg :=
  (ConLecheX86.Hand.KeptTblEntry.tblEntry M S inl).setLater ⟨0#64, 0#64, 0#64, lw⟩

/-- The kept image at the entry, with the limb words `lsp`. -/
noncomputable abbrev kE (M : LMap) (S : BitVec 64) (inl : Nat) (st : ConLecheX86.Model.Store) (hs : List (BitVec 32)) (a : CallArgs) (lsp : List (BitVec 64)) (lw : List (BitVec 32)) : ConLecheX86.F2.Prove.View.KeptW :=
  keptEntry M S (ConLecheX86.F2.Prove.F0.LayoutMap.initAt M st inl).xLog (ConLecheX86.F2.Prove.F0.LayoutMap.initAt M st inl).pairLog
    (ConLecheX86.F2.Prove.F0.LayoutMap.initAt M st inl).sideLog (ConLecheX86.F2.Prove.F0.LayoutM.lgT1M M inl) (ConLecheX86.F2.Prove.F0.LayoutM.lgT2M M inl)
    (ConLecheX86.Prove.F10.BiInit.boolW hs 67) (ConLecheX86.Prove.F10.BiInit.boolW hs 68) lsp (lZ M a) (liZ M a) (mE M S inl lw)
    (ConLecheX86.Hand.Prove.F0.X2Words.xmapWordM M inl)

/-- The view's image at the entry. -/
noncomputable abbrev gE (M : LMap) (Lw : Nat) (S : BitVec 64) (inl : Nat) (st : ConLecheX86.Model.Store) (img : StoreImg2) (tv : StoreTImg) (lsp : List (BitVec 64)) (lw : List (BitVec 32)) (hs : List (BitVec 32))
    (wi : ConLecheX86.Prove.F1.PgView.LImg) (a : CallArgs) (cg : ConLecheX86.Compose.OuterCap.CapG) : DG (OFM (L2 := L2) M Lw) :=
  g0OfM M Lw S inl st img tv lsp hs wi a.pins (lZ M a) (liZ M a) (mE M S inl lw) cg

end ConLecheX86.F2.Again
