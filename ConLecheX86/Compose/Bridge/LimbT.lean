import ConLecheX86.Compose.Bridge.B11Gen
import ConLecheX86.Prove.Nat.NatEntries
import ConLecheX86.Prove.F1.PaNatVal
import ConLecheX86.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.MkBVar

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Compose.Bridge

variable [XHost]

/-- The limb space at the state block `S`, based at `L` (`Nat.Node.LimbCells`). -/
abbrev LimbAt (S L : BitVec 64) (lsp : List (BitVec 64)) : SepProp := ConLecheX86.Prove.Nat.Node.LimbCells S L lsp

omit [XHost] in
theorem limbAt_noro (S L : BitVec 64) (lsp : List (BitVec 64)) : SepProp.NoRO (LimbAt S L lsp) := by
  unfold LimbAt ConLecheX86.Prove.Nat.Node.LimbCells
  exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _)
    (SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _) (SepProp.NoRO.pointsToWords64 _ _))

/-- **The view `V` with the limb space**: the image adds the limb words; `nl` of them, writable at `lb S`. -/
def limbT (V : Tables) (lb : BitVec 64 → BitVec 64) (nl : Nat) : Tables where
  Img := V.Img × List (BitVec 64)
  cells S i := V.cells S i.1 ∗ LimbAt S (lb S) i.2
  ok st img i := V.ok st img i.1 ∧ i.2.length = nl
  acc S i := V.acc S i.1 ∧ WrOK (lb S) (8 * i.2.length)
  noro S i := SepProp.NoRO.sepConj (V.noro S i.1) (limbAt_noro _ _ _)

/-- **The hot makers keep `limbT V`** (they write no limb word). -/
theorem limbT_keep {V : Tables} (hk : TablesKeep V) (lb : BitVec 64 → BitVec 64) (nl : Nat) :
    TablesKeep (limbT V lb nl) where
  app := fun hmk hso hso' hgr hfr hv => ⟨hk.app hmk hso hso' hgr hfr hv.1, hv.2⟩
  lam := fun hmk hso hso' hgr hfr hv => ⟨hk.lam hmk hso hso' hgr hfr hv.1, hv.2⟩
  pi := fun hmk hso hso' hgr hfr hv => ⟨hk.pi hmk hso hso' hgr hfr hv.1, hv.2⟩

end ConLecheX86.Compose.Bridge
