import ConLecheX86.F2.Prove.F9.FlushIfaceR
import ConLecheX86.F2.Prove.F9.MemoWords
import ConLecheX86.F2.Prove.Kept.PairBound

open Kraken.X64

open X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Prove.F9.Decl (Iface)
open ConLecheX86.Prove.F9.Flush (FlushI LArgs)

namespace ConLecheX86.F2.Prove.F9.FlushR

def StartCells (S : BitVec 64) (p : BitVec 32) (c g : BitVec 64) : SepProp := ((S + 3744#64) ↦₃₂ p) ∗ ((S + 3832#64) ↦₆₄ c) ∗ ((S + 3824#64) ↦₆₄ g)

/-- The two words of the pairs' table: the room, the number. -/
def RiseCells (S : BitVec 64) (r n : BitVec 32) : SepProp := ((S + 3856#64) ↦₃₂ r) ∗ ((S + 3860#64) ↦₃₂ n)

structure StartStep {I : Iface} (L : FlushI I) where
  pl : I.P.St → I.G → BitVec 32
  cr : I.P.St → I.G → BitVec 64
  gt : I.P.St → I.G → BitVec 64
  rest : BitVec 64 → BitVec 64 → I.P.St → I.G → SepProp
  split : ∀ S B σ g, I.V S B σ g = (StartCells S (pl σ g) (cr σ g) (gt σ g) ∗ rest S B σ g)
  st : I.P.St → I.G → I.P.St
  lay : I.P.St → I.G → I.G
  fill : ∀ S B σ g, I.Inv σ g → StartCells S 4294967295#32 0#64 0#64 ∗ rest S B σ g ⊢ I.V S B (st σ g) (lay σ g)
  fl : ∀ σ g, I.Inv σ g → L.Fl σ g (st σ g) (lay σ g)
  lo : ∀ σ g lo, I.Inv σ g → I.LoOK g lo → I.LoOK (lay σ g) lo
  small : ∀ S B σ g, I.Inv σ g → (L.bnd S B (st σ g) (lay σ g)).small = (L.bnd S B σ g).small

/-- **The step behind a record**: the view holds the two words; with the number one higher and the room at its bound it is the view of the state `st`, laid out as `lay`. -/
structure RiseStep {I : Iface} (L : FlushI I) where
  room : I.P.St → I.G → BitVec 32
  num : I.P.St → I.G → BitVec 32
  rest : BitVec 64 → BitVec 64 → I.P.St → I.G → SepProp
  split : ∀ S B σ g, I.V S B σ g = (RiseCells S (room σ g) (num σ g) ∗ rest S B σ g)
  st : I.P.St → I.G → I.P.St
  lay : I.P.St → I.G → I.G
  fill : ∀ S B σ g, I.Inv σ g → (num σ g).toNat < 2 ^ 31 → RiseCells S (BitVec.ofNat 32 ConLecheX86.F2.Prove.Kept.PairHome.hBound) (num σ g + 1#32) ∗ rest S B σ g ⊢ I.V S B (st σ g) (lay σ g)
  fl : ∀ σ g, I.Inv σ g → (num σ g).toNat < 2 ^ 31 → L.Fl σ g (st σ g) (lay σ g)
  /-- the second home is empty at the new number: the tiling fact between two records -/
  tiled : ∀ σ g, I.Inv σ g → (num σ g).toNat < 2 ^ 31 → L.TiledB σ g → L.Tiled (st σ g) (lay σ g)
  lo : ∀ σ g lo, I.Inv σ g → I.LoOK g lo → I.LoOK (lay σ g) lo
  small : ∀ S B σ g, I.Inv σ g → (L.bnd S B (st σ g) (lay σ g)).small = (L.bnd S B σ g).small

end ConLecheX86.F2.Prove.F9.FlushR
