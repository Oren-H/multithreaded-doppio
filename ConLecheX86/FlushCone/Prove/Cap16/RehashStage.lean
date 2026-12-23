import ConLecheX86.FlushCone.Prove.Cap16.RehashInv
import ConLecheX86.FlushCone.Cap16.PartBvarSweep

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells)
open ConLecheX86.Prove.F9.Decl (Iface Cells)
open ConLecheX86.Prove.F9.Flush (FlushI StageV partC)
open ConLecheX86.Cap16.BvarSweep (BvarView BvarOKBelow sweepScr M1)

namespace ConLecheX86.Prove.Cap16

variable {I : Iface}

def PromoTopCell [XHost] (S : BitVec 64) (P : Nat) : SepProp := (S + 2104#64) ↦₆₄ BitVec.ofNat 64 P

structure RehashView [XHost] (I : Iface) (F : FlushI I) (W : BvarView I) where
  /-- the image of the arena and the three hot tables -/
  img : BitVec 64 → BitVec 64 → I.P.St → I.G → StoreImg
  /-- the image of T_GEN -/
  gen : BitVec 64 → BitVec 64 → I.P.St → I.G → GenImg
  /-- the value of `S_PROMO_TOP` -/
  pt : BitVec 64 → BitVec 64 → I.P.St → I.G → Nat
  /-- the rest of `W.VR` -/
  VT : BitVec 64 → BitVec 64 → I.P.St → I.G → SepProp
  v_tab : ∀ S B s g, W.VR S B s g =
    (StoreCells B S (img S B s g) ∗ GenCells S (gen S B s g) ∗ PromoTopCell S (pt S B s g) ∗ VT S B s g)
  ok : ∀ S B s g, F.Tiled s g → I.Inv s g → GenImgsOK (W.store s) (img S B s g) (gen S B s g)
  /-- the flush's tiling fact, at this promotion top -/
  tiled : ∀ S B s g, F.Tiled s g → (W.store s).TiledTo (pt S B s g)
  /-- the promotion top is inside the arena's live part (premised as `ok`) -/
  pt_le : ∀ S B s g, F.Tiled s g → I.Inv s g → pt S B s g ≤ (img S B s g).top
  /-- the scratch tier starts at or above the promotion top (`S_PROMO_TOP ≤ S_SCR_BASE`; premised as `ok`) -/
  pt_scr : ∀ S B s g, F.Tiled s g → I.Inv s g → pt S B s g ≤ (W.scr S B s g).toNat
  pt_pos : ∀ S B s g, F.Tiled s g → 1 ≤ pt S B s g
  acc_of : ∀ S B s g (m : Mem 64) (F : SepProp), I.Acc S B → m ⊨ W.VR S B s g ∗ F →
    StoreAcc B S (img S B s g) ∧ GenAcc (gen S B s g)
  /-- **the four tables' geometry**, `ZeroOK` (what the four `cap_zero_words` calls ask of their arguments),
  READ OFF THE VIEW'S MEMORY as `acc_of` reads the write facts: at the full view it is `PureW`'s fifth conjunct `TabsZeroOK`. What
  discharges it is that the caller of the part holds the view's cells, as for `acc_of` -/
  zero_of : ∀ S B s g (m : Mem 64) (F : SepProp), m ⊨ W.VR S B s g ∗ F → ZeroOK (img S B s g) (gen S B s g)

/-- **The model step of part 2 is the identity**: the text writes table cells, count words and cache halves
only, so the state and the layout are unchanged and the whole change is in the view. -/
def rehashStep : I.P.St → I.G → I.P.St → I.G → Prop := fun s g s' g' => s' = s ∧ g' = g

end ConLecheX86.Prove.Cap16
