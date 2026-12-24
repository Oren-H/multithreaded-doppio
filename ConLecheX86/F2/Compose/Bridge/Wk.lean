import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Compose.Bridge
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

/-- The image of the knot's store view: the knot image and the fuel word. -/
structure WkImg (V : KView) where
  x : KImg V
  φ : Nat

def StoreRest (_B S : BitVec 64) (img : StoreImg2) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    HotCellsApp2 S img.tapp ∗
    HotCellsLam2 S img.tlam ∗
    HotCellsPi2 S img.tpi

theorem storeCells_eq (B S : BitVec 64) (img : StoreImg2) :
    StoreCells2 B S img = (X86WP.Heap.pointsToWords32 B img.us) ∗ StoreRest B S img := rfl

variable [XHost]

/-- **The knot's store view at a call** with the view `fe`, the model state `σ0`, the knot image `x0`, the fuel
`φ0` and the limit word `lim` of the call; `nw` the stack bytes a callee needs. -/
def Wk (T : TierI) (fe : EnvV) (σ0 : RState) (x0 : KImg T.V) (φ0 : Nat) (lim : BitVec 64) (nw : Nat) :
    ConLecheX86.F2.Prove.F11.G0.SView where
  Img := WkImg T.V
  arena wi := wi.x.img.us
  rest B S wi := StoreRest B S wi.x.img ∗
    ((T.V.T.cells S wi.x.tv ∗ T.V.envCells S B wi.x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) wi.x.hs ∗
      T.V.keptCells S B wi.x.kept) ∗ ConLecheX86.Prove.F7.KnotWords S lim wi.φ false)
  ok st wi := KRep T.V fe wi.x { σ0 with store := st } ∧ σ0.store.Ext st ∧ IGeom T x0 wi.x ∧ wi.φ ≤ φ0 ∧
    ConLecheX86.F2.Prove.F7.KPadsKept σ0.store st x0.img wi.x.img
  ok_arena _ _ h := h.1.1.arena
  acc B S wi := KAcc T.V S B wi.x
  need := nw
  lok _ lo := lo.toNat + ConLecheX86.Prove.F7.cStackSlack ≤ lim.toNat

/-- The view's cells are the knot's cells and words. -/
theorem wk_cells (T : TierI) (fe : EnvV) (σ0 : RState) (x0 : KImg T.V) (φ0 : Nat) (lim : BitVec 64) (nw : Nat)
    (B S : BitVec 64) (wi : WkImg T.V) :
    (Wk T fe σ0 x0 φ0 lim nw).cells B S wi = (KCells T.V S B wi.x ∗ ConLecheX86.Prove.F7.KnotWords S lim wi.φ false) := by
  simp only [ConLecheX86.F2.Prove.F11.G0.SView.cells, Wk, KCells, storeCells_eq, SepProp.sepConj_assoc]

omit [XHost] in
theorem igeom_refl (T : TierI) (x : KImg T.V) : IGeom T x x :=
  ⟨⟨rfl, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, T.V.tGeom_refl _, rfl, T.V.keptGeom_refl _, T.V.envG_refl _⟩

end ConLecheX86.F2.Compose.Bridge

/-! Axiom guards: every theorem of this file on the three standard axioms. -/
