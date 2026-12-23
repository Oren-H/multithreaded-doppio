import ConLecheX86.F2.Compose.Bridge.NatKWhole
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Prove.View.LimbViewM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.F2.Prove.F0.LayoutMap
open ConLecheX86.F2.Model.Layout (C_LIMB C_LIMB_SM)
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.View
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View
open ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.Kept
open_if_ns ConLecheX86.F2.Compose.Bridge.NatK

namespace ConLecheX86.F2.Compose.Bridge.NatKM

/-- **The limb space's word count is under `2 ^ 53` at both maps**. -/
theorem cLimb_lt {M : LMap} {L : Nat} (hM : M.Is L) : M.cLimb / 8 < 2 ^ 53 := by
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · show C_LIMB / 8 < 2 ^ 53
    decide
  · show C_LIMB_SM / 8 < 2 ^ 53
    decide

/-! ## The link record over the map -/

variable [XHost]

def ofLimbPart {M : LMap} {L0 : Nat} (hM : M.Is L0) {V : ConLecheX86.F2.Prove.F7.KView}
    (G : ConLecheX86.F2.Compose.Bridge.B11.GenPart V.T)
    (tgeom : ∀ {i : V.T.Img} {g : GenImg}, g.base = (G.gen i).base → g.lg = (G.gen i).lg →
      V.tGeom i (G.upd i g))
    (back : ∀ S i, GenCells S (G.gen i) ∗ G.fr S i ⊢ V.T.cells S i)
    (LP : ConLecheX86.F2.Prove.View.LimbViewM.LimbPart M V)
    (lr : V.Kept → BitVec 64) (rest0 : BitVec 64 → BitVec 64 → V.Kept → SepProp)
    (rest_lit : ∀ S B k, LP.rest S B k = (LitCell S (lr k) ∗ rest0 S B k))
    (lit : ∀ {fe img k σ}, V.keptOK fe img k σ → LitResOK σ.store (lr k))
    (max : ∀ {fe img k σ}, V.keptOK fe img k σ → σ.maxNatSize = ConLeche.Cached.maxNatSizeDefault) :
    ConLecheX86.F2.Compose.Bridge.NatK.NatKLink V where
  G := G
  tgeom := tgeom
  back := back
  base := ConLecheX86.Prove.View.WholeM.limbW M.toLMap
  lsp := LP.lsp
  bt := LP.bt
  bf := LP.bf
  rest := LP.rest
  cells := LP.cells
  upd := LP.upd
  upd_lsp := LP.upd_lsp
  upd_bt := LP.upd_bt
  upd_bf := LP.upd_bf
  upd_rest := LP.upd_rest
  upd_ok := fun hl h => LP.upd_ok _ hl h
  upd_geom := LP.upd_geom
  acc := LP.acc
  len := fun h => by
    rw [LP.len h]
    exact cLimb_lt hM
  bools := fun h hso _ => LP.bools h hso
  lr := lr
  rest0 := rest0
  rest_lit := rest_lit
  lit := lit
  max := max

def natKLinkWhole (M : LMap) {L0 : Nat} (hM : M.Is L0) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ConLecheX86.F2.Compose.Bridge.NatK.NatKLink (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) :=
  ofLimbPart hM (V := ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ConLecheX86.F2.Compose.Bridge.B11.genPartT
    (fun hgb hgl => ⟨rfl, hgb, hgl⟩)
    (fun S i => by
      show GenCells S i.gen ∗ BvarCells S i.bv ⊢ BvarCells S i.bv ∗ GenCells S i.gen
      rw [sepConj_comm]
      exact entails_refl _)
    (ConLecheX86.F2.Prove.View.LimbViewM.limbPartWhole M L
      (ConLecheX86.F2.Prove.View.LimbViewM.keptCellsLimbM M)
      (ConLecheX86.F2.Prove.View.LimbViewM.limbWordsOK_of_is hM))
    (fun k => k.lr) ConLecheX86.F2.Compose.Bridge.NatK.keptNoLimbLitW
    ConLecheX86.F2.Compose.Bridge.NatK.keptNoLimbW_lit (fun h => h.2.lit.2) (fun h => h.2.maxNat)

theorem succK_whole (M : LMap) {L0 : Nat} (hM : M.Is L0) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    {d nd : Nat} (hd : d ≤ nd) {e : Int64}
    (h : ConLecheX86.F2.Prove.Nat.Node.succC.Meets d e) :
    (ConLecheX86.F2.Prove.F7.ReduceNat.succK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 e :=
  ConLecheX86.F2.Compose.Bridge.NatK.succK_of_succC (natKLinkWhole M hM L) hd h

theorem binopK_whole (M : LMap) {L0 : Nat} (hM : M.Is L0) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    {d nd : Nat} (hd : d ≤ nd) {e : Int64}
    (h : ConLecheX86.F2.Prove.Nat.Node.binopC.Meets d e) :
    (ConLecheX86.F2.Prove.F7.ReduceNat.binopK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).Meets 0 e :=
  ConLecheX86.F2.Compose.Bridge.NatK.binopK_of_binopC (natKLinkWhole M hM L) hd h

end ConLecheX86.F2.Compose.Bridge.NatKM
