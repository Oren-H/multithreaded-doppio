import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.Prove.View.Whole

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.Kept

namespace ConLecheX86.F2.Prove.View
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.View

variable [XHost]

/-- **What a knot lift of a big-`Nat` native asks of a view.** -/
structure LimbPart (V : F2.Prove.F7.KView) where
  lsp : V.Kept → List (BitVec 64)
  bt : V.Kept → BitVec 64
  bf : V.Kept → BitVec 64
  /-- the kept cells other than the limb space and the bool words -/
  rest : BitVec 64 → BitVec 64 → V.Kept → SepProp
  cells : ∀ S B k, V.keptCells S B k =
    rest S B k ∗ (ConLecheX86.Prove.Nat.Node.LimbCells S (limbW S) (lsp k) ∗
      ConLecheX86.Prove.Nat.Node.BoolCells S (bt k) (bf k))
  /-- the kept part with new limb words -/
  upd : V.Kept → List (BitVec 64) → V.Kept
  upd_lsp : ∀ k l, lsp (upd k l) = l
  upd_bt : ∀ k l, bt (upd k l) = bt k
  upd_bf : ∀ k l, bf (upd k l) = bf k
  upd_rest : ∀ S B k l, rest S B (upd k l) = rest S B k
  upd_ok : ∀ {fe img k σ} l, l.length = (lsp k).length → V.keptOK fe img k σ → V.keptOK fe img (upd k l) σ
  upd_geom : ∀ k l, V.keptGeom k (upd k l)
  acc : ∀ {fe img k σ S B}, V.keptOK fe img k σ → V.keptAcc S B k →
    WrOK (limbW S) (8 * (lsp k).length)
  len : ∀ {fe img k σ}, V.keptOK fe img k σ → (lsp k).length = ConLecheX86.F2.Model.Layout.C_LIMB / 8
  bools : ∀ {fe img k σ}, V.keptOK fe img k σ → StoreImgOK2 σ.store img →
    ConLecheX86.F2.Prove.Nat.Node.BoolsOK σ.store (fe.wk.get .boolTrueName) (fe.wk.get .boolFalseName) (bt k) (bf k)

/-! ## At the whole view -/

/-- The kept cells of the whole view other than the limb space and the bool words (T15's `LGCells` third and LBV's
cells last, as in `keptCellsW`). -/
def keptNoLimbW (S _B : BitVec 64) (k : KeptW) : SepProp :=
  XCells S k.x ∗ PairCells S k.p ∗ LGCells S k.l ∗ LitCell S k.lr ∗ DCells S oRuleB oRuleM oRuleS k.rule ∗
    DCells S oLeqvB oLeqvM oLeqvS k.leqv ∗
    ((S + 928#64) ↦₆₄ k.wb) ∗ ((S + 532#64) ↦₃₂ k.gen) ∗ (k.wb ↦₆₄* k.walk) ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗ k.lbvI.cells S ∗ T1MCells S k.t1m ∗ T2MCells S k.t2m ∗ irTailW S k

omit [XHost] in
theorem keptCellsW_limb (S B : BitVec 64) (k : KeptW) : keptCellsW S B k =
    keptNoLimbW S B k ∗ (ConLecheX86.Prove.Nat.Node.LimbCells S (limbW S) k.lsp ∗
      ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf) := by
  have h : ∀ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 lm bo v m1 m2 : SepProp,
      (a1 ∗ a2 ∗ a3 ∗ a4 ∗ a5 ∗ a6 ∗ a7 ∗ a8 ∗ a9 ∗ a10 ∗ a11 ∗ a12 ∗ a13 ∗ a14 ∗ lm ∗ bo ∗ v ∗ m1 ∗ m2) =
      ((a1 ∗ a2 ∗ a3 ∗ a4 ∗ a5 ∗ a6 ∗ a7 ∗ a8 ∗ a9 ∗ a10 ∗ a11 ∗ a12 ∗ a13 ∗ a14 ∗ v ∗ m1 ∗ m2) ∗ (lm ∗ bo)) := by
    intro a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 lm bo v m1 m2
    ac_rfl
  unfold keptCellsW keptNoLimbW
  exact h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

omit [XHost] in
/-- An interned node is found by `intern2` (find first: H2's image of `intern`), the store unchanged. -/
theorem intern_of_node {st : Store} {r : Handle} {v : Node} (hwf : st.WF) (hn : st.node? r = some v) :
    st.intern2 v = some (r, st) := by
  have hidx : st.index[v]? = some r := (hwf.index v r).mpr hn
  unfold Store.intern2
  rw [hidx]

omit [XHost] in
/-- **The natives' `BoolsOK` from the whole view's `KeptMore.bools`** at a well-formed store. -/
theorem boolsOK_of_keptMore {fe : EnvV} {k : KeptW} {σ : RState} (h : KeptMore fe k σ) (hwf : σ.store.WF) :
    ConLecheX86.F2.Prove.Nat.Node.BoolsOK σ.store (fe.wk.get .boolTrueName) (fe.wk.get .boolFalseName) k.bt k.bf := by
  obtain ⟨nil, h0, h1, h2⟩ := h.bools
  exact ⟨nil, intern_of_node hwf h0, intern_of_node hwf h1, intern_of_node hwf h2⟩

omit [XHost] in
/-- The limb space's size in bytes is a whole number of words. -/
theorem eight_mul_limbWords :
    8 * (ConLecheX86.F2.Model.Layout.C_LIMB / 8) = ConLecheX86.F2.Model.Layout.C_LIMB := by
  unfold ConLecheX86.F2.Model.Layout.C_LIMB
  rfl

/-- **The limb part of the whole view.** -/
def limbPartWhole {L2 : Lim2} (L : WholeLaws L2) : LimbPart (wholeKView L) where
  lsp := fun k => k.lsp
  bt := fun k => k.bt
  bf := fun k => k.bf
  rest := keptNoLimbW
  cells := keptCellsW_limb
  upd := fun k l => { k with lsp := l }
  upd_lsp := fun _ _ => rfl
  upd_bt := fun _ _ => rfl
  upd_bf := fun _ _ => rfl
  upd_rest := fun _ _ _ _ => rfl
  upd_ok := fun {_ _ k _} l hl h => ⟨{ h.1 with }, { h.2 with limbLen := by show l.length = _; rw [hl]; exact h.2.limbLen }⟩
  upd_geom := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩
  acc := fun {_ _ k _ _ _} h ha => by
    show WrOK (limbW _) (8 * k.lsp.length)
    rw [h.2.limbLen, ConLecheX86.F2.Prove.View.eight_mul_limbWords]
    exact ha.2.2.2.2.2.2.2.1
  len := fun h => h.2.limbLen
  bools := fun h hok => boolsOK_of_keptMore h.2 hok.wf

end ConLecheX86.F2.Prove.View
