import ConLecheX86.F2.Prove.View.LimbView
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.Kept
open_if_ns ConLecheX86.Prove.F0.LayoutMap
open_if_ns ConLecheX86.F2.Prove.F0.LayoutMap

namespace ConLecheX86.F2.Prove.View.LimbViewM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.View

variable [XHost]

structure LimbPart (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : F2.Prove.F7.KView) where
  lsp : V.Kept → List (BitVec 64)
  bt : V.Kept → BitVec 64
  bf : V.Kept → BitVec 64
  /-- the kept cells other than the limb space and the bool words -/
  rest : BitVec 64 → BitVec 64 → V.Kept → SepProp
  cells : ∀ S B k, V.keptCells S B k =
    rest S B k ∗ (ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) (lsp k) ∗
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
    WrOK (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) (8 * (lsp k).length)
  len : ∀ {fe img k σ}, V.keptOK fe img k σ → (lsp k).length = M.cLimb / 8
  bools : ∀ {fe img k σ}, V.keptOK fe img k σ → StoreImgOK2 σ.store img →
    ConLecheX86.F2.Prove.Nat.Node.BoolsOK σ.store (fe.wk.get .boolTrueName) (fe.wk.get .boolFalseName) (bt k) (bf k)

/-- **The map's limb space is a whole number of 64-bit words.** -/
def LimbWordsOK (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) : Prop := 8 ∣ M.cLimb

omit [XHost] in
/-- The full map's limb space is `268435456` words. -/
theorem limbWordsOK_full : LimbWordsOK ConLecheX86.F2.Prove.F0.LayoutMap.full := ⟨268435456, rfl⟩

omit [XHost] in
/-- The small map's limb space is `67108928` words. -/
theorem limbWordsOK_small (L : Nat) : LimbWordsOK (ConLecheX86.F2.Prove.F0.LayoutMap.small L) := ⟨67108928, rfl⟩

omit [XHost] in
/-- **`eight_mul_limbWords` over the map.** -/
theorem eight_mul_limbWords {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} (h : LimbWordsOK M) : 8 * (M.cLimb / 8) = M.cLimb :=
  Nat.mul_div_cancel' h

omit [XHost] in
theorem limbWordsOK_of_is {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {L : Nat} (hM : M.Is L) : LimbWordsOK M := by
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · exact limbWordsOK_full
  · exact limbWordsOK_small L

def KeptCellsLimbM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) : Prop :=
  ∀ (S B : BitVec 64) (k : F2.Prove.View.KeptW),
    F2.Prove.View.WholeM.keptCellsW M S B k =
      ConLecheX86.F2.Prove.View.keptNoLimbW S B k ∗
        (ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗
          ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf)

omit [XHost] in
theorem keptCellsLimbM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) : KeptCellsLimbM M := fun S B k => by
  have h : ∀ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 lm bo v m1 m2 : SepProp,
      (a1 ∗ a2 ∗ a3 ∗ a4 ∗ a5 ∗ a6 ∗ a7 ∗ a8 ∗ a9 ∗ a10 ∗ a11 ∗ a12 ∗ a13 ∗ a14 ∗ lm ∗ bo ∗ v ∗ m1 ∗ m2) =
      ((a1 ∗ a2 ∗ a3 ∗ a4 ∗ a5 ∗ a6 ∗ a7 ∗ a8 ∗ a9 ∗ a10 ∗ a11 ∗ a12 ∗ a13 ∗ a14 ∗ v ∗ m1 ∗ m2) ∗ (lm ∗ bo)) := by
    intro a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 lm bo v m1 m2
    ac_rfl
  unfold F2.Prove.View.WholeM.keptCellsW ConLecheX86.F2.Prove.View.keptNoLimbW
  exact h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

def limbPartWhole (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : F2.Prove.View.WholeLaws L2)
    (hc : KeptCellsLimbM M := keptCellsLimbM M) (hw : LimbWordsOK M) :
    LimbPart M (F2.Prove.View.WholeM.wholeKView M L) where
  lsp := fun k => k.lsp
  bt := fun k => k.bt
  bf := fun k => k.bf
  rest := ConLecheX86.F2.Prove.View.keptNoLimbW
  cells := hc
  upd := fun k l => { k with lsp := l }
  upd_lsp := fun _ _ => rfl
  upd_bt := fun _ _ => rfl
  upd_bf := fun _ _ => rfl
  upd_rest := fun _ _ _ _ => rfl
  upd_ok := fun {_ _ k _} l hl h =>
    ⟨{ h.1 with }, { h.2 with limbLen := by show l.length = _; rw [hl]; exact h.2.limbLen }⟩
  upd_geom := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩
  acc := fun {_ _ k _ _ _} h ha => by
    show WrOK (ConLecheX86.Prove.View.WholeM.limbW M.toLMap _) (8 * k.lsp.length)
    rw [h.2.limbLen, eight_mul_limbWords hw]
    exact ha.2.2.2.2.2.2.2.1
  len := fun h => h.2.limbLen
  bools := fun h hok =>
    ConLecheX86.F2.Prove.View.boolsOK_of_keptMore
      (k := F2.Prove.View.WholeM.withLsp _ (ConLecheX86.F2.Model.Layout.C_LIMB / 8))
      (F2.Prove.View.WholeM.keptMore_toOld h.2) hok.wf

end ConLecheX86.F2.Prove.View.LimbViewM
