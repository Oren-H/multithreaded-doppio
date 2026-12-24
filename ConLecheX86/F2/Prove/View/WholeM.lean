import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.Prove.View.WholeM
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.M1.Layout
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F0.LayoutMap

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.Kept
open ConLecheX86.Prove.F0.LayoutMap
open ConLecheX86.F2.Prove.View (KeptW KeptOKW keptGeomW wT wTGeom wEnv wEnvCells wEnvOK wEnvAcc WholeImg)
open ConLecheX86.Prove.View (hOKW LitBasisWk RBase oRuleB oRuleM oRuleS oLeqvB oLeqvM oLeqvS)

namespace ConLecheX86.F2.Prove.View.WholeM
open_if_ns ConLecheX86.Prove.View.WholeM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.View

variable [XHost]

def keptAccW (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S B : BitVec 64) (k : KeptW) : Prop :=
  WrOK k.x.mbase (8 * k.x.slots.length) ∧ (WrOK k.x.rbase (8 * k.x.recs.length) ∧ WrOK k.x.base2 ConLecheX86.Hand.Prove.F0.X2Layout.C_X2_BYTES) ∧
    WrOK k.p.base (8 * k.p.ws.length) ∧ (WrOK k.rule.base (8 * k.rule.ws.length) ∧ WrOK (S + 56098816#64) 524288) ∧
    WrOK k.leqv.base (8 * k.leqv.ws.length) ∧ WrOK k.wb (8 * k.walk.length) ∧
    k.wb.toNat + 8 * k.walk.length ≤ 2 ^ 64 ∧
    WrOK (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) M.cLimb ∧ S.toNat + M.endB ≤ 2 ^ 64 ∧
    WrOK k.l.base (8 * k.l.ws.length) ∧ k.lbvI.acc S ∧ T1Acc B k.t1m ∧ SideAcc k.t2m ∧ ConLecheX86.F2.Prove.Kept.MemoTable.MemAcc S k.mem

def keptCellsW (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S _B : BitVec 64) (k : KeptW) : SepProp :=
  XCells S k.x ∗ PairCells S k.p ∗ LGCells S k.l ∗ LitCell S k.lr ∗ DCells S oRuleB oRuleM oRuleS k.rule ∗
    DCells S oLeqvB oLeqvM oLeqvS k.leqv ∗
    ((S + 928#64) ↦₆₄ k.wb) ∗ ((S + 532#64) ↦₃₂ k.gen) ∗ (k.wb ↦₆₄* k.walk) ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗ ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗
    k.lbvI.cells S ∗ T1MCells S k.t1m ∗ T2MCells S k.t2m ∗ F2.Prove.View.irTailW S k

abbrev keptRestW (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S : BitVec 64) (k : KeptW) : SepProp :=
  XCells S k.x ∗ PairCells S k.p ∗ LGCells S k.l ∗ LitCell S k.lr ∗ DCells S oRuleB oRuleM oRuleS k.rule ∗
    DCells S oLeqvB oLeqvM oLeqvS k.leqv ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) k.lsp ∗ ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗
    k.lbvI.cells S ∗ T1MCells S k.t1m ∗ T2MCells S k.t2m ∗ F2.Prove.View.irTailW S k

omit [XHost] in
theorem keptCellsW_split (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S B : BitVec 64) (k : KeptW) :
    keptCellsW M S B k = (keptRestW M S k ∗ F2.Prove.View.walkCellsW S k) := by
  have h : ∀ a b l c d e w1 w2 w3 i1 i2 i3 i4 i5 i6 i7 i8 : SepProp,
      (a ∗ b ∗ l ∗ c ∗ d ∗ e ∗ w1 ∗ w2 ∗ w3 ∗ i1 ∗ i2 ∗ i3 ∗ i4 ∗ i5 ∗ i6 ∗ i7 ∗ i8) =
      ((a ∗ b ∗ l ∗ c ∗ d ∗ e ∗ i1 ∗ i2 ∗ i3 ∗ i4 ∗ i5 ∗ i6 ∗ i7 ∗ i8) ∗ (w1 ∗ w2 ∗ w3)) := by
    intro a b l c d e w1 w2 w3 i1 i2 i3 i4 i5 i6 i7 i8
    simp only [sepConj_assoc]
    rw [← sepConj_assoc w2 w3 (i1 ∗ i2 ∗ i3 ∗ i4 ∗ i5 ∗ i6 ∗ i7 ∗ i8),
      ← sepConj_assoc w1 (w2 ∗ w3) (i1 ∗ i2 ∗ i3 ∗ i4 ∗ i5 ∗ i6 ∗ i7 ∗ i8),
      sepConj_comm (w1 ∗ w2 ∗ w3) (i1 ∗ i2 ∗ i3 ∗ i4 ∗ i5 ∗ i6 ∗ i7 ∗ i8)]
    simp only [sepConj_assoc]
  unfold keptCellsW
  exact h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

def WholeCells (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S B : BitVec 64) (x : WholeImg) : SepProp :=
  StoreCells2 B S x.img ∗ wT.cells S x.tv ∗ wEnvCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    keptCellsW M S B x.kept

structure KeptMore (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (fe : EnvV) (k : KeptW) (σ : RState) : Prop where
  live : (∀ (e : Bool) (sl : Slot) (key v : Handle), ((σ.memos e).get sl).get? key = some v →
    ConLecheX86.Prove.F7.LiveE σ.store v) ∧ ConLecheX86.Prove.F7.HeadLam σ
  wfit : k.wb.toNat + 8 * Walk.aWords ≤ 2 ^ 64
  lsBack : ∀ u v, σ.lsimp.get? u = some v → ∃ lu,
    σ.store.decodeL u = some lu ∧ σ.store.decodeL v = some (Level.simplify lu)
  liveT89 : ∀ h v, ((σ.constTy.get? h = some v ∧ v ≠ 1) ∨ σ.constVal.get? h = some v) → ConLecheX86.Prove.F7.LiveE σ.store v
  liveRB : ∀ key v, σ.RuleHas key v → ConLecheX86.Prove.F7.LiveE σ.store v
  maxNat : σ.maxNatSize = ConLeche.Cached.maxNatSizeDefault
  limbLen : k.lsp.length = M.cLimb / 8
  bools : ∃ nil : Handle, σ.store.node? nil = some (.ls []) ∧
    σ.store.node? k.bt.toNat = some (.e (.const (fe.wk.get .boolTrueName) nil)) ∧
    σ.store.node? k.bf.toNat = some (.e (.const (fe.wk.get .boolFalseName) nil))
  lit : LitBasisWk σ.store fe k.lr ∧ LitResOK σ.store k.lr
  res : RBase σ.store fe
  lrHi : k.lr.toNat % 2 ^ 8 < 8
  llive : ConLecheX86.Prove.Kept.LocLive σ
  mem : ConLecheX86.F2.Prove.Kept.MemoTable.KeptTblOK fe σ k.mem

omit [XHost] in
theorem KeptMore.of_view {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {fe fe' : EnvV} {k : KeptW} {σ : RState} (hb : fe'.base = fe.base)
    (hw : fe'.wk = fe.wk) (h : KeptMore M fe k σ) : KeptMore M fe' k σ :=
  { h with
    bools := by rw [hw]; exact h.bools
    lit := by
      refine ⟨?_, h.lit.2⟩
      have hl := h.lit.1
      unfold ConLecheX86.Prove.View.LitBasisWk ConLecheX86.Prove.View.foundBaseWk at hl ⊢
      rw [hb, hw]
      exact hl
    res := ConLecheX86.Prove.View.RBase.of_view hb hw h.res
    mem := ConLecheX86.F2.Prove.Kept.MemoTable.KeptTblOK.view hb h.mem }

abbrev keptOKW (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L2 : Lim2) (fe : EnvV) (img : StoreImg2) (k : KeptW) (σ : RState) : Prop :=
  KeptOKW L2 fe img k σ ∧ KeptMore M fe k σ

def withLsp (k : KeptW) (n : Nat) : KeptW := { k with lsp := List.replicate n 0 }

omit [XHost] in
theorem keptOKW_withLsp {L2 : Lim2} {fe : EnvV} {img : StoreImg2} {k : KeptW} {σ : RState} (n : Nat)
    (h : KeptOKW L2 fe img k σ) : KeptOKW L2 fe img (withLsp k n) σ :=
  ⟨h.krel, h.t89, h.t11, h.side, h.leqvVals, h.inst, h.walkLen, h.stamps, h.lrel, h.lbound, h.hbound, h.lbvLen, h.lbvFit, h.lbvOK,
    h.geom⟩

omit [XHost] in
theorem keptOKW_ofLsp {L2 : Lim2} {fe : EnvV} {img : StoreImg2} {k : KeptW} {σ : RState} (n : Nat)
    (h : KeptOKW L2 fe img (withLsp k n) σ) : KeptOKW L2 fe img k σ :=
  ⟨h.krel, h.t89, h.t11, h.side, h.leqvVals, h.inst, h.walkLen, h.stamps, h.lrel, h.lbound, h.hbound, h.lbvLen, h.lbvFit, h.lbvOK,
    h.geom⟩

omit [XHost] in
theorem keptMore_toOld {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {fe : EnvV} {k : KeptW} {σ : RState} (h : KeptMore M fe k σ) :
    F2.Prove.View.KeptMore fe (withLsp k (ConLecheX86.F2.Model.Layout.C_LIMB / 8)) σ :=
  ⟨h.live, h.wfit, h.lsBack, h.liveT89, h.liveRB, h.maxNat, List.length_replicate, h.bools, h.lit, h.res, h.lrHi, h.llive, h.mem⟩

omit [XHost] in
theorem keptMore_ofOld {M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap} {fe : EnvV} {k : KeptW} {σ : RState} (n : Nat)
    (h : F2.Prove.View.KeptMore fe (withLsp k n) σ) (hl : k.lsp.length = M.cLimb / 8) :
    KeptMore M fe k σ :=
  ⟨h.live, h.wfit, h.lsBack, h.liveT89, h.liveRB, h.maxNat, hl, h.bools, h.lit, h.res, h.lrHi, h.llive, h.mem⟩

theorem kept_stepM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : F2.Prove.View.WholeLaws L2) {fe : EnvV} {img img' : StoreImg2}
    {k : KeptW} {σ : RState} {st' : Store} (h : keptOKW M L2 fe img k σ) (hi : StoreImgOK2 σ.store img)
    (hx : σ.store.Ext st') (hs : ConLecheX86.F2.Prove.F7.StoreStep2 σ.store st' img img') :
    keptOKW M L2 fe img' k { σ with store := st' } := by
  have h' := L.kept_step (k := withLsp k (ConLecheX86.F2.Model.Layout.C_LIMB / 8))
    ⟨keptOKW_withLsp _ h.1, keptMore_toOld h.2⟩ hi hx hs
  exact ⟨keptOKW_ofLsp _ h'.1, keptMore_ofOld _ h'.2 h.2.limbLen⟩

/-- A knot call keeps the kept tables' places and sizes, so their access facts over the map (the kept memo field's
by `MemoTable.MemAcc.same`). -/
theorem keptGeom_accM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {S B : BitVec 64} {a b : KeptW} (hg : keptGeomW a b) (ha : keptAccW M S B a) :
    keptAccW M S B b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, hm⟩ := hg
  have hmem : ConLecheX86.F2.Prove.Kept.MemoTable.MemAcc S b.mem := ConLecheX86.F2.Prove.Kept.MemoTable.MemAcc.same hm ha.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp only [keptAccW, ConLecheX86.F2.Prove.View.KeptW.lbvI, ConLecheX86.Prove.F5.Read.LbvImg.acc,
    ConLecheX86.Prove.Store.SideAcc, ConLecheX86.Prove.Store.T1Acc, ConLecheX86.Prove.Store.SideImg.n] at ha ⊢
  obtain ⟨h16, h16'⟩ := Prod.mk.inj h16
  obtain ⟨h3, h3'⟩ := Prod.mk.inj h3
  rw [h1, h2, h3, h3', h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h16', h17, h18, h19]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, -⟩ := ha
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, hmem⟩

/-! ## The whole image over the map -/

/-- **The image stands for the model state** over the map. -/
def WholeRep (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L2 : Lim2) (fe : EnvV) (x : WholeImg) (σ : RState) : Prop :=
  StoreImgOK2 σ.store x.img ∧ wT.ok σ.store x.img x.tv ∧ wEnvOK fe σ.store x.img x.env ∧
    hOKW fe σ.store x.hs ∧ keptOKW M L2 fe x.img x.kept σ

/-- **Its access facts** over the map. -/
def WholeAcc (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S B : BitVec 64) (x : WholeImg) : Prop :=
  StoreAcc2 B S x.img ∧ wT.acc S x.tv ∧ wEnvAcc S B x.env ∧ keptAccW M S B x.kept

def wholeKView (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : F2.Prove.View.WholeLaws L2) : F2.Prove.F7.KView where
  T := wT
  tGeom := wTGeom
  Env := wEnv
  envCells := wEnvCells
  envOK := wEnvOK
  envAcc := wEnvAcc
  Kept := KeptW
  keptCells := keptCellsW M
  keptOK := keptOKW M L2
  keptAcc := keptAccW M
  keptGeom := keptGeomW
  hOK := hOKW
  payload := L.payload
  env_step := L.env_step
  h_step := L.h_step
  kept_step := fun h hi hx hs => kept_stepM M L h hi hx hs
  tGeom_refl := fun _ => ⟨rfl, rfl, rfl⟩
  tGeom_trans := fun h1 h2 => ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩
  tGeom_acc := L.tGeom_acc
  keptGeom_refl := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩
  keptGeom_trans := fun h1 h2 =>
    ⟨h2.1.trans h1.1,
      h2.2.1.trans h1.2.1,
      h2.2.2.1.trans h1.2.2.1,
      h2.2.2.2.1.trans h1.2.2.2.1,
      h2.2.2.2.2.1.trans h1.2.2.2.2.1,
      h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  keptGeom_acc := fun hg ha => keptGeom_accM M hg ha
  envG := ConLecheX86.Prove.Env.EnvGrow
  envG_refl := ConLecheX86.Prove.Env.EnvGrow.refl
  envG_trans := fun h1 h2 => ConLecheX86.Prove.Env.EnvGrow.trans h1 h2

end ConLecheX86.F2.Prove.View.WholeM

/-! Axiom prints: bare in this commit; guarded from its build. -/