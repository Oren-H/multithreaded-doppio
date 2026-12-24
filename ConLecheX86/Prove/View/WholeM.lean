import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.M1.Layout

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept
open ConLecheX86.Prove.F0.LayoutMap
open ConLecheX86.Prove.View (KeptW KeptOKW keptGeomW wT wTGeom wEnv wEnvCells wEnvOK wEnvAcc hOKW
  WholeImg LitBasisWk RBase oRuleB oRuleM oRuleS oLeqvB oLeqvM oLeqvS)

namespace ConLecheX86.Prove.View.WholeM

variable [XHost]

/-- The limb space's base over the map: `entry_layout` writes `S + 712 := W' + M.limb` (`S = W'`). -/
def limbW (M : LMap) (S : BitVec 64) : BitVec 64 := S + BitVec.ofNat 64 M.limb

def keptAccW (M : LMap) (S _B : BitVec 64) (k : KeptW) : Prop :=
  WrOK k.x.mbase (8 * k.x.slots.length) ∧ WrOK k.x.rbase (8 * k.x.recs.length) ∧
    WrOK k.p.base (8 * k.p.ws.length) ∧ WrOK k.rule.base (8 * k.rule.ws.length) ∧
    WrOK k.leqv.base (8 * k.leqv.ws.length) ∧ WrOK k.wb (8 * k.walk.length) ∧
    k.wb.toNat + 8 * k.walk.length ≤ 2 ^ 64 ∧
    WrOK (limbW M S) M.cLimb ∧ S.toNat + M.endB ≤ 2 ^ 64 ∧
    WrOK k.l.base (8 * k.l.ws.length) ∧ k.lbvI.acc S

def keptCellsW (M : LMap) (S _B : BitVec 64) (k : KeptW) : SepProp :=
  XCells S k.x ∗ PairCells S k.p ∗ LGCells S k.l ∗ LitCell S k.lr ∗ DCells S oRuleB oRuleM oRuleS k.rule ∗
    DCells S oLeqvB oLeqvM oLeqvS k.leqv ∗
    ((S + 928#64) ↦₆₄ k.wb) ∗ ((S + 532#64) ↦₃₂ k.gen) ∗ (k.wb ↦₆₄* k.walk) ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗
    ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (limbW M S) k.lsp ∗ ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗
    k.lbvI.cells S

def WholeCells (M : LMap) (S B : BitVec 64) (x : WholeImg) : SepProp :=
  StoreCells B S x.img ∗ wT.cells S x.tv ∗ wEnvCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    keptCellsW M S B x.kept

structure KeptMore (M : LMap) (fe : EnvV) (k : KeptW) (σ : RState) : Prop where
  live : (∀ (e : Bool) (sl : Slot) (key v : Handle), ((σ.memos e).get sl).get? key = some v →
    ConLecheX86.Prove.F7.LiveE σ.store v) ∧ ConLecheX86.Prove.F7.HeadLam σ
  wfit : k.wb.toNat + 8 * Walk.aWords ≤ 2 ^ 64
  lsBack : ∀ u v, σ.lsimp.get? u = some v → ∃ lu,
    σ.store.decodeL u = some lu ∧ σ.store.decodeL v = some (Level.simplify lu)
  liveT89 : ∀ h v, ((σ.constTy.get? h = some v ∧ v ≠ 1) ∨ σ.constVal.get? h = some v) → ConLecheX86.Prove.F7.LiveE σ.store v
  liveRB : ∀ key v, σ.ruleBody.get? key = some v → ConLecheX86.Prove.F7.LiveE σ.store v
  maxNat : σ.maxNatSize = ConLeche.Cached.maxNatSizeDefault
  limbLen : k.lsp.length = M.cLimb / 8
  bools : ∃ nil : Handle, σ.store.node? nil = some (.ls []) ∧
    σ.store.node? k.bt.toNat = some (.e (.const (fe.wk.get .boolTrueName) nil)) ∧
    σ.store.node? k.bf.toNat = some (.e (.const (fe.wk.get .boolFalseName) nil))
  lit : LitBasisWk σ.store fe k.lr ∧ LitResOK σ.store k.lr
  res : RBase σ.store fe
  lrHi : k.lr.toNat % 2 ^ 8 < 8
  llive : ConLecheX86.Prove.Kept.LocLive σ

abbrev keptOKW (M : LMap) (fe : EnvV) (img : StoreImg) (k : KeptW) (σ : RState) : Prop :=
  KeptOKW fe img k σ ∧ KeptMore M fe k σ

def withLsp (k : KeptW) (n : Nat) : KeptW := { k with lsp := List.replicate n 0 }

omit [XHost] in
theorem keptOKW_withLsp {fe : EnvV} {img : StoreImg} {k : KeptW} {σ : RState} (n : Nat) (h : KeptOKW fe img k σ) :
    KeptOKW fe img (withLsp k n) σ :=
  ⟨h.krel, h.t89, h.t11, h.side, h.leqvVals, h.inst, h.walkLen, h.stamps, h.lrel, h.lbound, h.hbound, h.lbvLen, h.lbvFit, h.lbvOK,
    h.geom⟩

omit [XHost] in
theorem keptOKW_ofLsp {fe : EnvV} {img : StoreImg} {k : KeptW} {σ : RState} (n : Nat)
    (h : KeptOKW fe img (withLsp k n) σ) : KeptOKW fe img k σ :=
  ⟨h.krel, h.t89, h.t11, h.side, h.leqvVals, h.inst, h.walkLen, h.stamps, h.lrel, h.lbound, h.hbound, h.lbvLen, h.lbvFit, h.lbvOK,
    h.geom⟩

omit [XHost] in
theorem keptMore_toOld {M : LMap} {fe : EnvV} {k : KeptW} {σ : RState} (h : KeptMore M fe k σ) :
    ConLecheX86.Prove.View.KeptMore fe (withLsp k (ConLecheX86.Model.Layout.C_LIMB / 8)) σ :=
  ⟨h.live, h.wfit, h.lsBack, h.liveT89, h.liveRB, h.maxNat, List.length_replicate, h.bools, h.lit, h.res, h.lrHi, h.llive⟩

omit [XHost] in
theorem keptMore_ofOld {M : LMap} {fe : EnvV} {k : KeptW} {σ : RState} (n : Nat)
    (h : ConLecheX86.Prove.View.KeptMore fe (withLsp k n) σ) (hl : k.lsp.length = M.cLimb / 8) :
    KeptMore M fe k σ :=
  ⟨h.live, h.wfit, h.lsBack, h.liveT89, h.liveRB, h.maxNat, hl, h.bools, h.lit, h.res, h.lrHi, h.llive⟩

theorem kept_stepM (M : LMap) (L : ConLecheX86.Prove.View.WholeLaws) {fe : EnvV} {img img' : StoreImg} {k : KeptW}
    {σ : RState} {st' : Store} (h : keptOKW M fe img k σ) (hi : StoreImgOK σ.store img) (hx : σ.store.Ext st')
    (hs : ConLecheX86.Prove.F7.StoreStep σ.store st' img img') :
    keptOKW M fe img' k { σ with store := st' } := by
  have h' := L.kept_step (k := withLsp k (ConLecheX86.Model.Layout.C_LIMB / 8))
    ⟨keptOKW_withLsp _ h.1, keptMore_toOld h.2⟩ hi hx hs
  exact ⟨keptOKW_ofLsp _ h'.1, keptMore_ofOld _ h'.2 h.2.limbLen⟩

/-- A knot call keeps the kept tables' places and sizes, so their access facts over the map. -/
theorem keptGeom_accM (M : LMap) {S B : BitVec 64} {a b : KeptW} (hg : keptGeomW a b) (ha : keptAccW M S B a) :
    keptAccW M S B b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hg
  simp only [keptAccW, KeptW.lbvI, ConLecheX86.Prove.F5.Read.LbvImg.acc] at ha ⊢
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  exact ha

/-! ## The whole image over the map -/

/-- **The image stands for the model state** over the map. -/
def WholeRep (M : LMap) (fe : EnvV) (x : WholeImg) (σ : RState) : Prop :=
  StoreImgOK σ.store x.img ∧ wT.ok σ.store x.img x.tv ∧ wEnvOK fe σ.store x.img x.env ∧
    hOKW fe σ.store x.hs ∧ keptOKW M fe x.img x.kept σ

/-- **Its access facts** over the map. -/
def WholeAcc (M : LMap) (S B : BitVec 64) (x : WholeImg) : Prop :=
  StoreAcc B S x.img ∧ wT.acc S x.tv ∧ wEnvAcc S B x.env ∧ keptAccW M S B x.kept

def wholeKView (M : LMap) (L : ConLecheX86.Prove.View.WholeLaws) : ConLecheX86.Prove.F7.KView where
  T := wT
  tGeom := wTGeom
  Env := wEnv
  envCells := wEnvCells
  envOK := wEnvOK
  envAcc := wEnvAcc
  Kept := KeptW
  keptCells := keptCellsW M
  keptOK := keptOKW M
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
  keptGeom_refl := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  keptGeom_trans := fun h1 h2 =>
    ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
      h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.1,
      h2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  keptGeom_acc := fun hg ha => keptGeom_accM M hg ha
  envG := ConLecheX86.Prove.Env.EnvGrow
  envG_refl := ConLecheX86.Prove.Env.EnvGrow.refl
  envG_trans := fun h1 h2 => ConLecheX86.Prove.Env.EnvGrow.trans h1 h2

end ConLecheX86.Prove.View.WholeM

/-! Axiom prints: bare in this commit; guarded from its build. -/
