import ConLecheX86.F2.FlushCone.Cap16.ZeroCMInst
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

namespace ConLecheX86.F2.Prove.Cap16.ZeroAfter

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl (DeclImg)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR fvW)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.Cap16.BvarSweep (BvarView)
open ConLecheX86.F2.Flush.Rehash (RehashView2)
open ConLecheX86.F2.Prove.Cap16.PartZero (M3W M3Pure)
open ConLecheX86.F2.Prove.F9.FlushInst (theFlushCM DeclFacts2)
open ConLecheX86.F2.Prove.Cap16.PartStep (ICM)
open ConLecheX86.F2.Prove.Cap16.DataCM (dataCM)
open ConLecheX86.F2.Prove.Cap16.PartZeroCM (szOf gzOf zsOf)
open ConLecheX86.F2.Prove.Cap16.StepZero (WalkCond)

section
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
  (W : BvarView (ICM M F11 Front Lw L)) (DF : DeclFacts2 L2)
  {RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W}
  {promote : St L2 → DG (theOuterCM F11 Front M Lw) → St L2 → DG (theOuterCM F11 Front M Lw) → Prop}
  (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)

def RVImg : Prop :=
  ∀ (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)),
    (RV.img S B s g).tapp = g.w.img.tapp ∧ (RV.img S B s g).tlam = g.w.img.tlam ∧
      (RV.img S B s g).tpi = g.w.img.tpi ∧ (RV.img S B s g).fl = g.w.img.fl ∧ (RV.img S B s g).old = g.w.img.old

def WStore : Prop := ∀ s : St L2, W.store s = s.core.store

def ZavPre (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64)) : Prop :=
  RVImg M F11 Front Lw L W DF (RV := RV) ∧ WStore M F11 Front Lw L W ∧
    M3Pure (theFlushCM M F11 Front Lw L DF) W RV (dataCM M F11 Front Lw L scan) promote S B s' g' w ∧
    WalkCond (zsOf M F11 Front Lw L W S B d s' g' w).toZsArgs gw aw ∧
    w.s.core.store.cap = w.g.o.2.arenaEnd.toNat ∧
    StoreImgOK2 w.st2 w.img2 ∧
    (ConLecheX86.F2.Prove.Kept.T12Rel L2 (szOf M F11 Front Lw L S B d s' g' w).rs
        (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img.us (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.kept.t1m
        (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.kept.t2m ∧
      ConLecheX86.F2.Prove.View.T89Rel (szOf M F11 Front Lw L S B d s' g' w).rs
        (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img.us ∧
      ConLecheX86.F2.Prove.View.T11Rel (szOf M F11 Front Lw L S B d s' g' w).rs
        (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img.us)

/-- **(a1) The store quarter without the hot tables**: the store after the step is well formed, the
joined arena stands for its nodes, the top and limit words are its top and capacity, and the access facts. The
arena's length is where the `cap = arenaEnd` premise is used. -/
def ZavArena : Prop :=
  ∀ (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64)),
    ZavPre M F11 Front Lw L W DF (RV := RV) (promote := promote) scan S B d s' g' w gw aw →
    (szOf M F11 Front Lw L S B d s' g' w).rs.store.WF2 ∧
      ArenaOK2 (szOf M F11 Front Lw L S B d s' g' w).rs.store (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img.us ∧
      (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img.top = (szOf M F11 Front Lw L S B d s' g' w).rs.store.top ∧
      (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img.limit = (szOf M F11 Front Lw L S B d s' g' w).rs.store.cap ∧
      (ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B →
        StoreAcc2 B S (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img)

/-- **(a2) The three hot tables** at the store after the step, and what stands behind a node of three units. -/
def ZavHot : Prop :=
  ∀ (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64)),
    ZavPre M F11 Front Lw L W DF (RV := RV) (promote := promote) scan S B d s' g' w gw aw →
    ConLecheX86.Hand.Prove.Store.HotSeq.HotOKs keyApp
        (ConLecheX86.Hand.Prove.Store.HotNear.BehindEx placeApp) (szOf M F11 Front Lw L S B d s' g' w).rs.store (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img.tapp ∧
      ConLecheX86.Hand.Prove.Store.HotWay.HotOKw .bin keyLam (ConLecheX86.Hand.Prove.Store.HotNear.BehindEx placeApp)
        (szOf M F11 Front Lw L S B d s' g' w).rs.store (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img.tlam ∧
      ConLecheX86.Hand.Prove.Store.HotWay.HotOKw .bin keyPi (ConLecheX86.Hand.Prove.Store.HotNear.BehindEx placeApp)
        (szOf M F11 Front Lw L S B d s' g' w).rs.store (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img.tpi ∧
      BehindOK (szOf M F11 Front Lw L S B d s' g' w).rs.store (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img.us

/-- **(b) The T-tables quarter**: `wT.ok` at the store after the step, and `wT.acc`. -/
def ZavT : Prop :=
  ∀ (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64)),
    ZavPre M F11 Front Lw L W DF (RV := RV) (promote := promote) scan S B d s' g' w gw aw →
    ConLecheX86.F2.Prove.View.wT.ok (szOf M F11 Front Lw L S B d s' g' w).rs.store
        (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.tv ∧
      (ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B →
        ConLecheX86.F2.Prove.View.wT.acc S (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.tv)

def ZavEnv : Prop :=
  ∀ (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64)),
    ZavPre M F11 Front Lw L W DF (RV := RV) (promote := promote) scan S B d s' g' w gw aw →
    ConLecheX86.F2.Prove.View.wEnvOK (fvW (szOf M F11 Front Lw L S B d s' g' w))
        (szOf M F11 Front Lw L S B d s' g' w).rs.store (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img
        (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.env ∧
      ConLecheX86.Prove.View.hOKW (fvW (szOf M F11 Front Lw L S B d s' g' w))
        (szOf M F11 Front Lw L S B d s' g' w).rs.store (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.hs ∧
      (ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B →
        ConLecheX86.F2.Prove.View.wEnvAcc S B (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.env)

/-- **(d) The four tables' geometry**: `TabsZeroOK` at the joined image and the generation table. -/
def ZavTabs : Prop :=
  ∀ (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64)),
    ZavPre M F11 Front Lw L W DF (RV := RV) (promote := promote) scan S B d s' g' w gw aw →
    TabsZeroOK2 (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.tv.gen

/-- **Nothing is open after the zero step**: the promotion and the zero step leave what is open, and nothing is open before them. -/
theorem opened_after {S B : BitVec 64} {d : DeclImg} {s' : St L2} {g' : DG (theOuterCM F11 Front M Lw)}
    {w : M3W (ICM M F11 Front Lw L)} {gw : BitVec 32} {aw : List (BitVec 64)}
    (hpre : ZavPre M F11 Front Lw L W DF (RV := RV) (promote := promote) scan S B d s' g' w gw aw) :
    (szOf M F11 Front Lw L S B d s' g' w).rs.store.ctx = [] := by
  have hVQ : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Lw) M S B w.s w.g ∧
      ConLecheX86.F2.Compose.OuterCap.CapPureM M Lw w.s w.g.o.2 := hpre.2.2.1.2.2.2.2.2.2.1
  have hs : s' = ConLecheX86.F2.Prove.Cap16.PartStep.afterSt w.s w.g.o.2.promoTop.toNat w.st2 w.rho :=
    congrArg Prod.fst hpre.2.2.1.2.1
  have hag : w.st2.ctx = (W.store w.s).ctx := hpre.2.2.1.2.2.2.2.2.1.2.1.low.2
  rw [hpre.2.1 w.s] at hag
  subst hs
  exact hag.trans hVQ.1.2.2.2.2.2

/-! ## Conjuncts 5 and 6 of `AfterFacts`, and the statement of conjunct 4 -/

/-- **Conjunct 5**: the parser part after the step is the before state's, with the pin queue emptied.
`M3Pure` makes `s'` the promotion's `afterSt w.s ..`, which keeps `pst`, and `zeroSt` empties the queue. -/
theorem pst_after (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L))
    (hp : M3Pure (theFlushCM M F11 Front Lw L DF) W RV (dataCM M F11 Front Lw L scan) promote S B s' g' w) :
    (szOf M F11 Front Lw L S B d s' g' w).pst = { w.s.pst with parsed := #[], next := 0 } := by
  have hs : s' = ConLecheX86.F2.Prove.Cap16.PartStep.afterSt w.s w.g.o.2.promoTop.toNat w.st2 w.rho :=
    congrArg Prod.fst hp.2.1
  subst hs
  rfl

theorem pins_after (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L))
    (hp : M3Pure (theFlushCM M F11 Front Lw L DF) W RV (dataCM M F11 Front Lw L scan) promote S B s' g' w) :
    (szOf M F11 Front Lw L S B d s' g' w).pins = w.s.pins := by
  have hs : s' = ConLecheX86.F2.Prove.Cap16.PartStep.afterSt w.s w.g.o.2.promoTop.toNat w.st2 w.rho :=
    congrArg Prod.fst hp.2.1
  subst hs
  rfl

end

end ConLecheX86.F2.Prove.Cap16.ZeroAfter
