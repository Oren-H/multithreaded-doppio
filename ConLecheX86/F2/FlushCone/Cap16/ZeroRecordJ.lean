import ConLecheX86.F2.FlushCone.Cap16.ZeroCMInst
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.Decl (DeclImg)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.Cap16.BvarSweep (BvarView)
open ConLecheX86.F2.Flush.Rehash (RehashView2)

namespace ConLecheX86.F2.Prove.Cap16.PartZeroCM

open ConLecheX86.F2.Prove.Cap16.PartZero (M3W M3Pure ZeroStepCM)
open ConLecheX86.F2.Prove.Cap16.Part119 (PromoData ghost)
open ConLecheX86.F2.Prove.F9.FlushInst (theFlushCM DeclFacts2)
open ConLecheX86.F2.Prove.Cap16.PartStep (ICM)
open ConLecheX86.F2.Prove.Cap16.DataCM (dataCM)
open ConLecheX86.F2.Prove.Cap16.StepZero (ZeroCMF2 zeroLawsF2)

section
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat)
  {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : IfaceWholeLawsR L2 rd room cap preB)
  (W : BvarView (ICM M F11 Front Lw L)) (DF : DeclFacts2 L2)
  {RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W}
  {promote : St L2 → DG (theOuterCM F11 Front M Lw) → St L2 → DG (theOuterCM F11 Front M Lw) → Prop}

def AfterPre (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)
    (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64)) : Prop :=
  (∀ (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)),
      (RV.img S B s g).tapp = g.w.img.tapp ∧ (RV.img S B s g).tlam = g.w.img.tlam ∧
        (RV.img S B s g).tpi = g.w.img.tpi ∧ (RV.img S B s g).fl = g.w.img.fl ∧ (RV.img S B s g).old = g.w.img.old) ∧
    (∀ s : St L2, W.store s = s.core.store) ∧
    M3Pure (theFlushCM M F11 Front Lw L DF) W RV (dataCM M F11 Front Lw L scan) promote S B s' g' w ∧
    ConLecheX86.F2.Prove.Cap16.StepZero.WalkCond
      (zsOf M F11 Front Lw L W S B d s' g' w).toZsArgsJ.toZsArgs gw aw ∧
    w.s.core.store.cap = w.g.o.2.arenaEnd.toNat ∧
    ConLecheX86.Prove.Store.StoreImgOK2 w.st2 w.img2 ∧
    (ConLecheX86.F2.Prove.Kept.T12Rel L2 (szOf M F11 Front Lw L S B d s' g' w).rs
        (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img.us
        (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.kept.t1m
        (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.kept.t2m ∧
      ConLecheX86.F2.Prove.View.T89Rel (szOf M F11 Front Lw L S B d s' g' w).rs
        (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img.us ∧
      ConLecheX86.F2.Prove.View.T11Rel (szOf M F11 Front Lw L S B d s' g' w).rs
        (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img.us)

/-- **The eight facts about the state after the zero step** that `vAfterOf` asks for and `M3Pure` does not
carry. -/
def AfterFacts (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat) : Prop :=
  ∀ (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64)),
    AfterPre M F11 Front Lw L W DF (RV := RV) (promote := promote) scan S B d s' g' w gw aw →
    (∀ n : Handle, n < w.g.o.2.promoTop.toNat → w.st2.declOf n = w.s.core.store.declOf n) →
    (w.g.w.kept.bt.toNat < w.g.o.2.promoTop.toNat ∧ w.g.w.kept.bf.toNat < w.g.o.2.promoTop.toNat ∧
      ∀ nil : Handle, w.s.core.store.node? nil = some (.ls []) → nil < w.g.o.2.promoTop.toNat) →
    (W.scr S B w.s w.g = g'.o.2.scrBase) ∧
    (F11.cells S B w.s w.g.o.1.2.1 ⊢ F11.cells S B (szOf M F11 Front Lw L S B d s' g' w) w.g.o.1.2.1) ∧
    (Front.cells S B w.s w.g.o.1.2.2 ⊢
      Front.cells S B (szOf M F11 Front Lw L S B d s' g' w) w.g.o.1.2.2) ∧
    ConLecheX86.Link.InlineOK (szOf M F11 Front Lw L S B d s' g' w).rs.store
      (szOf M F11 Front Lw L S B d s' g' w).inl.1 (szOf M F11 Front Lw L S B d s' g' w).inl.2 ∧
    ((szOf M F11 Front Lw L S B d s' g' w).pst = { w.s.pst with parsed := #[], next := 0 }) ∧
    ((szOf M F11 Front Lw L S B d s' g' w).pins = w.s.pins) ∧
    ConLecheX86.F2.Compose.OuterCap.CapPureM M Lw (szOf M F11 Front Lw L S B d s' g' w)
      (gzOf M F11 Front Lw L S B d s' g' w gw aw).o.2 ∧
    ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Lw) M S B
      (szOf M F11 Front Lw L S B d s' g' w) (gzOf M F11 Front Lw L S B d s' g' w gw aw)

omit [XHost] in
/-- **A pure fact inside the second factor can be used to prove the whole entailment**. -/
theorem pure_inner_left {φ : Prop} {A P Q : SepProp} (h : φ → (A ∗ (⌜φ⌝ ∗ P) ⊢ Q)) :
    A ∗ (⌜φ⌝ ∗ P) ⊢ Q := by
  have he : A ∗ (⌜φ⌝ ∗ P) = ⌜φ⌝ ∗ (A ∗ P) := by ac_rfl
  rw [he]
  refine Entails.pure_left (fun hphi => ?_)
  have h2 := h hphi
  rw [he, pure_sepConj_of_true hphi] at h2
  exact h2

omit [XHost] in
/-- **The same one level deeper**: `AfterCellsF2` is a group in front of `AfterCellsJ`, whose second
group is `AfterCells`, whose FIRST factor is `⌜WalkCond z gw aw⌝`. -/
theorem pure_inner_left2 {φ : Prop} {A Y P Q : SepProp} (h : φ → (A ∗ (Y ∗ (⌜φ⌝ ∗ P)) ⊢ Q)) :
    A ∗ (Y ∗ (⌜φ⌝ ∗ P)) ⊢ Q := by
  have he : A ∗ (Y ∗ (⌜φ⌝ ∗ P)) = (A ∗ Y) ∗ (⌜φ⌝ ∗ P) := by ac_rfl
  rw [he]
  exact pure_inner_left (fun hphi => by rw [← he]; exact h hphi)

/-- **`AfterFacts`' first conjunct, proved**: `M3Pure`'s second conjunct makes `g'`
the promotion's `afterG w.g ..`, which keeps the whole cap ghost, and at the instance's view `W.scr` IS that
word (`hsb`). -/
theorem scr_after (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)
    (RVx : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W)
    (hsb : ∀ (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)),
      (W.scr S B s g).toNat = g.o.2.scrBase.toNat)
    (S B : BitVec 64) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L))
    (hp : M3Pure (theFlushCM M F11 Front Lw L DF) W RVx (dataCM M F11 Front Lw L scan) promote S B s' g' w) :
    W.scr S B w.s w.g = g'.o.2.scrBase := by
  have hg : g' = ConLecheX86.F2.Prove.Cap16.PartStep.afterG w.g
      (ConLecheX86.F2.Prove.Cap16.DataCM.wOfCM M F11 Front Lw S B w.s w.g w.img2 w.vi2 w.e2 w.st2)
      w.st2.top := congrArg Prod.snd hp.2.1
  rw [hg]
  exact BitVec.eq_of_toNat_eq (hsb S B w.s w.g)

omit [XHost] in
/-- **The same one level deeper again**: `AfterCellsE7` is a group (the level-parameter table and its count
word) in front of `AfterCellsF2`. -/
theorem pure_inner_left3 {φ : Prop} {E A Y P Q : SepProp} (h : φ → (E ∗ (A ∗ (Y ∗ (⌜φ⌝ ∗ P))) ⊢ Q)) :
    E ∗ (A ∗ (Y ∗ (⌜φ⌝ ∗ P))) ⊢ Q := by
  have he : E ∗ (A ∗ (Y ∗ (⌜φ⌝ ∗ P))) = (E ∗ A) ∗ (Y ∗ (⌜φ⌝ ∗ P)) := by ac_rfl
  rw [he]
  exact pure_inner_left2 (fun hphi => by rw [← he]; exact h hphi)

omit [XHost] in
/-- **The same one level deeper once more**: `AfterCellsLX` is a group (the level memo's base word and its area)
in front of `AfterCellsE7`. -/
theorem pure_inner_left4 {φ : Prop} {X E A Y P Q : SepProp}
    (h : φ → (X ∗ (E ∗ (A ∗ (Y ∗ (⌜φ⌝ ∗ P)))) ⊢ Q)) :
    X ∗ (E ∗ (A ∗ (Y ∗ (⌜φ⌝ ∗ P)))) ⊢ Q := by
  have he : X ∗ (E ∗ (A ∗ (Y ∗ (⌜φ⌝ ∗ P)))) = (X ∗ E) ∗ (A ∗ (Y ∗ (⌜φ⌝ ∗ P))) := by ac_rfl
  rw [he]
  exact pure_inner_left3 (fun hphi => by rw [← he]; exact h hphi)

omit [XHost] in
/-- **The same one level deeper once more**: `AfterCellsLX8` is a group (the two tables WSC and LLQ) in front of
`AfterCellsLX`. -/
theorem pure_inner_left5 {φ : Prop} {T X E A Y P Q : SepProp}
    (h : φ → (T ∗ (X ∗ (E ∗ (A ∗ (Y ∗ (⌜φ⌝ ∗ P))))) ⊢ Q)) :
    T ∗ (X ∗ (E ∗ (A ∗ (Y ∗ (⌜φ⌝ ∗ P))))) ⊢ Q := by
  have he : T ∗ (X ∗ (E ∗ (A ∗ (Y ∗ (⌜φ⌝ ∗ P))))) = (T ∗ X) ∗ (E ∗ (A ∗ (Y ∗ (⌜φ⌝ ∗ P)))) := by ac_rfl
  rw [he]
  exact pure_inner_left4 (fun hphi => by rw [← he]; exact h hphi)

omit [XHost] in
/-- **The same one level deeper once more**: `AfterCellsLX8`'s first group (the side table and the second count
word) in front of the two tables' group. -/
theorem pure_inner_left6 {φ : Prop} {U T X E A Y P Q : SepProp}
    (h : φ → (U ∗ (T ∗ (X ∗ (E ∗ (A ∗ (Y ∗ (⌜φ⌝ ∗ P)))))) ⊢ Q)) :
    U ∗ (T ∗ (X ∗ (E ∗ (A ∗ (Y ∗ (⌜φ⌝ ∗ P)))))) ⊢ Q := by
  have he : U ∗ (T ∗ (X ∗ (E ∗ (A ∗ (Y ∗ (⌜φ⌝ ∗ P)))))) = (U ∗ T) ∗ (X ∗ (E ∗ (A ∗ (Y ∗ (⌜φ⌝ ∗ P))))) := by
    ac_rfl
  rw [he]
  exact pure_inner_left5 (fun hphi => by rw [← he]; exact h hphi)

omit [XHost] in
/-- **The same one level deeper once more**: `AfterCellsPW`'s group (PWM's base word, its count word and its table, LONGV)
in front of `AfterCellsLX8`. -/
theorem pure_inner_left7 {φ : Prop} {V U T X E A Y P Q : SepProp}
    (h : φ → (V ∗ (U ∗ (T ∗ (X ∗ (E ∗ (A ∗ (Y ∗ (⌜φ⌝ ∗ P))))))) ⊢ Q)) :
    V ∗ (U ∗ (T ∗ (X ∗ (E ∗ (A ∗ (Y ∗ (⌜φ⌝ ∗ P))))))) ⊢ Q := by
  have he : V ∗ (U ∗ (T ∗ (X ∗ (E ∗ (A ∗ (Y ∗ (⌜φ⌝ ∗ P))))))) =
      (V ∗ U) ∗ (T ∗ (X ∗ (E ∗ (A ∗ (Y ∗ (⌜φ⌝ ∗ P)))))) := by
    ac_rfl
  rw [he]
  exact pure_inner_left6 (fun hphi => by rw [← he]; exact h hphi)

omit [XHost] in
theorem pure_inner_left8 {φ : Prop} {X A B C D E F G P Q : SepProp}
    (h : φ → (X ∗ (A ∗ (B ∗ (C ∗ (D ∗ (E ∗ (F ∗ (G ∗ (⌜φ⌝ ∗ P)))))))) ⊢ Q)) :
    X ∗ (A ∗ (B ∗ (C ∗ (D ∗ (E ∗ (F ∗ (G ∗ (⌜φ⌝ ∗ P)))))))) ⊢ Q := by
  have he : X ∗ (A ∗ (B ∗ (C ∗ (D ∗ (E ∗ (F ∗ (G ∗ (⌜φ⌝ ∗ P)))))))) = (X ∗ A) ∗ (B ∗ (C ∗ (D ∗ (E ∗ (F ∗ (G ∗ (⌜φ⌝ ∗ P))))))) := by ac_rfl
  rw [he]
  exact pure_inner_left7 (fun hphi => by rw [← he]; exact h hphi)

/-- **`AfterFacts` from the pieces**: the two cell frames for any pair of states,
the five state pieces at `AfterFacts`' own binders over `AfterPre`, the first conjunct by `scr_after`, and
conjunct 4's `InlineOK` before the step from `M3Pure`'s `TiledW.inl`. -/
theorem afterFacts_of (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)
    (RVx : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W)
    (hsb : ∀ (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)),
      (W.scr S B s g).toNat = g.o.2.scrBase.toNat)
    (hF : ∀ (S B : BitVec 64) (s s' : St L2) (o : F11.O), F11.cells S B s o ⊢ F11.cells S B s' o)
    (hFront : ∀ (S B : BitVec 64) (s s' : St L2) (o : Front.O),
      Front.cells S B s o ⊢ Front.cells S B s' o)
    (hInl : ∀ (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
      (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64)),
      AfterPre M F11 Front Lw L W DF (RV := RVx) (promote := promote) scan S B d s' g' w gw aw →
      ConLecheX86.Link.InlineOK w.s.core.store w.s.inl.1 w.s.inl.2 →
      ConLecheX86.Link.InlineOK (szOf M F11 Front Lw L S B d s' g' w).rs.store
        (szOf M F11 Front Lw L S B d s' g' w).inl.1 (szOf M F11 Front Lw L S B d s' g' w).inl.2)
    (hpst : ∀ (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
      (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64)),
      AfterPre M F11 Front Lw L W DF (RV := RVx) (promote := promote) scan S B d s' g' w gw aw →
      (szOf M F11 Front Lw L S B d s' g' w).pst = { w.s.pst with parsed := #[], next := 0 })
    (hpins : ∀ (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
      (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64)),
      AfterPre M F11 Front Lw L W DF (RV := RVx) (promote := promote) scan S B d s' g' w gw aw →
      (szOf M F11 Front Lw L S B d s' g' w).pins = w.s.pins)
    (hcapM : ∀ (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
      (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64)),
      AfterPre M F11 Front Lw L W DF (RV := RVx) (promote := promote) scan S B d s' g' w gw aw →
      ConLecheX86.F2.Compose.OuterCap.CapPureM M Lw (szOf M F11 Front Lw L S B d s' g' w)
        (gzOf M F11 Front Lw L S B d s' g' w gw aw).o.2)
    (hpureW : ∀ (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
      (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64)),
      AfterPre M F11 Front Lw L W DF (RV := RVx) (promote := promote) scan S B d s' g' w gw aw →
      (∀ n : Handle, n < w.g.o.2.promoTop.toNat → w.st2.declOf n = w.s.core.store.declOf n) →
      (w.g.w.kept.bt.toNat < w.g.o.2.promoTop.toNat ∧ w.g.w.kept.bf.toNat < w.g.o.2.promoTop.toNat ∧
        ∀ nil : Handle, w.s.core.store.node? nil = some (.ls []) → nil < w.g.o.2.promoTop.toNat) →
      ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front M Lw) M S B
        (szOf M F11 Front Lw L S B d s' g' w) (gzOf M F11 Front Lw L S B d s' g' w gw aw)) :
    AfterFacts M F11 Front Lw L W DF (RV := RVx) (promote := promote) scan := by
  intro S B d s' g' w gw aw hpre hdcl hlw
  exact ⟨scr_after M F11 Front Lw L W DF scan RVx hsb S B s' g' w hpre.2.2.1,
    hF S B w.s (szOf M F11 Front Lw L S B d s' g' w) w.g.o.1.2.1,
    hFront S B w.s (szOf M F11 Front Lw L S B d s' g' w) w.g.o.1.2.2,
    hInl S B d s' g' w gw aw hpre hpre.2.2.1.2.2.1.inl,
    hpst S B d s' g' w gw aw hpre,
    hpins S B d s' g' w gw aw hpre, hcapM S B d s' g' w gw aw hpre,
    hpureW S B d s' g' w gw aw hpre hdcl hlw⟩

theorem spareOf (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)
    (RVx : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W)
    (promote : St L2 → DG (theOuterCM F11 Front M Lw) → St L2 → DG (theOuterCM F11 Front M Lw) → Prop)
    (S B : BitVec 64) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
    (w : M3W (ICM M F11 Front Lw L))
    (hp : M3Pure (theFlushCM M F11 Front Lw L DF) W RVx (dataCM M F11 Front Lw L scan) promote S B s' g' w) :
    w.g.w.kept.rule.spare.length = ConLecheX86.F2.Prove.Kept.SecondX.spareLen :=
  (keptOKOf M F11 Front Lw L W DF scan RVx promote S B s' g' w hp).1.side.spare.1.trans ConLecheX86.F2.Prove.Kept.SecondX.spareLen_eq.symm

noncomputable def theZeroCMJ (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)
    (RVx : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W)
    (hM : M.OK Lw) (h3 : 3 ≤ M.arenaWords)
    (hRV : ∀ (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)),
      RVx.img S B s g = g.w.img)
    (hWst : ∀ s : St L2, W.store s = s.core.store)
    (hcapEnd : ∀ (S B : BitVec 64) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
      (w : M3W (ICM M F11 Front Lw L)),
      M3Pure (theFlushCM M F11 Front Lw L DF) W RVx (dataCM M F11 Front Lw L scan) promote S B s' g' w →
      w.s.core.store.cap = w.g.o.2.arenaEnd.toNat)
    (hStImg : ∀ (S B : BitVec 64) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
      (w : M3W (ICM M F11 Front Lw L)),
      M3Pure (theFlushCM M F11 Front Lw L DF) W RVx (dataCM M F11 Front Lw L scan) promote S B s' g' w →
      ConLecheX86.Prove.Store.StoreImgOK2 w.st2 w.img2)
    (hTRel : ∀ (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
      (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64)),
      M3Pure (theFlushCM M F11 Front Lw L DF) W RVx (dataCM M F11 Front Lw L scan) promote S B s' g' w →
      ConLecheX86.F2.Prove.Kept.T12Rel L2 (szOf M F11 Front Lw L S B d s' g' w).rs
          (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img.us
          (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.kept.t1m
          (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.kept.t2m ∧
        ConLecheX86.F2.Prove.View.T89Rel (szOf M F11 Front Lw L S B d s' g' w).rs
          (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img.us ∧
        ConLecheX86.F2.Prove.View.T11Rel (szOf M F11 Front Lw L S B d s' g' w).rs
          (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img.us)
    (hdecl : ∀ (S B : BitVec 64) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
      (w : M3W (ICM M F11 Front Lw L)),
      M3Pure (theFlushCM M F11 Front Lw L DF) W RVx (dataCM M F11 Front Lw L scan) promote S B s' g' w →
      ∀ n : Handle, n < w.g.o.2.promoTop.toNat → w.st2.declOf n = w.s.core.store.declOf n)
    (hlow : ∀ (S B : BitVec 64) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
      (w : M3W (ICM M F11 Front Lw L)),
      M3Pure (theFlushCM M F11 Front Lw L DF) W RVx (dataCM M F11 Front Lw L scan) promote S B s' g' w →
      w.g.w.kept.bt.toNat < w.g.o.2.promoTop.toNat ∧ w.g.w.kept.bf.toNat < w.g.o.2.promoTop.toNat ∧
        ∀ nil : Handle, w.s.core.store.node? nil = some (.ls []) → nil < w.g.o.2.promoTop.toNat)
    (hv : AfterFacts M F11 Front Lw L W DF (RV := RVx) (promote := promote) scan) :
    ZeroCMF2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W RVx
      (dataCM M F11 Front Lw L scan) promote ZeroStepCM where
  zs := zsOf M F11 Front Lw L W
  rest := fun S B d s' g' w => restOf M F11 Front Lw L
    (ConLecheX86.F2.Compose.PinSplitC16.rest F11 Front S B w.s w.g.o.1) S B d s' g' w
  v_vp := fun S B d s' g' w => vpOf_split M F11 Front Lw L W scan S B d s' g' w
  tie_top := fun S B d s' g' w => zsOf_arenaTop M F11 Front Lw L W S B d s' g' w
  tie_lim := fun S B d s' g' w => zsOf_arenaLimit M F11 Front Lw L W S B d s' g' w
  tie_scr := fun S B d s' g' w => zsOf_scrBase M F11 Front Lw L W S B d s' g' w
  tie_app := fun S B d s' g' w => rfl
  args_of := fun S B d s' g' w m Rf hp hs hacc => by
    have hk := keptOKOf M F11 Front Lw L W DF scan RVx promote S B s' g' w hp
    have hK := keptAccOf M F11 Front Lw L W DF scan RVx promote S B s' g' w hp hacc.1
    refine argsOfX2 M F11 Front Lw L W S B d s' g' w hM ?_ (spareOf M F11 Front Lw L W DF scan RVx promote S B s' g' w hp) (endAccOf M hK)
    exact argsOfPW M F11 Front Lw L W S B d s' g' w
      (argsOfLX8 M F11 Front Lw L W S B d s' g' w
        (argsOfLX M F11 Front Lw L W S B d s' g' w
          (argsOfE7 M F11 Front Lw L W S B d s' g' w
            (argsOf M F11 Front Lw L W S B d s' g' w hk.1.krel.x.ok hk.1.krel.pair.ok.pair
              hk.1.side.rshape hk.1.side.qshape hk.1.lrel.ok hk.1.walkLen hk.2.wfit hk.1.lbvLen hk.1.lbvFit
              (ConLecheX86.F2.Prove.Kept.MemoTable.TblOK.geom hk.2.mem.1.1) hk.1.geom
              hk.1.krel.t12.side1.ok hk.1.krel.t12.side2.ok)
            (lpuAccOf M hK) hk.2.mem.2.1)
          (lpuAccOf M hK) (lxAccOf M hK) hk.2.mem.2.2.1)
        (wscAccOf M hK) hk.2.mem.2.2.2.1 (llqAccOf M hK) hk.2.mem.2.2.2.2.1 (lpuAccOf M hK) hk.2.mem.2.1)
      (pwmAccOf M hK) hk.2.mem.2.2.2.2.2.1 (longAccOf M hK)
      (ConLecheX86.F2.Prove.Kept.MemoTable.LongOK.len
        (ConLecheX86.F2.Prove.Kept.MemoTable.TblOK.long hk.2.mem.1.1))
      hk.2.mem.2.2.2.2.2.2.2.1.2.2.2.len
      (lpuAccOf M hK) hk.2.mem.2.2.2.2.2.2.1.2.2.1 (askAccOf M hK) hk.2.mem.2.2.2.2.2.2.2.2.1.tabOK
      (rkHot_len hk.2.mem.2.2.2.2.2.2.2.2.1) (lxAccOf M hK)
  acc_of := fun S B d s' g' w t hp hacc hS =>
    accOfP M F11 Front Lw L W DF scan S B d s' g' w t hM hp hacc hS
  sz := szOf M F11 Front Lw L
  gz := gzOf M F11 Front Lw L
  step_of := fun S B d s' g' w gw aw hp => stepOf M F11 Front Lw L W DF scan S B d s' g' w gw aw hp
  lo_of := fun S B d s' g' w gw aw lo h => gzOf_lo M F11 Front Lw L S B d s' g' w gw aw lo h
  len_of := fun S B d s' g' w hp => lenOf M F11 Front Lw L W S B d s' g' w hp
  v_after := fun S B d s' g' w gw aw hp => by
    refine pure_inner_left8 (φ := ConLecheX86.F2.Prove.Cap16.StepZero.WalkCond
      (zsOf M F11 Front Lw L W S B d s' g' w).toZsArgsJ.toZsArgs gw aw) (fun hwc => ?_)
    obtain ⟨hscr, hF, hP, hI, hpst, hpins, hcapM, hpureW⟩ :=
      hv S B d s' g' w gw aw
        ⟨fun S B s g => by rw [hRV S B s g]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩,
          hWst, hp, hwc, hcapEnd S B s' g' w hp, hStImg S B s' g' w hp,
          hTRel S B d s' g' w gw aw hp⟩
        (hdecl S B s' g' w hp) (hlow S B s' g' w hp)
    exact vAfterOf M F11 Front Lw L W DF RVx scan S B d s' g' w gw aw
      (congrArg Prod.snd hp.2.1) hscr hF hP hI hpst hpins hcapM hpureW
      (tblGeomOf M F11 Front Lw L W DF scan RVx promote S B s' g' w hp) (spareOf M F11 Front Lw L W DF scan RVx promote S B s' g' w hp) h3 hM.words_le

noncomputable def theZeroLawsJ (scan : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → Nat)
    (RVx : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W)
    (hM : M.OK Lw) (h3 : 3 ≤ M.arenaWords)
    (hRV : ∀ (S B : BitVec 64) (s : St L2) (g : DG (theOuterCM F11 Front M Lw)),
      RVx.img S B s g = g.w.img)
    (hWst : ∀ s : St L2, W.store s = s.core.store)
    (hcapEnd : ∀ (S B : BitVec 64) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
      (w : M3W (ICM M F11 Front Lw L)),
      M3Pure (theFlushCM M F11 Front Lw L DF) W RVx (dataCM M F11 Front Lw L scan) promote S B s' g' w →
      w.s.core.store.cap = w.g.o.2.arenaEnd.toNat)
    (hStImg : ∀ (S B : BitVec 64) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
      (w : M3W (ICM M F11 Front Lw L)),
      M3Pure (theFlushCM M F11 Front Lw L DF) W RVx (dataCM M F11 Front Lw L scan) promote S B s' g' w →
      ConLecheX86.Prove.Store.StoreImgOK2 w.st2 w.img2)
    (hTRel : ∀ (S B : BitVec 64) (d : DeclImg) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
      (w : M3W (ICM M F11 Front Lw L)) (gw : BitVec 32) (aw : List (BitVec 64)),
      M3Pure (theFlushCM M F11 Front Lw L DF) W RVx (dataCM M F11 Front Lw L scan) promote S B s' g' w →
      ConLecheX86.F2.Prove.Kept.T12Rel L2 (szOf M F11 Front Lw L S B d s' g' w).rs
          (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img.us
          (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.kept.t1m
          (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.kept.t2m ∧
        ConLecheX86.F2.Prove.View.T89Rel (szOf M F11 Front Lw L S B d s' g' w).rs
          (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img.us ∧
        ConLecheX86.F2.Prove.View.T11Rel (szOf M F11 Front Lw L S B d s' g' w).rs
          (gzOf M F11 Front Lw L S B d s' g' w gw aw).w.img.us)
    (hdecl : ∀ (S B : BitVec 64) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
      (w : M3W (ICM M F11 Front Lw L)),
      M3Pure (theFlushCM M F11 Front Lw L DF) W RVx (dataCM M F11 Front Lw L scan) promote S B s' g' w →
      ∀ n : Handle, n < w.g.o.2.promoTop.toNat → w.st2.declOf n = w.s.core.store.declOf n)
    (hlow : ∀ (S B : BitVec 64) (s' : St L2) (g' : DG (theOuterCM F11 Front M Lw))
      (w : M3W (ICM M F11 Front Lw L)),
      M3Pure (theFlushCM M F11 Front Lw L DF) W RVx (dataCM M F11 Front Lw L scan) promote S B s' g' w →
      w.g.w.kept.bt.toNat < w.g.o.2.promoTop.toNat ∧ w.g.w.kept.bf.toNat < w.g.o.2.promoTop.toNat ∧
        ∀ nil : Handle, w.s.core.store.node? nil = some (.ls []) → nil < w.g.o.2.promoTop.toNat)
    (hv : AfterFacts M F11 Front Lw L W DF (RV := RVx) (promote := promote) scan) :
    ConLecheX86.F2.Prove.Cap16.PartZero.ZeroLaws (theFlushCM M F11 Front Lw L DF) W RVx
      (dataCM M F11 Front Lw L scan) promote ZeroStepCM :=
  zeroLawsF2 (theZeroCMJ M F11 Front Lw L W DF scan RVx hM h3 hRV hWst hcapEnd hStImg hTRel hdecl hlow hv)

end

/-- **A map the layout chose has an arena of at least three units**: the full map's `C_ARENA_WORDS`, or the
small map's at `W_SMALL_MIN ≤ L`. -/
theorem is_words_ge3 {M : LMap} {L : Nat} (h : M.Is L) : 3 ≤ M.arenaWords := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, hL, -⟩
  · exact (by decide : 3 ≤ ConLecheX86.F2.Model.Layout.C_ARENA_WORDS)
  · show 3 ≤ ConLecheX86.F2.Prove.F0.LayoutMap.smArenaWords L
    simp only [ConLecheX86.F2.Prove.F0.LayoutMap.smArenaWords, ConLecheX86.F2.Model.Layout.W_ARENA_SM,
      ConLecheX86.F2.Model.Layout.EL_UNIT_SHIFT, ConLecheX86.F2.Model.Layout.C_ARENA_WORDS,
      ConLecheX86.F2.Model.Layout.W_SMALL_MIN] at hL ⊢
    lia

end ConLecheX86.F2.Prove.Cap16.PartZeroCM
