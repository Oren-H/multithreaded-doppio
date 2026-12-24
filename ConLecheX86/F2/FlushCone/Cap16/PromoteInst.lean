import ConLecheX86.F2.FlushCone.Cap16.PromoteBridgeW
import ConLecheX86.F2.Flush.RehashStmt
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Store.StoreTables2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.TiledS2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Prove.Env.View

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc EnvGeom)
open ConLecheX86.Prove.F7 (LimitCell)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells)
open ConLecheX86.Prove.F9.Decl (Iface Cells AccD)
open ConLecheX86.Prove.F9.Flush (FlushI LArgs Parts partC StageV)
open ConLecheX86.Cap16.BvarSweep (BvarView BvarOKBelow sweepScr)

namespace ConLecheX86.F2.Prove.Cap16.Part119
open ConLecheX86.F2.Flush.Promote ConLecheX86.F2.Flush.Rehash

open ConLecheX86.Prove.Cap16

abbrev PV [XHost] : Tables2 := ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.dlT storeT2)

theorem pv_cells [XHost] (S : BitVec 64) (i : StoreTImg) : PV.cells S i = (BvarCells S i.bv ∗ GenCells S i.gen) :=
  rfl

theorem pv_acc [XHost] (S : BitVec 64) (i : StoreTImg) : PV.acc S i = (BvarAcc i.bv ∧ GenAcc i.gen) := rfl

variable [XHost] {I : Iface} {F : FlushI I} {W : BvarView I} {RV : RehashView2 I F W}

/-- **The family's image at the call**: the bvar table after the sweep, and the rehashed T_GEN image. -/
def vimg (W : BvarView I) (S B : BitVec 64) (s : I.P.St) (g : I.G) (g' : GenImg) : StoreTImg :=
  ⟨sweepScr (W.bv S B s g) (W.scr S B s g).toNat, g'⟩

/-! ## `M2` at a witness -/

/-- The pure conjunct of `M2` at the rehashed images. -/
def M2Pure (W : BvarView I) (RV : RehashView2 I F W) (S B : BitVec 64) (s : I.P.St) (g : I.G)
    (img' : StoreImg2) (g' : GenImg) : Prop :=
  TablesCut2 (cutTo (W.store s) (RV.pt S B s g)) (RV.img S B s g) img' (RV.gen S B s g) g' ∧
    ArenaCut2 (cutTo (W.store s) (RV.pt S B s g)) (RV.pt S B s g) (W.scr S B s g).toNat
      (RV.img S B s g).us img'.us ∧
    ArenaOK2 (cutTo (W.store s) (RV.pt S B s g)) img'.us ∧
    PayloadOK2 (cutTo (W.store s) (RV.pt S B s g)) img'.us ∧
    img'.top = (RV.img S B s g).top ∧ img'.limit = (RV.img S B s g).limit

/-- The cells of `M2` at the rehashed images. -/
def M2Cells (W : BvarView I) (RV : RehashView2 I F W) (S B : BitVec 64) (d : DeclImg) (s : I.P.St) (g : I.G)
    (img' : StoreImg2) (g' : GenImg) : SepProp :=
  DeclCells S d ∗ ConLecheX86.Prove.Store.BvarCells S (sweepScr (W.bv S B s g) (W.scr S B s g).toNat) ∗
    ((S + 2048#64) ↦₆₄ W.scr S B s g) ∗ StoreCells2 B S img' ∗ GenCells S g' ∗
    PromoTopCell S (RV.pt S B s g) ∗ RV.VT S B s g

/-- `M2` at the witness `w = (img', g')`. -/
def P2 (F : FlushI I) (W : BvarView I) (RV : RehashView2 I F W) (S B : BitVec 64) (d : DeclImg)
    (s : I.P.St) (g : I.G) (w : StoreImg2 × GenImg) : SepProp :=
  ⌜F.Tiled s g⌝ ∗ ⌜I.Inv s g⌝ ∗
    ⌜BvarOKBelow (W.store s) (sweepScr (W.bv S B s g) (W.scr S B s g).toNat) (W.scr S B s g).toNat⌝ ∗
    (⌜M2Pure W RV S B s g w.1 w.2⌝ ∗ M2Cells W RV S B d s g w.1 w.2)

theorem m2_exists (S B : BitVec 64) (d : DeclImg) (s : I.P.St) (g : I.G) :
    M2_2 F W RV S B d s g ⊢ ∃∗ w, P2 F W RV S B d s g w := by
  simp only [M2_2, sepConj_sepExists]
  rintro h ⟨img', g', hh⟩
  exact ⟨(img', g'), hh⟩

/-- `M2Cells` with the rest `RV.VT` weakened. -/
theorem m2cells_vt {S B : BitVec 64} {d : DeclImg} {s : I.P.St} {g : I.G} {img' : StoreImg2} {g' : GenImg}
    {X : SepProp} (hv : RV.VT S B s g ⊢ X) :
    M2Cells W RV S B d s g img' g' ⊢
      DeclCells S d ∗ ConLecheX86.Prove.Store.BvarCells S (sweepScr (W.bv S B s g) (W.scr S B s g).toNat) ∗
        ((S + 2048#64) ↦₆₄ W.scr S B s g) ∗ StoreCells2 B S img' ∗ GenCells S g' ∗
        PromoTopCell S (RV.pt S B s g) ∗ X := by
  unfold M2Cells
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right hv)))))

/-- The pure facts of `P2`, off a memory that holds it. -/
theorem p2_pure {S B : BitVec 64} {d : DeclImg} {s : I.P.St} {g : I.G} {w : StoreImg2 × GenImg}
    {Y R : SepProp} {m : Mem 64} (h : m ⊨ (P2 F W RV S B d s g w ∗ Y) ∗ R) :
    F.Tiled s g ∧ I.Inv s g ∧
      BvarOKBelow (W.store s) (sweepScr (W.bv S B s g) (W.scr S B s g).toNat) (W.scr S B s g).toNat ∧
      M2Pure W RV S B s g w.1 w.2 := by
  unfold P2 at h
  rw [pure_sepConj_pure_assoc, pure_sepConj_pure_assoc, pure_sepConj_pure_assoc] at h
  have e : ((⌜((F.Tiled s g ∧ I.Inv s g) ∧
      BvarOKBelow (W.store s) (sweepScr (W.bv S B s g) (W.scr S B s g).toNat) (W.scr S B s g).toNat) ∧
      M2Pure W RV S B s g w.1 w.2⌝ ∗ M2Cells W RV S B d s g w.1 w.2) ∗ Y) ∗ R ⊢
      ⌜((F.Tiled s g ∧ I.Inv s g) ∧
        BvarOKBelow (W.store s) (sweepScr (W.bv S B s g) (W.scr S B s g).toNat) (W.scr S B s g).toNat) ∧
        M2Pure W RV S B s g w.1 w.2⌝ ∗ anyHeap := by
    rw [sepConj_assoc, sepConj_assoc]
    exact sepConj_mono_right (entails_anyHeap _)
  obtain ⟨_hh, hq, -⟩ := Satisfies.mono e h
  rw [pure_sepConj] at hq
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hq.1
  exact ⟨h1, h2, h3, h4⟩

/-! ## What the instantiation supplies -/

structure PromoData (I : Iface) where
  pl : BitVec 64 → BitVec 64 → I.P.St → I.G → Nat
  fe : BitVec 64 → BitVec 64 → I.P.St → I.G → ConLecheX86.Model.EnvV
  e : BitVec 64 → BitVec 64 → I.P.St → I.G → EnvImg
  ss : BitVec 64 → BitVec 64 → I.P.St → I.G → Nat
  lim : BitVec 64 → BitVec 64 → I.P.St → I.G → BitVec 64
  lr : BitVec 64 → BitVec 64 → I.P.St → I.G → BitVec 64
  VP : BitVec 64 → BitVec 64 → I.P.St → I.G → SepProp
  /-- **The state and layout after the promotion**, built from the entry and the post's witnesses (the images,
  the environment image, the promoted store and the renaming). `M3` names it, so the part after this one
  (`cap_zero_side`) reads its input as a view of that state, not of an arbitrary one. -/
  after : BitVec 64 → BitVec 64 → I.P.St → I.G → StoreImg2 → StoreTImg → EnvImg → Store → (Handle → Handle) →
    I.P.St × I.G
  /-- **The pure facts the rest `VP` holds**: the access facts of the part's cells
  come from the view's pure cell (at the whole view `PureW`'s `AccW → WholeAcc`, and `CapPureM`), which sits
  inside `VP`; `PromoLaws.vq` reads it off `VP` and `PromoLaws.acc` takes it. -/
  VQ : BitVec 64 → BitVec 64 → I.P.St → I.G → Prop

/-- **The ghost of `cap_promote`** at an entry state, the rehashed images and a stack floor. -/
def ghost (W : BvarView I) (RV : RehashView2 I F W) (D : PromoData I) (S B : BitVec 64) (s : I.P.St) (g : I.G)
    (img' : StoreImg2) (g' : GenImg) (lo : BitVec 64) : PromoArgs2 PV where
  st := W.store s
  stc := cutTo (W.store s) (RV.pt S B s g)
  img0 := RV.img S B s g
  img := img'
  g0 := RV.gen S B s g
  g := g'
  P := RV.pt S B s g
  pl := D.pl S B s g
  sb := (W.scr S B s g).toNat
  fe := D.fe S B s g
  e := D.e S B s g
  ss := D.ss S B s g
  lim := D.lim S B s g
  lo := lo
  vi := vimg W S B s g g'
  lr := D.lr S B s g

/-- The frame: what `M2` holds that `capPromoteC`'s cells do not name. -/
def frame (D : PromoData I) (S B : BitVec 64) (d : DeclImg) (s : I.P.St) (g : I.G) : SepProp :=
  DeclCells S d ∗ D.VP S B s g

/-- **The pure part of `capPromoteC`'s post**, at the state block `S` (the text's `r14`), word for word. -/
def PostPure (S : BitVec 64) (x : PromoArgs2 PV) (img' : StoreImg2) (vi' : StoreTImg) (e' : EnvImg) (st2 : Store)
    (rho : Handle → Handle) : Prop :=
  ConLecheX86.Cap16.capPromote_denote x.st st2 x.sb st2.top rho
      (ConLecheX86.Model.Cap16.promoteRoots x.fe.base.consts.toList x.fe.base.tables.toList) ∧
    ConLecheX86.Model.Cap16.Spec x.sb x.P x.pl x.st x.fe.base.consts.toList x.fe.base.tables.toList st2
      (x.fe.base.mapH rho).consts.toList (x.fe.base.mapH rho).tables.toList ∧
    ConLecheX86.F2.Prove.Env.EnvRep st2 ⟨x.fe.base.mapH rho, [], x.fe.wk⟩ img' e' ∧ EnvGeom x.e e' ∧ e'.et = x.e.et ∧
    PV.ok st2 img' vi' ∧ PV.acc S vi' ∧ LitResOK st2 x.lr ∧
    ArenaOK2 st2 img'.us ∧ PayloadOK2 st2 img'.us ∧
    img'.top = BitVec.ofNat 64 st2.top ∧ img'.limit = BitVec.ofNat 64 x.pl ∧
    img'.tapp.base = x.img.tapp.base ∧ img'.tlam.base = x.img.tlam.base ∧
    img'.tpi.base = x.img.tpi.base ∧
    img'.tapp.lg = x.img.tapp.lg ∧ img'.tlam.lg = x.img.tlam.lg ∧
    img'.tpi.lg = x.img.tpi.lg ∧
    x.P ≤ st2.top ∧ (∀ h, h < x.P → st2.node? h = x.st.node? h) ∧ st2.top ≤ x.pl ∧
    (∀ env : ConLeche.Env, ConLecheX86.Model.Store.ResOK env x.st →
      ConLecheX86.Model.EnvOK x.st x.fe.base env →
      ConLecheX86.Model.Store.ResOK env st2 ∧ ConLecheX86.Model.EnvOK st2 (x.fe.base.mapH rho) env) ∧
    Packed2 st2 img'.us ∧
    st2.cap = x.pl ∧
    StoreImgOK2 st2 img' ∧
    (∀ j, j < x.P → img'.us.getD j 0 = x.img.us.getD j 0) ∧
    (∀ n, n < x.P → st2.declOf n = x.st.declOf n) ∧
    CacheZero2 st2 img'.us x.P ∧
    ((st2.top < x.pl → img'.us.getD st2.top 0 = 0) ∧ (st2.top + 1 < x.pl → img'.us.getD (st2.top + 1) 0 = 0)) ∧
    img'.fl = x.img.fl ∧ img'.old = x.img.old

/-- **The cells of `capPromoteC`'s post** without the stack, at `S` and `B`; the last group is the entry image's
words past the zone, which the zero step owns next. -/
def PostCells (S B : BitVec 64) (x : PromoArgs2 PV) (img' : StoreImg2) (vi' : StoreTImg) (e' : EnvImg)
    (st2 : Store) : SepProp :=
  StoreCells2 B S img' ∗ PV.cells S vi' ∗ LitCell S x.lr ∗ EnvCells S e' ∗ PromoTopCell S st2.top ∗
    ZoneCells S x.pl x.sb ∗ ScanCell S e' e'.et ∗ LimitCell S x.lim ∗ ScratchCells2 B x.pl (x.img.us.drop x.pl)

/-- **The stage view after the promotion**: the post's cells and the frame, with the entry state, the rehashed
images, the stack floor and the post's witnesses under existentials, and in the pure part the step relation,
the entry's facts and the post's pure part. -/
def M3 (W : BvarView I) (RV : RehashView2 I F W) (D : PromoData I)
    (promote : I.P.St → I.G → I.P.St → I.G → Prop) : StageV I := fun S B d s' g' =>
  ∃∗ s : I.P.St, ∃∗ g : I.G, ∃∗ img' : StoreImg2, ∃∗ gg : GenImg, ∃∗ lo : BitVec 64,
    ∃∗ img2 : StoreImg2, ∃∗ vi2 : StoreTImg, ∃∗ e2 : EnvImg, ∃∗ st2 : Store, ∃∗ rho : Handle → Handle,
    ⌜promote s g s' g' ∧ (s', g') = D.after S B s g img2 vi2 e2 st2 rho ∧ F.Tiled s g ∧ I.Inv s g ∧
      M2Pure W RV S B s g img' gg ∧
      PostPure S (ghost W RV D S B s g img' gg lo) img2 vi2 e2 st2 rho ∧
      D.VQ S B s g⌝ ∗
    (PostCells S B (ghost W RV D S B s g img' gg lo) img2 vi2 e2 st2 ∗ frame D S B d s g)

/-- **The laws the instantiation proves**, for the step relation `promote`. -/
structure PromoLaws (F : FlushI I) (W : BvarView I) (RV : RehashView2 I F W) (D : PromoData I)
    (promote : I.P.St → I.G → I.P.St → I.G → Prop) : Prop where
  v_vt : ∀ S B s g, F.Tiled s g → I.Inv s g → RV.VT S B s g ⊢
    (LitCell S (D.lr S B s g) ∗ EnvCells S (D.e S B s g) ∗
      ((S + BitVec.ofNat 64 O_PROMO_LIMIT) ↦₆₄ BitVec.ofNat 64 (D.pl S B s g)) ∗
      ScanCell S (D.e S B s g) (D.ss S B s g) ∗ LimitCell S (D.lim S B s g) ∗ D.VP S B s g)
  /-- The rest holds its pure facts (read off the cells, as `Iface.inv_of` reads `Inv`). -/
  vq : ∀ S B s g, D.VP S B s g ⊢ ⌜D.VQ S B s g⌝ ∗ anyHeap
  /-- The argument groups `M2` does not give (the uncut store's arena words and payloads: the tenth head). -/
  args : ∀ S B s g img' g' lo, F.Tiled s g → I.Inv s g →
    BvarOKBelow (W.store s) (sweepScr (W.bv S B s g) (W.scr S B s g).toNat) (W.scr S B s g).toNat →
    M2Pure W RV S B s g img' g' →
    BeforeRehash2 (ghost W RV D S B s g img' g' lo) ∧ ZoneOK2 (ghost W RV D S B s g img' g' lo) ∧
      EnvAtBoundary2 (ghost W RV D S B s g img' g' lo) ∧ CutStoreOK2 (ghost W RV D S B s g img' g' lo) ∧
      ArenaOK2 (W.store s) img'.us ∧ PayloadOK2 (W.store s) img'.us ∧ LitResOK (W.store s) (D.lr S B s g)
  /-- The stack limit word is above the floor by the slack. -/
  lim_ok : ∀ S B s g lo, I.LoOK g lo → lo.toNat + ConLecheX86.Prove.F7.cStackSlack ≤ (D.lim S B s g).toNat
  /-- The access facts of the part's cells. -/
  acc : ∀ S B d s g img' g', M2Pure W RV S B s g img' g' → AccD I S B d → D.VQ S B s g →
    StoreAcc2 B S img' ∧ BvarAcc (sweepScr (W.bv S B s g) (W.scr S B s g).toNat) ∧ GenAcc g' ∧
      EnvAcc (D.e S B s g)
  /-- **THE PURE STEP**: from the entry's facts and the post's pure part, the state and layout `D.after` builds
  are in the step relation, with the stack floor kept. -/
  step : ∀ S B s g img' g' lo img2 vi2 e2 st2 rho, F.Tiled s g → I.Inv s g →
    BvarOKBelow (W.store s) (sweepScr (W.bv S B s g) (W.scr S B s g).toNat) (W.scr S B s g).toNat →
    M2Pure W RV S B s g img' g' → I.LoOK g lo → PostPure S (ghost W RV D S B s g img' g' lo) img2 vi2 e2 st2 rho →
    promote s g (D.after S B s g img2 vi2 e2 st2 rho).1 (D.after S B s g img2 vi2 e2 st2 rho).2 ∧
      I.LoOK (D.after S B s g img2 vi2 e2 st2 rho).2 lo

end ConLecheX86.F2.Prove.Cap16.Part119
