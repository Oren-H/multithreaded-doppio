import ConLecheX86.FlushCone.Cap16.PromoteMach
import ConLecheX86.Prove.Store.StoreTables
import ConLecheX86.FlushCone.Prove.Cap16.RehashStage
import ConLecheX86.Compose.Bridge.DeclLiveT

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc EnvGeom EnvRep)
open ConLecheX86.Prove.F7 (LimitCell)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells)
open ConLecheX86.Prove.F9.Decl (Iface Cells AccD)
open ConLecheX86.Prove.F9.Flush (FlushI LArgs Parts partC StageV)
open ConLecheX86.Cap16.BvarSweep (BvarView BvarOKBelow sweepScr)

namespace ConLecheX86.Prove.Cap16.Part119

open ConLecheX86.Prove.Cap16

abbrev PV [XHost] : Tables := ConLecheX86.Compose.Bridge.dwT (ConLecheX86.Compose.Bridge.dlT storeT)

variable [XHost] {I : Iface} {F : FlushI I} {W : BvarView I} {RV : RehashView I F W}

/-- **The family's image at the call**: the bvar table after the sweep, and the rehashed T_GEN image. -/
def vimg (W : BvarView I) (S B : BitVec 64) (s : I.P.St) (g : I.G) (g' : GenImg) : StoreTImg :=
  ⟨sweepScr (W.bv S B s g) (W.scr S B s g).toNat, g'⟩

/-! ## `M2` at a witness -/

/-- The pure conjunct of `M2` at the rehashed images. -/
def M2Pure (W : BvarView I) (RV : RehashView I F W) (S B : BitVec 64) (s : I.P.St) (g : I.G)
    (img' : StoreImg) (g' : GenImg) : Prop :=
  TablesCut (cutTo (W.store s) (RV.pt S B s g)) (RV.img S B s g) img' (RV.gen S B s g) g' ∧
    ArenaCut (cutTo (W.store s) (RV.pt S B s g)) (RV.pt S B s g) (W.scr S B s g).toNat
      (RV.img S B s g).ws img'.ws ∧
    ArenaOK (cutTo (W.store s) (RV.pt S B s g)) img'.ws ∧
    PayloadOK (cutTo (W.store s) (RV.pt S B s g)) img'.ws ∧
    img'.top = (RV.img S B s g).top ∧ img'.limit = (RV.img S B s g).limit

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
  after : BitVec 64 → BitVec 64 → I.P.St → I.G → StoreImg → StoreTImg → EnvImg → Store → (Handle → Handle) →
    I.P.St × I.G
  /-- **The pure facts the rest `VP` holds**: the access facts of the part's cells
  come from the view's pure cell (at the whole view `PureW`'s `AccW → WholeAcc`, and `CapPureM`), which sits
  inside `VP`; `PromoLaws.vq` reads it off `VP` and `PromoLaws.acc` takes it. -/
  VQ : BitVec 64 → BitVec 64 → I.P.St → I.G → Prop

/-- **The ghost of `cap_promote`** at an entry state, the rehashed images and a stack floor. -/
def ghost (W : BvarView I) (RV : RehashView I F W) (D : PromoData I) (S B : BitVec 64) (s : I.P.St) (g : I.G)
    (img' : StoreImg) (g' : GenImg) (lo : BitVec 64) : PromoArgs PV where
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
def PostPure (S : BitVec 64) (x : PromoArgs PV) (img' : StoreImg) (vi' : StoreTImg) (e' : EnvImg) (st2 : Store)
    (rho : Handle → Handle) : Prop :=
  ConLecheX86.Cap16.capPromote_denote x.st st2 x.sb st2.top rho
      (ConLecheX86.Model.Cap16.promoteRoots x.fe.base.consts.toList x.fe.base.tables.toList) ∧
    ConLecheX86.Model.Cap16.Spec x.sb x.P x.pl x.st x.fe.base.consts.toList x.fe.base.tables.toList st2
      (x.fe.base.mapH rho).consts.toList (x.fe.base.mapH rho).tables.toList ∧
    EnvRep st2 ⟨x.fe.base.mapH rho, [], x.fe.wk⟩ img' e' ∧ EnvGeom x.e e' ∧ e'.et = x.e.et ∧
    PV.ok st2 img' vi' ∧ PV.acc S vi' ∧ LitResOK st2 x.lr ∧
    ArenaOK st2 img'.ws ∧ PayloadOK st2 img'.ws ∧
    img'.top = BitVec.ofNat 64 st2.top ∧ img'.limit = BitVec.ofNat 64 x.pl ∧
    img'.tapp.base = x.img.tapp.base ∧ img'.tlam.base = x.img.tlam.base ∧
    img'.tpi.base = x.img.tpi.base ∧
    img'.tapp.lg = x.img.tapp.lg ∧ img'.tlam.lg = x.img.tlam.lg ∧
    img'.tpi.lg = x.img.tpi.lg ∧
    x.P ≤ st2.top ∧ (∀ h, h < x.P → st2.node? h = x.st.node? h) ∧ st2.top ≤ x.pl ∧
    (∀ env : ConLeche.Env, ConLecheX86.Model.Store.ResOK env x.st →
      ConLecheX86.Model.EnvOK x.st x.fe.base env →
      ConLecheX86.Model.Store.ResOK env st2 ∧ ConLecheX86.Model.EnvOK st2 (x.fe.base.mapH rho) env) ∧
    st2.Packed ∧
    st2.cap = x.pl ∧
    StoreImgOK st2 img' ∧
    (∀ j, j < x.P → img'.ws.getD j 0#64 = x.img.ws.getD j 0#64) ∧
    (∀ n, n < x.P → st2.declOf n = x.st.declOf n) ∧
    CacheZero st2 img'.ws x.P

/-- **The cells of `capPromoteC`'s post** without the stack, at `S` and `B`; the last group is the entry image's
words past the zone, which the zero step owns next. -/
def PostCells (S B : BitVec 64) (x : PromoArgs PV) (img' : StoreImg) (vi' : StoreTImg) (e' : EnvImg)
    (st2 : Store) : SepProp :=
  StoreCells B S img' ∗ PV.cells S vi' ∗ LitCell S x.lr ∗ EnvCells S e' ∗ PromoTopCell S st2.top ∗
    ZoneCells S x.pl x.sb ∗ ScanCell S e' e'.et ∗ LimitCell S x.lim ∗ ScratchCells B x.pl (x.img.ws.drop x.pl)

/-- **The laws the instantiation proves**, for the step relation `promote`. -/
structure PromoLaws (F : FlushI I) (W : BvarView I) (RV : RehashView I F W) (D : PromoData I)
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
    BeforeRehash (ghost W RV D S B s g img' g' lo) ∧ ZoneOK (ghost W RV D S B s g img' g' lo) ∧
      EnvAtBoundary (ghost W RV D S B s g img' g' lo) ∧ CutStoreOK (ghost W RV D S B s g img' g' lo) ∧
      ArenaOK (W.store s) img'.ws ∧ PayloadOK (W.store s) img'.ws ∧ LitResOK (W.store s) (D.lr S B s g)
  /-- The stack limit word is above the floor by the slack. -/
  lim_ok : ∀ S B s g lo, I.LoOK g lo → lo.toNat + ConLecheX86.Prove.F7.cStackSlack ≤ (D.lim S B s g).toNat
  /-- The access facts of the part's cells. -/
  acc : ∀ S B d s g img' g', M2Pure W RV S B s g img' g' → AccD I S B d → D.VQ S B s g →
    StoreAcc B S img' ∧ BvarAcc (sweepScr (W.bv S B s g) (W.scr S B s g).toNat) ∧ GenAcc g' ∧
      EnvAcc (D.e S B s g)
  /-- **THE PURE STEP**: from the entry's facts and the post's pure part, the state and layout `D.after` builds
  are in the step relation, with the stack floor kept. -/
  step : ∀ S B s g img' g' lo img2 vi2 e2 st2 rho, F.Tiled s g → I.Inv s g →
    BvarOKBelow (W.store s) (sweepScr (W.bv S B s g) (W.scr S B s g).toNat) (W.scr S B s g).toNat →
    M2Pure W RV S B s g img' g' → I.LoOK g lo → PostPure S (ghost W RV D S B s g img' g' lo) img2 vi2 e2 st2 rho →
    promote s g (D.after S B s g img2 vi2 e2 st2 rho).1 (D.after S B s g img2 vi2 e2 st2 rho).2 ∧
      I.LoOK (D.after S B s g img2 vi2 e2 st2 rho).2 lo

end ConLecheX86.Prove.Cap16.Part119
