import ConLecheX86.FlushCone.Cap16.PromoteMach
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Flush.RehashStmt
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Prove.Env.View

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc EnvGeom kindOf crecSize u32At CRecOK tableOfK tableWords c5Of
  mapAt ProbeEnd entSlot entName entPrev entOff SLOTS COVL RECW)
open ConLecheX86.Prove.F7 (LimitCell)
open ConLecheX86.Prove.F5c (StackCells StackFit)
open ConLecheX86.Prove.Cap16 (O_PROMO_LIMIT O_ENV_SCAN promoNeed ZoneCells ScanCell PromoTopCell FireAtW FireLive
  HalfCut HalfCutF CutAt)

namespace ConLecheX86.F2.Flush.Promote

/-! ## The other tables of the family, second form -/

variable [XHost]

/-! ## The ghost of a call -/

structure PromoArgs2 (V : Tables2) where
  /-- The store as the flush found it, scratch nodes included: what the promotion READS. -/
  st : Store
  /-- That store cut to the persistent tier (the rehash's `st'`). -/
  stc : Store
  /-- The store image at the flush's entry. -/
  img0 : StoreImg2
  /-- The store image after step 1: this part's entry image. -/
  img : StoreImg2
  /-- The T_GEN image at the flush's entry. -/
  g0 : GenImg
  /-- The T_GEN image after step 1. -/
  g : GenImg
  /-- `S_PROMO_TOP` at the entry (units). -/
  P : Nat
  /-- `S_PROMO_LIMIT` (units). -/
  pl : Nat
  /-- `S_SCR_BASE` (units). -/
  sb : Nat
  /-- The environment view at the boundary. -/
  fe : EnvV
  /-- The machine image of the environment. -/
  e : EnvImg
  /-- `S_ENV_SCAN` as a word offset in ENV. -/
  ss : Nat
  /-- `S_STACK_LIMIT` (`S + 56`). -/
  lim : BitVec 64
  /-- The lowest byte of the stack area. -/
  lo : BitVec 64
  /-- The image of the other tables at the entry. -/
  vi : V.Img
  /-- The word in `S_LIT_RES` (`S + 704`). -/
  lr : BitVec 64

/-- **What step 1 left**, over units. -/
structure AfterRehash2 {V : Tables2} (x : PromoArgs2 V) : Prop where
  tables : ConLecheX86.F2.Flush.Rehash.TablesCut2 x.stc x.img0 x.img x.g0 x.g
  arena : ConLecheX86.F2.Flush.Rehash.ArenaCut2 x.stc x.P x.sb x.img0.us x.img.us
  arena_ok : ArenaOK2 x.stc x.img.us
  payload : PayloadOK2 x.stc x.img.us
  top : x.img.top = x.img0.top
  limit : x.img.limit = x.img0.limit

/-! ## The cache words of the promoted nodes -/

def CacheZero2 (st : Store) (us : List (BitVec 32)) (P : Nat) : Prop :=
  ∀ h, P ≤ h → h < st.top →
    (((∃ e, st.node? h = some (.e e) ∧ (Node.e e).small = false) ∨ (∃ l, st.node? h = some (.l l)) ∨
          (∃ v, st.node? h = some (.n v))) →
        u64At us (h + 4) = 0#64) ∧
    ((∃ n us0, st.node? h = some (.e (.const n us0))) → u64At us (h + 6) = 0#64)

/-! ## The packing, at the view -/

def Packed2 (st : Store) (us : List (BitVec 32)) : Prop := TiledTo2 st us st.top

/-! ## What the flush held before step 1 -/

structure BeforeRehash2 {V : Tables2} (x : PromoArgs2 V) : Prop where
  imgs : GenImgsOK2 x.st x.img0 x.g0
  cut : CutAt x.st x.P x.stc
  tiled : TiledTo2 x.st x.img0.us x.P
  tier : x.P ≤ x.sb
  top : x.P ≤ x.img0.top
  sb_lt : x.sb ≤ 2 ^ 32
  sb_pos : 0 < x.sb

structure ZoneOK2 {V : Tables2} (x : PromoArgs2 V) : Prop where
  zone : x.P ≤ x.pl
  below_scratch : x.pl ≤ x.sb
  zone_cap : x.pl ≤ x.st.cap
  zone_empty : ∀ h : Handle, x.P ≤ h → h < x.sb → x.st.nodes[h]? = none
  wf : x.st.WF
  scan : x.ss ≤ x.e.et
  app : 3 ≤ x.pl

/-! ## The environment, second form -/

structure EnvAtBoundary2 {V : Tables2} (x : PromoArgs2 V) : Prop where
  rep : ConLecheX86.F2.Prove.Env.EnvRep x.st x.fe x.img x.e
  ovl_empty : x.e.n = 0
  live : ∀ (k : Nat) (c : CInfoH), x.fe.base.consts[k]? = some c → ∀ h ∈ CInfoH.hs c,
    x.sb ≤ h → h < x.st.top ∧ (x.st.node? h).isSome
  tables_live : ∀ (j : Nat) (tb : ProjTableH), x.fe.base.tables[j]? = some tb → ∀ h ∈ ProjTableH.hs tb,
    x.sb ≤ h → h < x.st.top ∧ (x.st.node? h).isSome
  low_split : ∀ (k : Nat) (c : CInfoH), x.fe.base.consts[k]? = some c → ∀ h ∈ CInfoH.hs c,
    h < x.sb → h < x.P
  low_split_tab : ∀ (j : Nat) (tb : ProjTableH), x.fe.base.tables[j]? = some tb → ∀ h ∈ ProjTableH.hs tb,
    h < x.sb → h < x.P
  thm_word : ∀ (k o : Nat), x.e.off[k]? = some o → kindOf x.e.ews o = 3 →
    u32At x.e.ews (o + 2) 1 < x.sb
  name_low : ∀ (k : Nat) (c : CInfoH), x.fe.base.consts[k]? = some c → c.cv.name < x.sb
  env_fits : x.e.eb.toNat + 8 * x.e.et < 2 ^ 64
  env_word0 : u32At x.e.ews 0 0 = 0
  scan_at : x.ss < x.e.et → ∃ k : Nat, x.e.off[k]? = some x.ss
  tails_in : ∀ (k : Nat) (c : CInfoH) (o : Nat), x.fe.base.consts[k]? = some c → x.e.off[k]? = some o →
    ConLecheX86.Prove.Cap16.EnvFrame.TailsIn x.e.ews o c
  fire_at : ∀ (k o : Nat), x.e.off[k]? = some o → FireAtW x.e.ews o
  fire : ∀ (k o : Nat), x.e.off[k]? = some o → x.ss ≤ o → FireLive x.e.ews x.sb x.st o
  below_scan : ∀ (k : Nat) (c : CInfoH) (o : Nat), x.fe.base.consts[k]? = some c →
    x.e.off[k]? = some o → o < x.ss → ∀ h ∈ CInfoH.hs c, h < x.sb
  below_scan_tab : ∀ (k : Nat) (c : CInfoH) (o : Nat) (tb : ProjTableH),
    x.fe.base.consts[k]? = some c → x.e.off[k]? = some o → o < x.ss →
      ConLecheX86.Prove.Env.tableOfK x.fe x.e.ews x.e.off k = some tb →
        ∀ h ∈ ProjTableH.hs tb, h < x.sb

/-! ## What step 1 left of the cut store -/

structure CutStoreOK2 {V : Tables2} (x : PromoArgs2 V) : Prop where
  imgok : StoreImgOK2 { x.stc with cap := x.pl }
    { x.img with us := x.img.us.take x.pl, top := x.P, limit := x.pl }
  lit : LitResOK x.stc x.lr
  packed : Packed2 x.stc x.img.us
  vok : V.ok { x.stc with cap := x.pl }
    { x.img with us := x.img.us.take x.pl, top := x.P, limit := x.pl } x.vi
  rep : ConLecheX86.F2.Prove.Env.EnvRep x.stc ⟨x.fe.base, [], x.fe.wk⟩
    { x.img with us := x.img.us.take x.pl, top := x.P, limit := x.pl } x.e

/-- **The scratch tier's units, a cell group of their own**: the units past the makers'
arena, from `B + 4 * lim` on. Written with the rule library's `X86WP.Heap.pointsToWords32`, the predicate
`StoreCells2` names for the arena (two notations `↦₃₂*` are in scope here), so `WordList.words32_append` splits the
entry image's `StoreCells2` into the zone's units and these. -/
def ScratchCells2 (B : BitVec 64) (lim : Nat) (sus : List (BitVec 32)) : SepProp :=
  X86WP.Heap.pointsToWords32 (B + BitVec.ofNat 64 (4 * lim)) sus

/-! ## The contract -/

def capPromoteC2 (V : Tables2) : Contract (PromoArgs2 V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
    V.cells t.regs.r14.toBitVec x.vi ∗ LitCell t.regs.r14.toBitVec x.lr ∗
    EnvCells t.regs.r14.toBitVec x.e ∗
    PromoTopCell t.regs.r14.toBitVec x.P ∗ ZoneCells t.regs.r14.toBitVec x.pl x.sb ∗
    ScanCell t.regs.r14.toBitVec x.e x.ss ∗ LimitCell t.regs.r14.toBitVec x.lim ∗
    StackCells x.lo t.regs.rsp.toBitVec
  args x t := AfterRehash2 x ∧ BeforeRehash2 x ∧ ZoneOK2 x ∧ EnvAtBoundary2 x ∧ CutStoreOK2 x ∧
    ArenaOK2 x.st x.img.us ∧ PayloadOK2 x.st x.img.us ∧ LitResOK x.st x.lr ∧
    StackFit x.lo x.lim t.regs.rsp.toBitVec promoNeed
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧
    V.acc t.regs.r14.toBitVec x.vi ∧ EnvAcc x.e ∧ StackArea x.lo t.regs.rsp.toBitVec
  post x t _s := ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ e' : EnvImg, ∃∗ st2 : Store,
      ∃∗ rho : Handle → Handle, ∃∗ sus : List (BitVec 32),
    ⌜
      sus.length = (x.img.us.drop x.pl).length ∧
      ConLecheX86.Cap16.capPromote_denote x.st st2 x.sb st2.top rho
        (ConLecheX86.Model.Cap16.promoteRoots x.fe.base.consts.toList x.fe.base.tables.toList) ∧
      ConLecheX86.Model.Cap16.Spec x.sb x.P x.pl x.st x.fe.base.consts.toList x.fe.base.tables.toList st2
        (x.fe.base.mapH rho).consts.toList (x.fe.base.mapH rho).tables.toList ∧
      ConLecheX86.F2.Prove.Env.EnvRep st2 ⟨x.fe.base.mapH rho, [], x.fe.wk⟩ img' e' ∧ EnvGeom x.e e' ∧ e'.et = x.e.et ∧
      V.ok st2 img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ LitResOK st2 x.lr ∧
      ArenaOK2 st2 img'.us ∧ PayloadOK2 st2 img'.us ∧
      img'.top = BitVec.ofNat 64 st2.top ∧ img'.limit = BitVec.ofNat 64 x.pl ∧
      img'.tapp.base = x.img.tapp.base ∧ img'.tlam.base = x.img.tlam.base ∧
      img'.tpi.base = x.img.tpi.base ∧
      img'.tapp.lg = x.img.tapp.lg ∧ img'.tlam.lg = x.img.tlam.lg ∧
      img'.tpi.lg = x.img.tpi.lg ∧ img'.fl = x.img.fl ∧ img'.old = x.img.old ∧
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
      ((st2.top < x.pl → img'.us.getD st2.top 0 = 0) ∧ (st2.top + 1 < x.pl → img'.us.getD (st2.top + 1) 0 = 0))⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗
      V.cells t.regs.r14.toBitVec vi' ∗ LitCell t.regs.r14.toBitVec x.lr ∗
      EnvCells t.regs.r14.toBitVec e' ∗
      PromoTopCell t.regs.r14.toBitVec st2.top ∗ ZoneCells t.regs.r14.toBitVec x.pl x.sb ∗
      ScanCell t.regs.r14.toBitVec e' e'.et ∗ LimitCell t.regs.r14.toBitVec x.lim ∗
      StackCells x.lo t.regs.rsp.toBitVec ∗
      ScratchCells2 t.regs.r15.toBitVec x.pl sus)
  ends _ t a s := ConLecheX86.Prove.F1.GiveUpAt t a s

abbrev CapPromoteMeets2 (V : Tables2) : Prop :=
  (capPromoteC2 V).Meets 0 (Kraken.Labels.label! "cap_promote")

end ConLecheX86.F2.Flush.Promote
