import ConLecheX86.F2.Again.RetryBack
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.Store
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View (wT wTGeom)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St DG)
open ConLecheX86.F2.Prove.F9.IfaceWholeM (PureW VW)
open ConLecheX86.F2.Compose.FrPostM (OFM)
open ConLecheX86.F2.Compose.ValueM (mapAtOf)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.PinsM (ERec2)
open ConLecheX86.Compose.OuterCap (CapG)

namespace ConLecheX86.F2.Again

def wideHot (d : Nat) (t : HotImg) : HotImg := { t with limit := t.limit + d }

def wideGen (d : Nat) (t : GenImg) : GenImg := { t with limit := t.limit + d }

def wider (d : Nat) (img : StoreImg2) : StoreImg2 := { img with tlam := wideHot d img.tlam, tpi := wideHot d img.tpi }

structure WideOK (d : Nat) (img : StoreImg2) (g : GenImg) : Prop where
  lam : img.tlam.limit + d < img.tlam.n
  pi : img.tpi.limit + d < img.tpi.n
  gen : g.limit + d < g.n

theorem HotOKw.wide {keyOf : ConLecheX86.Model.Node → Option (BitVec 64)} {place : ConLecheX86.Model.Node → Nat} {st : ConLecheX86.Model.Store} {t : HotImg} {d : Nat}
    (h : ConLecheX86.Hand.Prove.Store.HotWay.HotOKw .bin keyOf (ConLecheX86.Hand.Prove.Store.HotNear.BehindEx place) st t) (hd : t.limit + d < t.n) :
    ConLecheX86.Hand.Prove.Store.HotWay.HotOKw .bin keyOf (ConLecheX86.Hand.Prove.Store.HotNear.BehindEx place) st (wideHot d t) where
  lg_pos := h.lg_pos
  lg_le31 := h.lg_le31
  len := h.len
  occ := h.occ
  limit := Nat.le_trans h.limit (Nat.le_add_right _ _)
  limit_lt := hd
  sound := h.sound
  complete := h.complete
  near_le := h.near_le

theorem GenOKx.wide {st : ConLecheX86.Model.Store} {t : GenImg} {d : Nat} (h : GenOKx st t) (hd : t.limit + d < t.n) : GenOKx st (wideGen d t) where
  lg_pos := h.lg_pos
  lg_le31 := h.lg_le31
  len := h.len
  count := h.count
  limit := Nat.le_trans h.limit (Nat.le_add_right _ _)
  limit_lt := hd
  sound := h.sound
  complete := h.complete
  lg_ge3 := h.lg_ge3
  al8 := h.al8
  nowrap := h.nowrap
  flg_ge3 := h.flg_ge3
  flg_le := h.flg_le

theorem StoreImgOK2.wide {st : ConLecheX86.Model.Store} {img : StoreImg2} {d : Nat} (h : StoreImgOK2 st img) (hl : img.tlam.limit + d < img.tlam.n) (hp : img.tpi.limit + d < img.tpi.n) :
    StoreImgOK2 st (wider d img) where
  wf2 := h.wf2
  arena := h.arena
  top := h.top
  limit := h.limit
  tapp := h.tapp
  tlam := HotOKw.wide h.tlam hl
  tpi := HotOKw.wide h.tpi hp
  behind := h.behind
  floor := h.floor
  tie := h.tie

theorem grow_wider (d : Nat) (img : StoreImg2) : Grow2 img (wider d img) :=
  ⟨rfl, fun _ _ => rfl, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

def wideCap (d : Nat) (cg : CapG) : CapG := { cg with tlamMark := cg.tlamMark + BitVec.ofNat 64 d, tpiMark := cg.tpiMark + BitVec.ofNat 64 d }

def Seven (S r1 l1 r2 l2 lg m1 m2 : BitVec 64) : SepProp :=
  ((S + 216#64) ↦₆₄ r1) ∗ ((S + 224#64) ↦₆₄ l1) ∗ ((S + 280#64) ↦₆₄ r2) ∗ ((S + 288#64) ↦₆₄ l2) ∗ ((S + 352#64) ↦₆₄ lg) ∗ ((S + 2072#64) ↦₆₄ m1) ∗ ((S + 2080#64) ↦₆₄ m2)

def sevenOf (S : BitVec 64) (img : StoreImg2) (g : GenImg) (cg : CapG) : SepProp :=
  Seven S (BitVec.ofNat 64 (img.tlam.limit - img.tlam.count)) (BitVec.ofNat 64 img.tlam.limit) (BitVec.ofNat 64 (img.tpi.limit - img.tpi.count)) (BitVec.ofNat 64 img.tpi.limit)
    (BitVec.ofNat 64 g.limit) cg.tlamMark cg.tpiMark

def WideLess (S B : BitVec 64) (img : StoreImg2) (g : GenImg) (cg : CapG) : SepProp :=
  ((X86WP.Heap.pointsToWords32 B img.us) ∗ ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    HotCellsApp2 S img.tapp ∗
    (((S + 192#64) ↦₆₄ img.tlam.base) ∗ ((S + 200#64) ↦₆₄ BitVec.ofNat 64 ((img.tlam.n - 1) * 4)) ∗ ((S + 208#64) ↦₆₄ BitVec.ofNat 64 img.tlam.near) ∗
      (ConLecheX86.Prove.Store.pointsToWords32 img.tlam.base img.tlam.slots) ∗ ((S + 2328#64) ↦₆₄ BitVec.ofNat 64 (img.tlam.n - 1)) ∗ ((S + 2336#64) ↦₆₄ BitVec.ofNat 64 img.tlam.n)) ∗
    (((S + 256#64) ↦₆₄ img.tpi.base) ∗ ((S + 264#64) ↦₆₄ BitVec.ofNat 64 ((img.tpi.n - 1) * 4)) ∗ ((S + 272#64) ↦₆₄ BitVec.ofNat 64 img.tpi.near) ∗
      (ConLecheX86.Prove.Store.pointsToWords32 img.tpi.base img.tpi.slots) ∗ ((S + 2344#64) ↦₆₄ BitVec.ofNat 64 (img.tpi.n - 1)) ∗ ((S + 2352#64) ↦₆₄ BitVec.ofNat 64 img.tpi.n))) ∗
  (((S + 320#64) ↦₆₄ g.base) ∗ ((S + 328#64) ↦₆₄ BitVec.ofNat 64 ((g.n - 1) * 8)) ∗ ((S + 336#64) ↦₆₄ BitVec.ofNat 64 (61 - g.lg)) ∗ ((S + 344#64) ↦₆₄ BitVec.ofNat 64 g.count) ∗
    ((S + 3704#64) ↦₆₄ BitVec.ofNat 64 (61 - g.flg)) ∗ (g.base ↦₆₄* g.slots)) ∗
  (((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_SCR_BASE) ↦₆₄ cg.scrBase) ∗ ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_SCR_MARK) ↦₆₄ cg.scrMark) ∗
    ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_TAPP_MARK) ↦₆₄ cg.tappMark) ∗ ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_TGEN_MARK) ↦₆₄ cg.tgenMark) ∗
    ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_FLUSH_N) ↦₆₄ cg.flushN) ∗ ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_PROMO_TOP) ↦₆₄ cg.promoTop) ∗
    ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_PROMO_LIMIT) ↦₆₄ cg.promoLimit) ∗ ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_SMALL) ↦₆₄ cg.small) ∗
    ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_ARENA_END) ↦₆₄ cg.arenaEnd) ∗ ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_ENV_SCAN) ↦₆₄ cg.envScan))

theorem seven_out (S B : BitVec 64) (img : StoreImg2) (g : GenImg) (cg : CapG) :
    StoreCells2 B S img ∗ GenCells S g ∗ ConLecheX86.F2.Compose.OuterCap.capWords S cg = sevenOf S img g cg ∗ WideLess S B img g cg := by
  unfold StoreCells2 HotCellsLam2 HotCellsPi2 GenCells ConLecheX86.F2.Compose.OuterCap.capWords sevenOf Seven WideLess
  rw [show S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_TLAM_MARK = S + 2072#64 from rfl, show S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_TPI_MARK = S + 2080#64 from rfl]
  generalize HotCellsApp2 S img.tapp = A
  ac_rfl

/-! ## The view -/

section View

variable [XHost] {L2 : ConLecheX86.Model.Lim2} {M : LMap} {Lw : Nat}

def wideG (d : Nat) (g : DG (OFM (L2 := L2) M Lw)) : DG (OFM (L2 := L2) M Lw) :=
  { ConLecheX86.F2.Compose.FrPost.SecondStart.regrow g (wider d g.w.img) { g.w.tv with gen := wideGen d g.w.tv.gen } g.w.kept.lsp with o := (g.o.1, wideCap d g.o.2) }

def OuterLess (S B : BitVec 64) (σ : St L2) (o : (OFM (L2 := L2) M Lw).O) : SepProp :=
  ConLecheX86.F2.Compose.OuterPins.C16.cells S B σ o.1.1 ∗ (ConLecheX86.F2.Compose.OuterF11M.cells (L2 := L2) M S B σ o.1.2.1 ∗ o.1.2.2)

theorem outer_out (S B : BitVec 64) (σ : St L2) (o : (OFM (L2 := L2) M Lw).O) : (OFM (L2 := L2) M Lw).cells S B σ o =
    OuterLess S B σ o ∗ (⌜ConLecheX86.F2.Compose.OuterCap.CapPureM M Lw σ o.2⌝ ∗ ConLecheX86.F2.Compose.OuterCap.capWords S o.2) := rfl

def ViewLess (S B : BitVec 64) (σ : St L2) (g : DG (OFM (L2 := L2) M Lw)) : SepProp :=
  ((S + 1256#64) ↦₆₄ (g.w.env.eb + BitVec.ofNat 64 (8 * g.w.env.et))) ∗ BvarCells S g.w.tv.bv ∗ ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR S g.w.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗ ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B g.w.kept ∗ ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗
    OuterLess S B σ g.o ∗ ⌜ConLecheX86.F2.Compose.OuterCap.CapPureM M Lw σ g.o.2⌝

theorem view_out (S B : BitVec 64) (σ : St L2) (g : DG (OFM (L2 := L2) M Lw)) : VW (OFM (L2 := L2) M Lw) M S B σ g =
    ⌜PureW (OFM (L2 := L2) M Lw) M S B σ g⌝ ∗ (sevenOf S g.w.img g.w.tv.gen g.o.2 ∗ (WideLess S B g.w.img g.w.tv.gen g.o.2 ∗ ViewLess S B σ g)) := by
  have e : (sevenOf S g.w.img g.w.tv.gen g.o.2 ∗ (WideLess S B g.w.img g.w.tv.gen g.o.2 ∗ ViewLess S B σ g)) =
      (StoreCells2 B S g.w.img ∗ GenCells S g.w.tv.gen ∗ ConLecheX86.F2.Compose.OuterCap.capWords S g.o.2) ∗ ViewLess S B σ g :=
    ((congrArg (fun A => A ∗ ViewLess S B σ g) (seven_out S B g.w.img g.w.tv.gen g.o.2)).trans (sepConj_assoc _ _ _)).symm
  refine Eq.trans ?_ (congrArg (fun A => (⌜PureW (OFM (L2 := L2) M Lw) M S B σ g⌝ : SepProp) ∗ A) e.symm)
  rw [vw_eq, outer_out]
  unfold ViewLess
  rw [show wT.cells S g.w.tv = BvarCells S g.w.tv.bv ∗ GenCells S g.w.tv.gen from rfl]
  generalize StoreCells2 B S g.w.img = A1
  generalize GenCells S g.w.tv.gen = A2
  generalize ConLecheX86.F2.Compose.OuterCap.capWords S g.o.2 = A3
  generalize OuterLess S B σ g.o = A4
  generalize ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B g.w.kept = A5
  generalize (⌜PureW (OFM (L2 := L2) M Lw) M S B σ g⌝ : SepProp) = A6
  generalize (⌜ConLecheX86.F2.Compose.OuterCap.CapPureM M Lw σ g.o.2⌝ : SepProp) = A7
  ac_rfl

theorem pureW_wide {S B : BitVec 64} {σ : St L2} {g : DG (OFM (L2 := L2) M Lw)} {d : Nat} (h : PureW (OFM (L2 := L2) M Lw) M S B σ g) (hd : WideOK d g.w.img g.w.tv.gen) :
    PureW (OFM (L2 := L2) M Lw) M S B σ (wideG d g) := by
  have hi : StoreImgOK2 σ.rs.store g.w.img := h.1.1
  have ht : wT.ok σ.rs.store g.w.img g.w.tv := h.1.2.1
  exact pureW_congr rfl rfl (ConLecheX86.F2.Compose.FrPost.SecondStart.pureW_again (ConLecheX86.F2.Prove.View.wholeLaws L2) h (img := wider d g.w.img)
    (tv := { g.w.tv with gen := wideGen d g.w.tv.gen }) (lsp := g.w.kept.lsp) (StoreImgOK2.wide hi hd.lam hd.pi) ⟨ht.1, GenOKx.wide ht.2.1 hd.gen, ht.2.2⟩ (grow_wider d _) ⟨rfl, rfl, rfl⟩ rfl)

end View

section Start

variable [XHost]

noncomputable def sevenAt (x : CallArgs) (q : FrontGhost (MMi x).I) (d : Nat) : SepProp :=
  sevenOf (Wof x) (wider d (gOf q).w.img) (wideGen d (gOf q).w.tv.gen) (wideCap d (gOf q).o.2)

noncomputable def BodyLess (x : CallArgs) (q : FrontGhost (MMi x).I) : SepProp :=
  (WideLess (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (gOf q).w.img (gOf q).w.tv.gen (gOf q).o.2 ∗ ViewLess (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (sOf q) (gOf q)) ∗
    (ConLecheX86.Prove.F1.Decl.DeclCells (Wof x) q.d ∗ ConLecheX86.Prove.F9.Decl.OrderCells (Wof x) q.ob q.os ∗
      memRegion (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x) ((ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64).toNat - (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x).toNat) ∗
      ConLecheX86.F2.Prove.F9.ClCheckCap.topRoom (mapAtOf x).M (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x))

theorem body_out (x : CallArgs) (q : FrontGhost (MMi x).I) : frontBody x q (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64) =
    ⌜PureW (OFM (L2 := (mapAtOf x).M.lim2 x.b.size) (mapAtOf x).M (mapAtOf x).Lw) (mapAtOf x).M (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (sOf q) (gOf q)⌝ ∗
      (sevenOf (Wof x) (gOf q).w.img (gOf q).w.tv.gen (gOf q).o.2 ∗ BodyLess x q) := by
  rw [frontBody_eq, view_out]
  unfold BodyLess
  generalize sevenOf (Wof x) (gOf q).w.img (gOf q).w.tv.gen (gOf q).o.2 = A1
  generalize WideLess (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (gOf q).w.img (gOf q).w.tv.gen (gOf q).o.2 = A2
  generalize ViewLess (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (sOf q) (gOf q) = A3
  generalize (⌜PureW (OFM (L2 := (mapAtOf x).M.lim2 x.b.size) (mapAtOf x).M (mapAtOf x).Lw) (mapAtOf x).M (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (sOf q) (gOf q)⌝ : SepProp) = A4
  generalize ConLecheX86.F2.Prove.F9.ClCheckCap.topRoom (mapAtOf x).M (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) = A5
  ac_rfl

theorem start_wide {x : CallArgs} {q : FrontGhost (MMi x).I} {d : Nat}
    (hq : ConLecheX86.Prove.F9.ClCheckCap.frontPure (MMi x).I x.b x.pb (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x) q) (hE : ERec2 x q.g0)
    (hw : PureW (OFM (L2 := (mapAtOf x).M.lim2 x.b.size) (mapAtOf x).M (mapAtOf x).Lw) (mapAtOf x).M (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (sOf q) (gOf q))
    (hd : WideOK d (gOf q).w.img (gOf q).w.tv.gen) : sevenAt x q d ∗ BodyLess x q ⊢ StartAt x := by
  have h1 := start_of (x := x) (q := withG q (wideG d (gOf q))) (frontPure_again hq (fun _ _ => rfl) rfl) (by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hE
    exact ⟨⟨fun hL => ⟨(h1 hL).1, (h1 hL).2⟩, h2⟩, h3⟩)
  refine entails_trans ?_ h1
  rw [body_out]
  exact pure_intro (pureW_wide hw hd)

theorem start_open {x : CallArgs} {F : SepProp} {m : DataMem} (h : m ⊨ StartAt x ∗ F) : ∃ q : FrontGhost (MMi x).I,
    (ConLecheX86.Prove.F9.ClCheckCap.frontPure (MMi x).I x.b x.pb (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x) q ∧ ERec2 x q.g0) ∧
      m ⊨ frontBody x q (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64) ∗ F := by
  unfold StartAt ConLecheX86.Prove.F9.ClCheckCap.FrontOutRE at h
  rw [sepExists_sepConj, sepExists_sepConj] at h
  obtain ⟨g, ⟨q, h1⟩, h2⟩ := h
  dsimp only at h1
  rw [sepConj_assoc, sepConj_assoc, pure_sepConj] at h1
  refine ⟨q, h1.1, g, ?_, h2⟩
  unfold frontBody
  rw [sepConj_assoc]
  exact h1.2

/-- The one cut: the entry. -/
def wcuts (S r1 l1 r2 l2 lg m1 m2 : BitVec 64) (F : SepProp) (t : MachineData) : Cuts Unit where
  lab _ := "cl_again_more__wide"
  pre _ := fun s => s.regs = t.regs ∧ s.df = t.df ∧ s.regs.r14.toBitVec = S ∧ WrOK S 4096
  mem _ := fun _ => Satisfies (Seven S r1 l1 r2 l2 lg m1 m2 ∗ F)
  meas _ := fun _ => 0

set_option maxHeartbeats 1000000 in
theorem wide_words {k : Nat} (hk : XInfixAt moreWide k) {S r1 l1 r2 l2 lg m1 m2 : BitVec 64} {F : SepProp} {t : MachineData} (h14 : t.regs.r14.toBitVec = S) (hw : WrOK S 4096)
    (hm : t.dmem ⊨ Seven S r1 l1 r2 l2 lg m1 m2 ∗ F) {T : MachineState → Prop}
    (h0 : ∀ s : MachineData, s.regs = t.regs → s.df = t.df → s.dmem ⊨ Seven S r1 l1 r2 l2 lg m1 m2 ∗ F → Runs (Kraken.Labels.label! "cl_again__go") s T)
    (h1 : l1 = 50331648#64 → l2 = 50331648#64 → lg = 50331648#64 → ∀ s : MachineData, s.regs = t.regs → s.df = t.df →
      s.dmem ⊨ Seven S (r1 + 14680064#64) (l1 + 14680064#64) (r2 + 14680064#64) (l2 + 14680064#64) (lg + 14680064#64) (m1 + 14680064#64) (m2 + 14680064#64) ∗ F →
      Runs (Kraken.Labels.label! "cl_again__go") s T) :
    Runs (Kraken.Labels.label! "cl_again_more__wide") t T := by
  refine (wcuts S r1 l1 r2 l2 lg m1 m2 F t).runs_label (fun _ => ?_) () rfl ⟨rfl, rfl, h14, hw⟩ hm
  xenter hk
  obtain ⟨hr, hdf, hS, hWr⟩ := hpre
  subst hS
  have hRd := RdOK.of_wr hWr
  unfold Seven
  xrun hk
  · exact exit_runs fun m' hm => Runs.mono (h0 _ hr hdf (by unfold Seven; xsep hm)) fun _ h => Or.inl h
  · exact exit_runs fun m' hm => Runs.mono (h0 _ hr hdf (by unfold Seven; xsep hm)) fun _ h => Or.inl h
  · exact exit_runs fun m' hm => Runs.mono (h0 _ hr hdf (by unfold Seven; xsep hm)) fun _ h => Or.inl h
  · exact exit_runs fun m' hm => Runs.mono (h1 (by assumption) (by assumption) (by assumption) _ hr hdf (by unfold Seven; xsep hm)) fun _ h => Or.inl h

theorem limit_room {l lg : Nat} (h : BitVec.ofNat 64 l = 50331648#64) (hl : l < 2 ^ lg) (hg : lg ≤ 31) : l + 14680064 < 2 ^ lg := by
  have h64 : 2 ^ lg ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hg
  have e : l = 50331648 := by
    have h1 := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at h1
    lia
  subst e
  have h26 : 26 ≤ lg := by
    rcases Nat.lt_or_ge lg 26 with h2 | h2
    · have h3 : 2 ^ lg ≤ 2 ^ 25 := Nat.pow_le_pow_right (by decide) (by lia)
      lia
    · exact h2
  have h4 : 2 ^ 26 ≤ 2 ^ lg := Nat.pow_le_pow_right (by decide) h26
  lia

theorem room_add {l c d : Nat} (h : c ≤ l) : BitVec.ofNat 64 (l - c) + BitVec.ofNat 64 d = BitVec.ofNat 64 (l + d - c) := by
  rw [← BitVec.ofNat_add]; congr 1; lia

theorem wide_runs {k : Nat} (hk : XInfixAt moreWide k) {x : CallArgs} {F : SepProp} {t : MachineData} (h14 : t.regs.r14.toBitVec = Wof x) (hw : WrOK (Wof x) 4096) (hm : t.dmem ⊨ StartAt x ∗ F)
    {T : MachineState → Prop}
    (hT : ∀ s : MachineData, s.regs = t.regs → s.df = t.df → s.dmem ⊨ StartAt x ∗ F → Runs (Kraken.Labels.label! "cl_again__go") s T) :
    Runs (Kraken.Labels.label! "cl_again_more__wide") t T := by
  obtain ⟨q, ⟨hq, hE⟩, hm1⟩ := start_open hm
  rw [body_out, sepConj_assoc] at hm1
  obtain ⟨hP, hm2⟩ := sat_pure_front hm1
  rw [sepConj_assoc] at hm2
  have hi : StoreImgOK2 (sOf q).rs.store (gOf q).w.img := hP.1.1
  have ht : wT.ok (sOf q).rs.store (gOf q).w.img (gOf q).w.tv := hP.1.2.1
  have hl := hi.tlam
  have hp := hi.tpi
  have hg : GenOKx (sOf q).rs.store (gOf q).w.tv.gen := ht.2.1
  refine wide_words hk h14 hw hm2 (fun s hr hd h => hT s hr hd ?_) (fun e1 e2 e3 s hr hd h => hT s hr hd ?_)
  · refine Satisfies.mono ?_ h
    rw [← sepConj_assoc]
    refine sepConj_mono_left (entails_trans ?_ (start_of hq hE))
    rw [body_out]
    exact pure_intro hP
  · refine Satisfies.mono ?_ h
    rw [← sepConj_assoc]
    refine sepConj_mono_left (entails_trans (Entails.of_eq ?_) (start_wide (d := 14680064) hq hE hP ⟨limit_room e1 hl.limit_lt hl.lg_le31, limit_room e2 hp.limit_lt hp.lg_le31, limit_room e3 hg.limit_lt hg.lg_le31⟩))
    refine congrArg (fun A => A ∗ BodyLess x q) ?_
    show _ = Seven (Wof x) (BitVec.ofNat 64 ((gOf q).w.img.tlam.limit + 14680064 - (gOf q).w.img.tlam.count)) (BitVec.ofNat 64 ((gOf q).w.img.tlam.limit + 14680064))
      (BitVec.ofNat 64 ((gOf q).w.img.tpi.limit + 14680064 - (gOf q).w.img.tpi.count)) (BitVec.ofNat 64 ((gOf q).w.img.tpi.limit + 14680064)) (BitVec.ofNat 64 ((gOf q).w.tv.gen.limit + 14680064))
      ((gOf q).o.2.tlamMark + BitVec.ofNat 64 14680064) ((gOf q).o.2.tpiMark + BitVec.ofNat 64 14680064)
    rw [← room_add hl.limit, ← room_add hp.limit, BitVec.ofNat_add (gOf q).w.img.tlam.limit, BitVec.ofNat_add (gOf q).w.img.tpi.limit, BitVec.ofNat_add (gOf q).w.tv.gen.limit]

theorem wide_go [ConLecheX86.F2.Flush.Tiers.SecondRun] {code ro : Program} {k0 k1 : Nat} {k : Nat} (hk : XInfixAt moreWide k) (P : ConLecheX86.F2.Compose.C.PartsF2 code ro k0 k1) {x : CallArgs}
    (hst : FoldView P x = StartAt x) (hw : WrOK (Wof x) 4096) {t : MachineData} {Fr : SepProp} (hs : GoRegs P x t) (hm : t.dmem ⊨ GoMem P x ∗ Fr) {T : MachineState → Prop}
    (hT : ∀ s : MachineData, GoRegs P x s → s.dmem ⊨ GoMem P x ∗ Fr → Runs (Kraken.Labels.label! "cl_again__go") s T) : Runs (Kraken.Labels.label! "cl_again_more__wide") t T := by
  have e : GoMem P x ∗ Fr = StartAt x ∗ ((memRegion (P.top x - 8#64) 8 ∗ ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ anyHeap) ∗ Fr) := by
    rw [← hst]
    unfold GoMem FoldView
    generalize ConLecheX86.Prove.F9.ClCheckCap.FrontOutRE _ _ _ _ _ _ _ _ = V
    generalize ConLecheX86.Prove.F9.PinsC.NatOpTblCells = N
    ac_rfl
  rw [e] at hm hT
  obtain ⟨h14, h15, hsp, hdf⟩ := hs
  exact wide_runs hk h14 hw hm fun s hr hd h => hT s ⟨by rw [hr]; exact h14, by rw [hr]; exact h15, by rw [hr]; exact hsp, hd.trans hdf⟩ h

end Start

end ConLecheX86.F2.Again
