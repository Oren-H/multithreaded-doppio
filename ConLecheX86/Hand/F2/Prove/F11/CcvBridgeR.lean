import ConLecheX86.F2.Prove.F11.CcvBridge
import ConLecheX86.Hand.Model.ResolveMark
import ConLecheX86.Hand.F2.Prove.F9.CcvTierR

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp

open X86WP (XHost MemRd)

open ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Model.Ind ConLecheX86.Prove.Store

open_if_ns ConLecheX86.F2.Prove.F7

open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack)

open ConLecheX86.F2.Prove.F9.Arms (CcvI HOK NFlagOK ccvNeed CcvArgs)

namespace ConLecheX86.F2.Prove.F11

open_if_ns ConLecheX86.Prove.F11

variable (T : TierI)

/-- R copy of `CcvFacts` with the marking resolve step. -/
structure CcvFactsR (K : ColdI T.core) (hlb : Store → Handle → Bool) : Prop where
  ccv : ∀ fe cv aO aR aS, T.I.checkConstantVal fe cv aO aR aS = checkConstantValAtR T.core K fe cv aO aR aS
  hok : ∀ fe st hs, T.V.hOK fe st hs → hs.length = 4096 ∧ HOK fe.wk hs
  wkflag : ∀ fe st hs, T.V.hOK fe st hs → ∀ n, ∃ w, NFlagOK fe.wk n w
  hdr : ∀ fe x s h, KRep T.V fe x s → LiveN s.store h →
    h < 2 ^ 32 ∧ h < x.img.us.length ∧
      ConLecheX86.F2.Prove.F9.Arms.HdrOK K hlb s.store h ((x.img.us.getD h 0#32).setWidth 64)
  nflag : ∀ fe x s n, KRep T.V fe x s → (∃ v, s.store.node? n = some (.n v)) →
    n + 6 ≤ x.img.us.length ∧ NFlagOK fe.wk n (u64At x.img.us (n + 4))

section Inst

variable [XHost]

/-- R copy of `TierI.toCcv` with the marking resolve step. -/
noncomputable def TierI.toCcvR (K : ColdI T.core) (hlb : Store → Handle → Bool) (hf : CcvFactsR T K hlb) (cap : Nat) : CcvI where
  C := T.core
  K := K
  G := CcvGT T
  D := CcvD
  W S B d σ g := CcvW T S B d σ.core g.1
  Acc S B d := RdOK B (4 * cap) ∧ RdOK (S + 8192#64) (4 * 4096) ∧ d.b.acc
  LoOK g lo := lo.toNat + cStackSlack ≤ g.1.lim.toNat
  LiveH σ h := LiveN σ.core.store h ∧ RepAt T cap σ.core
  Grows σ g σ' g' := σ.core.store.Ext σ'.core.store ∧ IGeom T g.1.x g'.1.x ∧ g'.1.φ ≤ g.1.φ ∧
    ConLecheX86.F2.Prove.F7.KPadsKept σ.core.store σ'.core.store g.1.x.img g'.1.x.img ∧ g'.1.fe = g.1.fe ∧
    g'.1.lim = g.1.lim ∧ (RepAt T cap σ.core → RepAt T cap σ'.core)
  grows_refl σ g := ⟨Store.Ext.refl _, IGeom.refl T _, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _, rfl, rfl, id⟩
  grows_trans h1 h2 := ⟨h1.1.trans h2.1, IGeom.trans T h1.2.1 h2.2.1, Nat.le_trans h2.2.2.1 h1.2.2.1,
    ConLecheX86.F2.Prove.F7.KPadsKept.trans h1.1 h2.1 h1.2.2.2.1 h2.2.2.2.1,
    h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, fun r => h2.2.2.2.2.2.2 (h1.2.2.2.2.2.2 r)⟩
  live_grows hg hl := ⟨hl.1.ext hg.1, hg.2.2.2.2.2.2 hl.2⟩
  dec_grows hg hd := ConLecheX86.Link.isSome_decodeE_ext hg.1 hd
  lo_grows _ _ _ _ _ hg hlo := by
    show _ ≤ _
    rw [hg.2.2.2.2.2.1]; exact hlo
  live_lt hl := by
    obtain ⟨fe, x, hr, _⟩ := hl.2
    exact (hf.hdr fe x _ _ hr hl.1).1
  fv _ g := g.1.fe
  fv_core _ _ _ _ hg := hg.2.2.2.2.1
  hlb := hlb
  harea S B d σ g _ := by
    refine ⟨g.1.x.hs, g.2.1, fun h => by rw [g.2.2.1]; exact h.2.1, fun P R j ea hP hj hjb hea => ?_⟩
    have h1 := entails_trans hP (sepConj_mono_left (entails_trans (ccvW_cells T S B d σ.core g.1)
      (ccvCells_h T S B d g.1)))
    rw [sepConj_assoc] at h1
    have := ConLecheX86.Prove.Store.MemRd.of_words32_in (ea := ea) (off := 4 * j) h1 (by subst hea; bv_omega)
      (by omega) (by omega)
    rwa [show 4 * j / 4 = j by omega] at this
  hdr S B d σ g h hle _ := by
    classical
    have hl := hle.1
    obtain ⟨fe0, x0, hr0, hl0⟩ := hl.2
    have hb := hf.hdr fe0 x0 _ _ hr0 hl.1
    have hrd : RdOK B (4 * cap) → RdOK (B + BitVec.ofNat 64 (4 * h)) 4 := fun ha =>
      ha.sub _ _ (off_hdr (hl0 ▸ hb.2.1))
    by_cases hq : KRep T.V g.1.fe g.1.x σ.core
    · have hb' := hf.hdr _ _ _ _ hq hl.1
      refine ⟨g.1.x.img.us.getD h 0#32, hb'.2.2, fun ha => hrd ha.1, fun P R hP => ?_⟩
      have h1 := entails_trans hP (sepConj_mono_left (entails_trans (ccvW_cells T S B d σ.core g.1)
        (ccvCells_arena T S B d g.1)))
      rw [sepConj_assoc] at h1
      have := ConLecheX86.Prove.Store.MemRd.of_words32_unit_lowU (w := .W32) h1 (by decide) hb'.2.1
      exact this
    · refine ⟨x0.img.us.getD h 0#32, hb.2.2, fun ha => hrd ha.1, fun P R hP m hm => ?_⟩
      exact absurd (sat_pure (Satisfies.mono hP hm)).1 hq
  nflag S B d σ g n hln _ := by
    classical
    have hl := hln.1
    obtain ⟨fe0, x0, hr0, hl0⟩ := hl.2
    have hb := hf.nflag fe0 x0 _ _ hr0 hln.2
    have hrd : RdOK B (4 * cap) → RdOK (B + BitVec.ofNat 64 (4 * n + 16)) 8 := fun ha =>
      ha.sub _ _ (off_nflag (hl0 ▸ hb.1))
    by_cases hq : KRep T.V g.1.fe g.1.x σ.core
    · have hb' := hf.nflag _ _ _ _ hq hln.2
      refine ⟨u64At g.1.x.img.us (n + 4), hb'.2, fun ha => hrd ha.1, fun P R hP => ?_⟩
      have h1 := entails_trans hP (sepConj_mono_left (entails_trans (ccvW_cells T S B d σ.core g.1)
        (ccvCells_arena T S B d g.1)))
      rw [sepConj_assoc, WordsU.words32_pair B _ (n + 4) (lt_nflag hb'.1), sepConj_assoc] at h1
      have := MemRd.of_pts64_at (off := 4) (w := .W8) h1 (by decide)
      rw [wordOfBytes_bytesW64 _ _ _ (by decide), addr_nflag] at this
      exact this
    · obtain ⟨w, hw⟩ := g.2.2.2 n
      refine ⟨w, hw, fun ha => hrd ha.1, fun P R hP m hm => ?_⟩
      exact absurd (sat_pure (Satisfies.mono hP hm)).1 hq
  LpsL _ _ d L lps := CcvLps d L lps
  lps_cnt S B d σ g L lps P R hL hP := by
    obtain ⟨l, hLe, hl, hc⟩ := lps_word hL.1 hL.2
    have h1 := entails_trans hP (sepConj_mono_left (entails_trans (ccvW_cells T S B d σ.core g.1)
      (ccvCells_blk T S B d g.1)))
    rw [sepConj_assoc] at h1
    have := MemRd.of_words64RO_word (w := .W32) (o := 0) (j := l) h1 (by decide) hl
    rw [lo32_ofNat hc, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← hLe] at this
    exact this
  lps_rd S B d L lps hL ha := by
    obtain ⟨l, hLe, hl, _⟩ := lps_word hL.1 hL.2
    rw [hLe]
    exact ha.2.2.sub _ _ (by omega)
  lps_len S B d L lps hL := by
    obtain ⟨l, _, _, hc⟩ := lps_word hL.1 hL.2
    rw [← hc]; exact Nat.mod_lt _ (by decide)

end Inst

section Bridge

variable [XHost]

/-- R copy of `ccvIC_of_W` with the marking resolve step. -/
theorem ccvIC_of_WR (K : ColdI T.core) (hlb : Store → Handle → Bool) (hf : CcvFactsR T K hlb) {nc d : Nat}
    {l : Int64} (hnc : ccvNeed ≤ nc) (h : ∀ cap, (CcvI.ccvWR (T.toCcvR K hlb hf cap)).Meets d l) :
    (ccvIC T nc).Meets d l := by
  intro y R ra t hcall hargs hacc hstk
  let c2 : Contract (IArgs T CcvA) :=
    { ccvIC T nc with args := fun a t => (ccvIC T nc).args a t ∧ a.x.img.us.length = y.x.img.us.length }
  have hc2 : c2.Meets d l := by
    refine Contract.Meets.refine (h y.x.img.us.length) ?_
    intro a t m R hargs hacc _
    obtain ⟨⟨h14, h15, ⟨hrdi, hrsi, hrdx, hrcx, hLps, hcvl, htop, hnmd, hlpsd⟩, hrep, hφ, hslack, hneed, hroom⟩, hlen⟩ :=
      hargs
    obtain ⟨hka, hra, hxa, hsa⟩ := hacc
    have hok := hf.hok _ _ _ hrep.2.2.2.1
    have hrepat : RepAt T y.x.img.us.length a.σ := ⟨a.fe, a.x, hrep, hlen⟩
    let g : CcvGT T := ⟨⟨a.fe, a.x, a.φ, a.lim, a.rt⟩, hok.2, hok.1, hf.wkflag _ _ _ hrep.2.2.2.1⟩
    have hq : CcvQ T a.S a.B (ccvDOf T a) a.σ g.1 :=
      ⟨hrep, hka, hφ, hroom, hra, Nat.le_refl _⟩
    refine ⟨⟨a.S, a.B, ccvDOf T a, ccvSOf T a, g, a.lo, ⟨a.a.cv, a.a.L, a.a.aO, a.a.aR, a.a.aS⟩⟩, emp,
      ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => h⟩
    ·
      show KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗ a.a.b.cells ∗
          memRegion a.lo (t.noMem.regs.rsp.toBitVec.toNat - a.lo.toNat) ⊢
        (CcvW T a.S a.B (ccvDOf T a) a.σ g.1 ∗ memRegion a.lo (t.noMem.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ emp
      rw [sepConj_emp]
      unfold CcvW
      rw [sepConj_assoc]
      refine entails_trans ?_ (pure_intro hq)
      unfold CcvCells
      show _ ⊢ (KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗ a.a.b.cells ∗
        memRegion a.rt (a.rt.toNat - a.rt.toNat)) ∗ memRegion a.lo (t.noMem.regs.rsp.toBitVec.toNat - a.lo.toNat)
      rw [Nat.sub_self, memRegion_zero, sepConj_emp]
      xent
    ·
      have hdec : (a.σ.store.decodeE a.a.cv.type).isSome := by
        have hv : (a.σ.store.viewE? a.a.cv.type).isSome := hcvl.2
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hv
        exact ConLecheX86.Link.decodeE_isSome_of_view hrep.1.wf hv
      refine ⟨h14, h15, ⟨hrdi, hrsi, hrdx, hrcx, ⟨hLps, htop⟩, ⟨⟨⟨hcvl.1, hrepat⟩, nameNode_of_decodeN hnmd⟩,
        ⟨⟨liveN_of_liveE hcvl.2, hrepat⟩, hdec⟩⟩, ccv_decNs_isSome _ hlpsd⟩, hslack, ?_⟩
      have hneed' : a.lo.toNat + nc ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
      show a.lo.toNat + ccvNeed ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
    ·
      refine ⟨⟨?_, ?_, hxa⟩, hsa⟩
      · have := RdOK.of_wr hka.1.2.1
        rwa [hlen] at this
      · have := hka.2.2.2.1
        rwa [hok.1] at this
    ·
      intro s
      rw [sepConj_emp]
      refine sepExists_elim fun v => sepExists_elim fun p => pure_elim fun ⟨hmx, _, hg⟩ => ?_
      show CcvW T a.S a.B (ccvDOf T a) p.1.core p.2.1 ∗ _ ⊢ _
      unfold CcvW
      rw [sepConj_assoc]
      refine pure_elim fun hq' => ?_
      have hfe : p.2.1.fe = a.fe := hg.2.2.2.2.1
      have hlim : p.2.1.lim = a.lim := hg.2.2.2.2.2.1
      have hm' : T.I.checkConstantVal a.fe a.a.cv a.a.aO a.a.aR a.a.aS a.σ = .ok (v, p.1.core) := by
        rw [hf.ccv]; exact liftC_ok hmx
      refine Entails.sepExists_right v (Entails.sepExists_right p.1.core (Entails.sepExists_right p.2.1.x
        (Entails.sepExists_right p.2.1.φ (Entails.sepExists_right p.2.1.rt ?_))))
      refine entails_trans ?_ (pure_intro ⟨hm', trivial, hfe ▸ hq'.1, hg.2.1, hq'.2.1, hg.1, hg.2.2.1,
        hg.2.2.2.1, hq'.2.2.2.2.2, hq'.2.2.2.1⟩)
      unfold CcvCells
      rw [hlim]
      show (KCells T.V a.S a.B p.2.1.x ∗ KnotWords a.S a.lim p.2.1.φ false ∗ IbRoom a.S a.rb p.2.1.rt a.rl ∗
          a.a.b.cells ∗ memRegion a.rt (p.2.1.rt.toNat - a.rt.toNat)) ∗
          memRegion a.lo (t.noMem.regs.rsp.toBitVec.toNat - a.lo.toNat) ⊢
        KCells T.V a.S a.B p.2.1.x ∗ KnotWords a.S a.lim p.2.1.φ false ∗ IbRoom a.S a.rb p.2.1.rt a.rl ∗
          a.a.b.cells ∗ memRegion a.rt (p.2.1.rt.toNat - a.rt.toNat) ∗
          memRegion a.lo (t.noMem.regs.rsp.toBitVec.toNat - a.lo.toNat)
      xent
  exact hc2 y R ra t hcall ⟨hargs, rfl⟩ hacc hstk

end Bridge

end ConLecheX86.F2.Prove.F11
