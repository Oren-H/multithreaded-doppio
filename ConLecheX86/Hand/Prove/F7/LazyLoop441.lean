import ConLecheX86.Hand.Prove.F7.LazyArms441
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.Hand.Prove.F7.OffPlain
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Lazy
open_if_ns ConLecheX86.Prove
open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm

section LoopRegions

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **The return** of `lazy_delta` from a loop cut's frame (the three saved words and the 80 bytes of slots given
back to the stack area). -/
theorem ld_ret80 {n : Nat} {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t st : MachineData} {b w0 w8 : BitVec 64}
    (v : LazyResH) (σ' : RState) (x' : KImg V) (φ' : Nat)
    (hb : t.regs.rsp.toBitVec = b + 104#64) (h1 : x.lo.toNat ≤ b.toNat) (h2 : b.toNat + 112 ≤ 2 ^ 64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hM : full V K n x x.σ = .ok (v, σ')) (hres : resLazyH v σ' st.noMem)
    (hrep : KRep V x.fe x' σ') (hgeo : KGeom V x.x x') (hext : x.σ.store.Ext σ'.store) (hφ : φ' ≤ x.φ)
    (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    (hm : st.dmem ⊨ ((b + 104#64) ↦₆₄ ra.toBitVec) ∗ ((b + 96#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((b + 88#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 80#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      (b ↦₆₄ w0) ∗ ((b + 8#64) ↦₆₄ w8) ∗ memRegion (b + 16#64) 64 ∗
      ((KCells V x.S x.B x' ∗ KnotWords x.S x.lim φ' x.e ∗ memRegion x.lo (b.toNat - x.lo.toNat)) ∗ R)) :
    (lazyC V K n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret V v σ' x' φ' hrsp hdf hsaved hkept
    ⟨hM, hres, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
  rw [hb, ConLecheX86.F2.Prove.F7.Step.frame_region h1 h2]
  replace hm := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (slots_join b w0 w8 _))))) hm
  rw [slots80 b] at hm
  have hm' := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))) hm
  dsimp only
  simp only [emp_sepConj]
  xsep hm'

set_option maxHeartbeats 4000000 in
/-- **The entry**: the guard, the three pushes and the 80 bytes of slots, the arguments kept in `rbx`, `rbp`,
`r12`; the loop starts at the entry's pair, state, image and fuel. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) {n : Nat} (x : KArgs V HHD) (R : SepProp) (ra : Int64)
    (t : MachineData) : (cuts V K n x R ra t).Region ((lazyC V K n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨⟨hdi, hsi, hdx, hla, hlb⟩, hz0, hz8⟩, hrep, hφn, hφt, hlim, -⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have hr56 : X86WP.RdOK (s.regs.r14.toBitVec + 56#64) 8 := X86WP.RdOK.of_wr (hSw.sub 56 8 (by omega))
  simp only [knotWords_unf] at hmem ⊢
  rw [← h14] at hmem ⊢
  xrun hk
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (any_absorb (any_frame hm))
  case h.hf =>
    rename_i hg
    have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult_eq_decide, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
    have h104 : x.lo.toNat + 104 ≤ s.regs.rsp.toBitVec.toNat := by rw [slack_val] at hlim; omega
    rw [memRegion_split_below (n := 104) h104] at hmem ⊢
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 104) (by omega)
    xrun hk
    obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
    have hr104 : (s.regs.rsp.toBitVec - 104#64).toNat = s.regs.rsp.toBitVec.toNat - 104 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    xcut (.iter ⟨x.a.a, x.a.b, x.σ, x.x, x.φ, defeqLoopFuel, s.regs.rcx.toBitVec, s.regs.r8.toBitVec⟩)
    · refine ⟨⟨?_, ?_, hdi, hsi, hdx, h13, h14', h15', hdf, hkept, h14' ▸ h14, h15' ▸ h15, hφn, hφt, hlim,
        hsp ▸ hge, hsp ▸ harea, hacc, hrep, KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, hla, hlb,
        ?_⟩, rfl, hz0, hz8⟩
      · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 104#64 + 104#64
        rw [← hsp]; bv_omega
      · show (s.regs.rsp.toBitVec - 104#64).toNat % 16 = 0
        rw [hr104]; omega
      · show x.φ ≤ defeqLoopFuel
        rw [defeqLoopFuel_eq]; exact hφt
    · show m ⊨ LoopMem V x R ra t _ _
      simp only [LoopMem, knotWords_unf]
      have e1 : s.regs.rsp.toBitVec - 104#64 + 104#64 = s.regs.rsp.toBitVec := by bv_omega
      have e2 : s.regs.rsp.toBitVec - 104#64 + 96#64 = s.regs.rsp.toBitVec - 8#64 := by bv_omega
      have e3 : s.regs.rsp.toBitVec - 104#64 + 88#64 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
      have e4 : s.regs.rsp.toBitVec - 104#64 + 80#64 = s.regs.rsp.toBitVec - 24#64 := by bv_omega
      have e5 : s.regs.rsp.toBitVec - 104#64 + 8#64 = s.regs.rsp.toBitVec - 96#64 := by bv_omega
      have e6 : s.regs.rsp.toBitVec - 104#64 + 16#64 = s.regs.rsp.toBitVec - 88#64 := by bv_omega
      show m ⊨ ((s.regs.rsp.toBitVec - 104#64 + 104#64) ↦₆₄ _) ∗ ((s.regs.rsp.toBitVec - 104#64 + 96#64) ↦₆₄ _) ∗
        ((s.regs.rsp.toBitVec - 104#64 + 88#64) ↦₆₄ _) ∗ ((s.regs.rsp.toBitVec - 104#64 + 80#64) ↦₆₄ _) ∗
        ((s.regs.rsp.toBitVec - 104#64) ↦₆₄ _) ∗ ((s.regs.rsp.toBitVec - 104#64 + 8#64) ↦₆₄ _) ∗
        memRegion (s.regs.rsp.toBitVec - 104#64 + 16#64) 64 ∗
        ((_ ∗ _ ∗ memRegion x.lo ((s.regs.rsp.toBitVec - 104#64).toNat - x.lo.toNat)) ∗ R)
      rw [e1, e2, e3, e4, e5, e6, hr104, ← h14, ← hbx, ← hbp, ← h12]
      xsep hm
    · show 2 ^ 36 * (3 * x.φ) < 2 ^ 128
      rw [fuelTop_val] at hφt; omega

set_option maxHeartbeats 64000000 in
theorem r_iter {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hc : Callees V K nu n)
    (hSl : ConLecheX86.F2.Prove.F7.Arm.HSlots V) (x : KArgs V HHD) (R : SepProp)
    (ra : Int64) (t : MachineData) (g : G V) :
    (cuts V K n x R ra t).Region ((lazyC V K n).Outcome 0 x R ra t) (.iter g) := by
  xenter hk
  obtain ⟨⟨hsp, hal, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hB, hφn, hφt, hlim, hge, harea, hacc, hrep, hgeo,
    hext, hφx, hext_pk, hla, hlb, hφm⟩, hfull, hslw⟩ := hpre
  have hLR : LoopRegs V n x t g s := ⟨hsp, hal, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hB, hφn, hφt, hlim, hge,
    harea, hacc, hrep, hgeo, hext, hφx, hext_pk, hla, hlb, hφm⟩
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hB' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [hS']; exact hacc.1.1
  have hr64 : X86WP.RdOK (s.regs.r14.toBitVec + 64#64) 8 := X86WP.RdOK.of_wr (hSw.sub 64 8 (by omega))
  have hw64 : X86WP.WrOK (s.regs.r14.toBitVec + 64#64) 8 := hSw.sub 64 8 (by omega)
  have hsl : cStackSlack = 1048576 := rfl
  have hA2 := harea.2.1
  have hst : s.regs.rsp.toBitVec.toNat + 104 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 104) % 2 ^ 64 := by
      rw [hsp, BitVec.toNat_add]; rfl
    omega
  have hr1240 : X86WP.RdOK (s.regs.r14.toBitVec + 1240#64) 8 := X86WP.RdOK.of_wr (hSw.sub 1240 8 (by omega))
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 112) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
  have hacc0 : KAcc V x.S x.B g.xi := hacc.of_geom hgeo
  have hsr : X86WP.RdOK s.regs.rsp.toBitVec 112 := by
    have := (harea.guard (slack := 104) (by omega)).1
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]; bv_omega] at this
  have ha32 : g.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : g.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  obtain ⟨⟨-, hwB0, -, -, -⟩, -, -, hrH0, -⟩ := id hacc0
  have hBr0 : X86WP.RdOK s.regs.r15.toBitVec (4 * g.xi.img.us.length) := X86WP.RdOK.of_wr (hB' ▸ hwB0)
  obtain ⟨hhl, hz70, hs71⟩ := hSl x.fe g.σ.store g.xi.img g.xi.hs hrep.1 hrep.2.2.2.1
  have hr70 : X86WP.RdOK (s.regs.r14.toBitVec + 8472#64) 4 := by
    have e : x.S + 8472#64 = x.S + 8192#64 + BitVec.ofNat 64 280 := by rw [BitVec.add_assoc]; rfl
    rw [hS', e]; exact hrH0.sub 280 4 (by omega)
  have hr71 : X86WP.RdOK (s.regs.r14.toBitVec + 8476#64) 4 := by
    have e : x.S + 8476#64 = x.S + 8192#64 + BitVec.ofNat 64 284 := by rw [BitVec.add_assoc]; rfl
    rw [hS', e]; exact hrH0.sub 284 4 (by omega)
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hla
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlb
  have hspa := ConLecheX86.F2.Prove.F7.Arm.span_of_viewE hrep.1 hva
  have hspb := ConLecheX86.F2.Prove.F7.Arm.span_of_viewE hrep.1 hvb
  have hbwa : s.regs.rbx.toBitVec.toNat < g.xi.img.us.length := by rw [hbx]; omega
  have hbwb : s.regs.rbp.toBitVec.toNat < g.xi.img.us.length := by rw [hbp]; omega
  have hja : s.regs.rbx.toBitVec.toNat + 2 < g.xi.img.us.length := by rw [hbx]; omega
  have hjb : s.regs.rbp.toBitVec.toNat + 2 < g.xi.img.us.length := by rw [hbp]; omega
  have htA' : BitVec.setWidth 32 (BitVec.setWidth 8 (g.xi.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) =
      BitVec.ofNat 32 (tagOf (.e va)) := hbx ▸ ConLecheX86.F2.Prove.F7.QuickDefeq.tag32 hrep.1.arena hva
  have htB' : BitVec.setWidth 32 (BitVec.setWidth 8 (g.xi.img.us.getD s.regs.rbp.toBitVec.toNat 0#32)) =
      BitVec.ofNat 32 (tagOf (.e vb)) := hbp ▸ ConLecheX86.F2.Prove.F7.QuickDefeq.tag32 hrep.1.arena hvb
  have hca := ConLecheX86.F2.Prove.F7.Offset.hcmp hbx ha32
  have hcb := ConLecheX86.F2.Prove.F7.Offset.hcmp hbp hb32
  have hwf := hrep.1.wf
  have hwf2 := hrep.1.wf2
  have har := hrep.1.arena
  have hp : PayloadOK2 g.σ.store g.xi.img.us := V.payload hrep.2.1
  have hfvA := hasFV_bit hrep.1.arena hva
  have hfvB := hasFV_bit hrep.1.arena hvb
  simp only [LoopMem, knotWords_unf, kCells_unf, storeCells_unf] at hmem ⊢
  rw [← hS', ← hB'] at hmem
  rw [← hS'] at ⊢
  try rw [← hB'] at ⊢
  xrun hk
  case ht =>
    xend
    have h0 := any_frame hm
    refine ConLecheX86.F2.Prove.F7.rmC.out_end V Exit.GiveUp.exhausted h14 h15 hdf hkept ?_
    repeat (first | exact h0 | replace h0 := any_absorb h0)
  all_goals (
    have hφ1 : 1 ≤ g.φ := by
      have hlt : g.φ < 2 ^ 64 := by rw [fuelTop_val] at hφt; omega
      have hfl : (BitVec.ofNat 64 g.φ).ult 1#64 = false := by assumption
      simp only [BitVec.ult_eq_decide, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt] at hfl
      omega
    obtain ⟨m', hm'⟩ : ∃ m', g.m = m' + 1 := ⟨g.m - 1, by omega⟩
    have hfu : BitVec.ofNat 64 g.φ - 1#64 = BitVec.ofNat 64 (g.φ - 1) := by
      have hlt : g.φ < 2 ^ 64 := by rw [fuelTop_val] at hφt; omega
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  all_goals try (
    xcallK2 hc.offset with { x with x := g.xi, σ := g.σ, φ := g.φ - 1, a := (⟨g.a, g.b, x.a.d⟩ : HHD) } (frame := F1)
    case hmem =>
      simp only [kAt_unf, knotWords_unf, kCells_unf, storeCells_unf]
      rw [← hS', ← hB', ← hfu]
      xent
    case h14 => exact hS'
    case h15 => exact hB'
    case hregs =>
      exact (show _ ∧ _ ∧ _ ∧ _ ∧ _ from ⟨hbx, hbp, h12, hla, hlb⟩)
    case hrep => exact hrep
    case hn => show g.φ - 1 ≤ n; omega
    case htop => show g.φ - 1 ≤ fuelTop; omega
    case hlo => exact hlim
    case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hacc => exact hacc0
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept ?_))
      repeat (first | exact hm' | replace hm' := any_absorb hm')
    case hret =>
      intro s1 v1 σ1 x1 φ1 hq1 hres1 hrep1 hgeo1 hext1 hφ1' hext1_pk
      dsimp only at hq1 hres1 hrep1 hgeo1 hext1 hφ1' hext1_pk
      simp only [kAt_unf, knotWords_unf, kCells_unf, storeCells_unf]
      rw [← hS', ← hB']
      have hG1 : KGeom V x.x x1 := hgeo.trans hgeo1
      have hX1 : x.σ.store.Ext σ1.store := hext.trans hext1
      have hX1_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)
      have hacc1 : KAcc V x.S x.B x1 := hacc.of_geom hG1
      obtain ⟨⟨-, hwB1, -, -, -⟩, -, -, -, -⟩ := id hacc1
      have hwB1' : WrOK s.regs.r15.toBitVec (4 * x1.img.us.length) := hB' ▸ hwB1
      have hBr1 : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := RdOK.of_wr hwB1'
      have hla1 : LiveE σ1.store g.a := hla.ext hext1
      have hlb1 : LiveE σ1.store g.b := hlb.ext hext1
      obtain ⟨va1, hva1⟩ := Option.isSome_iff_exists.mp hla1
      obtain ⟨vb1, hvb1⟩ := Option.isSome_iff_exists.mp hlb1
      have hspa1 := ConLecheX86.F2.Prove.F7.Arm.span_of_viewE hrep1.1 hva1
      have hspb1 := ConLecheX86.F2.Prove.F7.Arm.span_of_viewE hrep1.1 hvb1
      have hbwa1 : s.regs.rbx.toBitVec.toNat < x1.img.us.length := by rw [hbx]; omega
      have hbwb1 : s.regs.rbp.toBitVec.toNat < x1.img.us.length := by rw [hbp]; omega
      have hfvA1 := hasFV_bit hrep1.1.arena hva1
      have hfvB1 := hasFV_bit hrep1.1.arena hvb1
      have hres1' : s1.regs.rax.toBitVec.toNat = ConLecheX86.Prove.F7.Arm.obCode v1 := hres1
      have hφ1m : φ1 ≤ m' := by omega
      xrun hk
      case ht.h.h.h.h =>
        rename_i hne2
        obtain ⟨b1, rfl, hb1⟩ := ob_some hres1' hne2
        xend
        refine ld_ret80 V K (w0 := g.w0) (w8 := g.w8) (.verdict b1) σ1 x1 φ1 hsp (by omega) (by omega)
          (by rw [hsp]; bv_omega) rfl ⟨rfl, rfl, rfl, h13, h14, h15⟩
          hkept ?_ hb1 hrep1 hG1 hX1 (by omega) hX1_pk ?_
        · rw [hfull, hm']; exact ld_off hq1
        · simp only [kCells_unf, storeCells_unf, knotWords_unf]
          rw [← hS', ← hB']
          xsep hm
      all_goals
        first
        |
          (
            rename_i h2 he _ _ hfv
            have hv1 := ob_none hres1' h2
            subst hv1
            have hnf : foldB x.e σ1 g.a g.b = false := by
              rw [foldB, tower_eq he, Bool.false_or, hfvA1, hfvB1, ← fv_test32, ← hbx, ← hbp]; exact hfv
            xcut (.step ⟨g.a, g.b, σ1, x1, φ1, m', g.w0, g.w8⟩)
            · refine ⟨loopRegs_next V (w0' := g.w0) (w8' := g.w8) hLR rfl hbx hbp rfl rfl rfl rfl rfl hkept hrep1 hgeo1 hext1
                (by omega) hext1_pk hla1 hlb1 hφ1m, ?_, hslw.1.ext hext1, hslw.2.ext hext1⟩
              rw [hfull, hm']; exact ld_nofold hq1 hnf
            · show m ⊨ LoopMem V x R ra t _ _
              simp only [LoopMem, kCells_unf, storeCells_unf, knotWords_unf]
              rw [← hS', ← hB']
              xsep hm
            · show 2 ^ 36 * (3 * φ1 + 1) < 2 ^ 36 * (3 * g.φ); omega
          )
        |
          (
            have h2 : BitVec.setWidth 32 s1.regs.rax.toBitVec = 2#32 := by assumption
            have hv1 := ob_none hres1' h2
            subst hv1
            have hfo : foldB x.e σ1 g.a g.b = true := by
              first
              | (have he : (BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) == 0#8) = false := by assumption
                 rw [foldB, tower_ne he, Bool.true_or])
              | (have he : BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) = 0#8 := by assumption
                 rename_i hfv
                 rw [foldB, tower_eq he, Bool.false_or, hfvA1, hfvB1, ← fv_test32, ← hbx, ← hbp]; exact fv_eq_zero hfv)
            xcut (.folda ⟨g.a, g.b, σ1, x1, φ1, m', g.w0, g.w8⟩)
            · refine ⟨loopRegs_next V (w0' := g.w0) (w8' := g.w8) hLR rfl hbx hbp rfl rfl rfl rfl rfl hkept hrep1 hgeo1 hext1
                (by omega) hext1_pk hla1 hlb1 hφ1m, ?_, hslw.1.ext hext1, hslw.2.ext hext1⟩
              rw [hfull, hm']; exact ld_fold hq1 hfo
            · show m ⊨ LoopMem V x R ra t _ _
              simp only [LoopMem, kCells_unf, storeCells_unf, knotWords_unf]
              rw [← hS', ← hB']
              xsep hm
            · show 2 ^ 36 * (3 * φ1 + 2) < 2 ^ 36 * (3 * g.φ); omega
          ))
  all_goals try (
    have hnf : foldB x.e g.σ g.a g.b = false := by
      rw [foldB, tower_eq (e := x.e) (by assumption), Bool.false_or, hfvA, hfvB, ← fv_test32, ← hbx, ← hbp]
      assumption
    try (simp only [htA', htB', hca, hcb, beq_eq_false_iff_ne, ne_eq,
      ConLecheX86.F2.Prove.F7.QuickDefeq.tag_eq_iff _ _ (by decide : 9 < 32),
      ConLecheX86.F2.Prove.F7.QuickDefeq.tag_eq_iff _ _ (by decide : 5 < 32)] at *)
    have hq := ConLecheX86.Hand.Prove.F7.OffPlain.off_plain (k := K x.fe n x.e) (d := x.a.d)
      (z := (g.xi.hs.getD 70 0#32).toNat) (g := (g.xi.hs.getD 71 0#32).toNat) hwf har hp hz70 hs71 hva hvb
      (by
        first
        | exact Or.inr ⟨by omega, by omega, by omega⟩
        | (obtain ⟨f, y, hfy⟩ := ConLecheX86.F2.Prove.F7.Offset.tag_app (v := va) (by omega)
           subst hfy
           have hfw : g.xi.img.us.getD (g.a + 1) 0#32 = BitVec.ofNat 32 f ∧
               g.xi.img.us.getD (g.a + 2) 0#32 = BitVec.ofNat 32 y :=
             ConLecheX86.F2.Prove.F7.Arm.fields_of_viewE har hva
           obtain ⟨⟨vf, hvf⟩, -⟩ := ConLecheX86.F2.Prove.F7.Offset.app_live hwf hva
           have hf32 : f < 2 ^ 32 :=
             ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 (ConLecheX86.F2.Prove.F7.Offset.live_of hvf)
           have hne : ¬ g.xi.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32 = g.xi.hs.getD 71 0#32 := by
             assumption
           rw [hbx, hfw.1, ConLecheX86.F2.Prove.F7.Offset.ofNat32_eq hf32] at hne
           exact Or.inl ⟨f, y, rfl, hne⟩))
      (by
        first
        | exact Or.inr ⟨by omega, by omega, by omega⟩
        | (obtain ⟨f, y, hfy⟩ := ConLecheX86.F2.Prove.F7.Offset.tag_app (v := vb) (by omega)
           subst hfy
           have hfw : g.xi.img.us.getD (g.b + 1) 0#32 = BitVec.ofNat 32 f ∧
               g.xi.img.us.getD (g.b + 2) 0#32 = BitVec.ofNat 32 y :=
             ConLecheX86.F2.Prove.F7.Arm.fields_of_viewE har hvb
           obtain ⟨⟨vf, hvf⟩, -⟩ := ConLecheX86.F2.Prove.F7.Offset.app_live hwf hvb
           have hf32 : f < 2 ^ 32 :=
             ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 (ConLecheX86.F2.Prove.F7.Offset.live_of hvf)
           have hne : ¬ g.xi.img.us.getD (s.regs.rbp.toBitVec.toNat + 1) 0#32 = g.xi.hs.getD 71 0#32 := by
             assumption
           rw [hbp, hfw.1, ConLecheX86.F2.Prove.F7.Offset.ofNat32_eq hf32] at hne
           exact Or.inl ⟨f, y, rfl, hne⟩))
    xcut (.step ⟨g.a, g.b, g.σ, g.xi, g.φ - 1, m', g.w0, g.w8⟩)
    · refine ⟨loopRegs_next V (w0' := g.w0) (w8' := g.w8) hLR rfl hbx hbp rfl rfl rfl rfl (by first | exact hdf | rfl) hkept hrep (KGeom.refl _)
        (Store.Ext.refl _) (by omega) (fun _ _ _ => rfl) hla hlb (by omega), ?_, hslw⟩
      rw [hfull, hm']; exact ld_nofold hq hnf
    · show m ⊨ LoopMem V x R ra t _ _
      simp only [LoopMem, kCells_unf, storeCells_unf, knotWords_unf]
      rw [← hS', ← hB', ← hfu]
      xsep hm
    · show 2 ^ 36 * (3 * (g.φ - 1) + 1) < 2 ^ 36 * (3 * g.φ); omega)
  all_goals (
    have hfo : foldB x.e g.σ g.a g.b = true := by
      first
      | (rw [foldB, tower_ne (e := x.e) (by assumption), Bool.true_or])
      | (rw [foldB, tower_eq (e := x.e) (by assumption), Bool.false_or, hfvA, hfvB, ← fv_test32, ← hbx, ← hbp]
         exact fv_eq_zero (by assumption))
    try (simp only [htA', htB', hca, hcb, beq_eq_false_iff_ne, ne_eq,
      ConLecheX86.F2.Prove.F7.QuickDefeq.tag_eq_iff _ _ (by decide : 9 < 32),
      ConLecheX86.F2.Prove.F7.QuickDefeq.tag_eq_iff _ _ (by decide : 5 < 32)] at *)
    have hq := ConLecheX86.Hand.Prove.F7.OffPlain.off_plain (k := K x.fe n x.e) (d := x.a.d)
      (z := (g.xi.hs.getD 70 0#32).toNat) (g := (g.xi.hs.getD 71 0#32).toNat) hwf har hp hz70 hs71 hva hvb
      (by
        first
        | exact Or.inr ⟨by omega, by omega, by omega⟩
        | (obtain ⟨f, y, hfy⟩ := ConLecheX86.F2.Prove.F7.Offset.tag_app (v := va) (by omega)
           subst hfy
           have hfw : g.xi.img.us.getD (g.a + 1) 0#32 = BitVec.ofNat 32 f ∧
               g.xi.img.us.getD (g.a + 2) 0#32 = BitVec.ofNat 32 y :=
             ConLecheX86.F2.Prove.F7.Arm.fields_of_viewE har hva
           obtain ⟨⟨vf, hvf⟩, -⟩ := ConLecheX86.F2.Prove.F7.Offset.app_live hwf hva
           have hf32 : f < 2 ^ 32 :=
             ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 (ConLecheX86.F2.Prove.F7.Offset.live_of hvf)
           have hne : ¬ g.xi.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32 = g.xi.hs.getD 71 0#32 := by
             assumption
           rw [hbx, hfw.1, ConLecheX86.F2.Prove.F7.Offset.ofNat32_eq hf32] at hne
           exact Or.inl ⟨f, y, rfl, hne⟩))
      (by
        first
        | exact Or.inr ⟨by omega, by omega, by omega⟩
        | (obtain ⟨f, y, hfy⟩ := ConLecheX86.F2.Prove.F7.Offset.tag_app (v := vb) (by omega)
           subst hfy
           have hfw : g.xi.img.us.getD (g.b + 1) 0#32 = BitVec.ofNat 32 f ∧
               g.xi.img.us.getD (g.b + 2) 0#32 = BitVec.ofNat 32 y :=
             ConLecheX86.F2.Prove.F7.Arm.fields_of_viewE har hvb
           obtain ⟨⟨vf, hvf⟩, -⟩ := ConLecheX86.F2.Prove.F7.Offset.app_live hwf hvb
           have hf32 : f < 2 ^ 32 :=
             ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 (ConLecheX86.F2.Prove.F7.Offset.live_of hvf)
           have hne : ¬ g.xi.img.us.getD (s.regs.rbp.toBitVec.toNat + 1) 0#32 = g.xi.hs.getD 71 0#32 := by
             assumption
           rw [hbp, hfw.1, ConLecheX86.F2.Prove.F7.Offset.ofNat32_eq hf32] at hne
           exact Or.inl ⟨f, y, rfl, hne⟩))
    xcut (.folda ⟨g.a, g.b, g.σ, g.xi, g.φ - 1, m', g.w0, g.w8⟩)
    · refine ⟨loopRegs_next V (w0' := g.w0) (w8' := g.w8) hLR rfl hbx hbp rfl rfl rfl rfl (by first | exact hdf | rfl) hkept hrep (KGeom.refl _)
        (Store.Ext.refl _) (by omega) (fun _ _ _ => rfl) hla hlb (by omega), ?_, hslw⟩
      rw [hfull, hm']; exact ld_fold hq hfo
    · show m ⊨ LoopMem V x R ra t _ _
      simp only [LoopMem, kCells_unf, storeCells_unf, knotWords_unf]
      rw [← hS', ← hB', ← hfu]
      xsep hm
    · show 2 ^ 36 * (3 * (g.φ - 1) + 2) < 2 ^ 36 * (3 * g.φ); omega)

set_option maxHeartbeats 4000000 in
theorem r_folda {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hc : Callees V K nu n) (x : KArgs V HHD) (R : SepProp)
    (ra : Int64) (t : MachineData) (g : G V) :
    (cuts V K n x R ra t).Region ((lazyC V K n).Outcome 0 x R ra t) (.folda g) := by
  xenter hk
  obtain ⟨⟨hsp, hal, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hB, hφn, hφt, hlim, hge, harea, hacc, hrep, hgeo,
    hext, hφx, hext_pk, hla, hlb, hφm⟩, hfull, hslw⟩ := hpre
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hB' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have hsl : cStackSlack = 1048576 := rfl
  have hA2 := harea.2.1
  have hst : s.regs.rsp.toBitVec.toNat + 104 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 104) % 2 ^ 64 := by
      rw [hsp, BitVec.toNat_add]; rfl
    omega
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 112) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
  have hsr : X86WP.RdOK s.regs.rsp.toBitVec 112 := by
    have := (harea.guard (slack := 104) (by omega)).1
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]; bv_omega] at this
  have hacc0 : KAcc V x.S x.B g.xi := hacc.of_geom hgeo
  have hLR : LoopRegs V n x t g s := ⟨hsp, hal, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hB, hφn, hφt, hlim, hge,
    harea, hacc, hrep, hgeo, hext, hφx, hext_pk, hla, hlb, hφm⟩
  simp only [LoopMem, knotWords_unf] at hmem ⊢
  rw [← hS'] at hmem ⊢
  xrun hk
  xcallK2 hc.rnat with { x with x := g.xi, σ := g.σ, φ := g.φ, a := (⟨g.a, x.a.d⟩ : HD) } (frame := F1)
  case hmem =>
    simp only [kAt_unf, knotWords_unf]
    rw [← hS']
    xent
  case h14 => exact hS'
  case h15 => exact hB'
  case hregs => exact (show _ ∧ _ ∧ _ from ⟨hbx, h12, hla⟩)
  case hrep => exact hrep
  case hn => show g.φ ≤ n; omega
  case htop => show g.φ ≤ fuelTop; omega
  case hlo => exact hlim
  case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hacc0
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept ?_))
    repeat (first | exact hm' | replace hm' := any_absorb hm')
  case hret =>
    intro s2 o2 σ2 x2 φ2 hq2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
    dsimp only at hq2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
    simp only [kAt_unf, knotWords_unf]
    rw [← hS']
    have hG2 : KGeom V x.x x2 := hgeo.trans hgeo2
    have hX2 : x.σ.store.Ext σ2.store := hext.trans hext2
    have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2 hext_pk hext2_pk)
    have hacc2 : KAcc V x.S x.B x2 := hacc.of_geom hG2
    have hla2 : LiveE σ2.store g.a := hla.ext hext2
    have hlb2 : LiveE σ2.store g.b := hlb.ext hext2
    xrun hk
    case h.hf.h.h.h =>
      rename_i hnz
      obtain ⟨a2, rfl, hra, hla2'⟩ := oh_nz hres2 hnz
      xcallK2 hc.knot with { x with x := x2, σ := σ2, φ := φ2, a := (⟨a2, g.b, x.a.d⟩ : HHD) } (frame := F2)
      case hmem =>
        simp only [kAt_unf, knotWords_unf]
        rw [← hS']
        xent
      case h14 => exact hS'
      case h15 => exact hB'
      case hregs => exact (show _ ∧ _ ∧ _ ∧ _ ∧ _ from ⟨hra, hbp, h12, hla2', hlb2⟩)
      case hrep => exact hrep2
      case hn => show φ2 ≤ n; omega
      case htop => show φ2 ≤ fuelTop; omega
      case hlo => exact hlim
      case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hacc => exact hacc2
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal
      case hdf => rfl
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept ?_))
        repeat (first | exact hm' | replace hm' := any_absorb hm')
      case hret =>
        intro s3 v3 σ3 x3 φ3 hq3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        dsimp only at hq3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        simp only [kAt_unf, knotWords_unf]
        rw [← hS']
        xrun hk
        xend
        refine ld_ret80 V K (w0 := g.w0) (w8 := g.w8) (.verdict v3) σ3 x3 φ3 hsp (by omega) (by omega)
          (by rw [hsp]; bv_omega) rfl ⟨rfl, rfl, rfl, h13, h14, h15⟩
          hkept ?_ hres3 hrep3 (hG2.trans hgeo3) (hX2.trans hext3) (by omega) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk) ?_
        · rw [hfull]; exact fo_a hq2 hq3
        · simp only [knotWords_unf]
          rw [← hS']
          xsep hm
    case ht.h.h =>
      rename_i hz
      have ho2 := oh_zero hrep2.1 hres2 hz
      subst ho2
      xcallK2 hc.rnat with { x with x := x2, σ := σ2, φ := φ2, a := (⟨g.b, x.a.d⟩ : HD) } (frame := F3)
      case hmem =>
        simp only [kAt_unf, knotWords_unf]
        rw [← hS']
        xent
      case h14 => exact hS'
      case h15 => exact hB'
      case hregs => exact (show _ ∧ _ ∧ _ from ⟨hbp, h12, hlb2⟩)
      case hrep => exact hrep2
      case hn => show φ2 ≤ n; omega
      case htop => show φ2 ≤ fuelTop; omega
      case hlo => exact hlim
      case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hacc => exact hacc2
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal
      case hdf => rfl
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept ?_))
        repeat (first | exact hm' | replace hm' := any_absorb hm')
      case hret =>
        intro s3 o3 σ3 x3 φ3 hq3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        dsimp only at hq3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        simp only [kAt_unf, knotWords_unf]
        rw [← hS']
        have hG3 : KGeom V x.x x3 := hG2.trans hgeo3
        have hX3 : x.σ.store.Ext σ3.store := hX2.trans hext3
        have hX3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk)
        have hacc3 : KAcc V x.S x.B x3 := hacc.of_geom hG3
        have hla3 : LiveE σ3.store g.a := hla2.ext hext3
        have hlb3 : LiveE σ3.store g.b := hlb2.ext hext3
        xrun hk
        case ht =>
          rename_i hz3
          have ho3 := oh_zero hrep3.1 hres3 hz3
          subst ho3
          xcut (.step ⟨g.a, g.b, σ3, x3, φ3, g.m, g.w0, g.w8⟩)
          · refine ⟨loopRegs_next V (w0' := g.w0) (w8' := g.w8) hLR rfl hbx hbp rfl rfl rfl rfl rfl hkept hrep3 (hgeo2.trans hgeo3)
              (hext2.trans hext3) (by omega) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 hext3 hext2_pk hext3_pk) hla3 hlb3 (by omega), ?_,
              hslw.1.ext (hext2.trans hext3), hslw.2.ext (hext2.trans hext3)⟩
            rw [hfull]; exact fo_n hq2 hq3
          · show m ⊨ LoopMem V x R ra t _ _
            simp only [LoopMem, knotWords_unf]
            rw [← hS']
            xsep hm
          · show 2 ^ 36 * (3 * φ3 + 1) < 2 ^ 36 * (3 * g.φ + 2); omega
        case h.hf.h.h.h =>
          rename_i hnz
          obtain ⟨b2, rfl, hrb, hlb3'⟩ := oh_nz hres3 hnz
          xcallK2 hc.knot with { x with x := x3, σ := σ3, φ := φ3, a := (⟨g.a, b2, x.a.d⟩ : HHD) }
            (frame := F4)
          case hmem =>
            simp only [kAt_unf, knotWords_unf]
            rw [← hS']
            xent
          case h14 => exact hS'
          case h15 => exact hB'
          case hregs => exact (show _ ∧ _ ∧ _ ∧ _ ∧ _ from ⟨hbx, hrb, h12, hla3, hlb3'⟩)
          case hrep => exact hrep3
          case hn => show φ3 ≤ n; omega
          case htop => show φ3 ≤ fuelTop; omega
          case hlo => exact hlim
          case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
          case hacc => exact hacc3
          case hxacc => trivial
          case harea => exact harea'
          case hal => exact hal
          case hdf => rfl
          case hend =>
            intro ra' a' s' hg' hm'
            refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept ?_))
            repeat (first | exact hm' | replace hm' := any_absorb hm')
          case hret =>
            intro s4 v4 σ4 x4 φ4 hq4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
            dsimp only at hq4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
            simp only [kAt_unf, knotWords_unf]
            rw [← hS']
            xrun hk
            xend
            refine ld_ret80 V K (w0 := g.w0) (w8 := g.w8) (.verdict v4) σ4 x4 φ4 hsp (by omega) (by omega)
              (by rw [hsp]; bv_omega) rfl
              ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept ?_ hres4 hrep4 (hG3.trans hgeo4) (hX3.trans hext4) (by omega) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX3 hext4 hX3_pk hext4_pk) ?_
            · rw [hfull]; exact fo_b hq2 hq3 hq4
            · simp only [knotWords_unf]
              rw [← hS']
              xsep hm

end LoopRegions

end ConLecheX86.F2.Prove.F7.Lazy
