import ConLecheX86.F2.Prove.F7.LitMajor
import ConLecheX86.F2.Prove.F7.LitMajorCode2
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Prove.F5.Spine2
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Model.M3c (mkNatLitHF2 mkAppHF2)
open ConLeche (natZeroName natSuccName)

namespace ConLecheX86.F2.Prove.F7.LitMajor
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-! ## Unit facts -/

/-- The low half of the header word is the header unit. -/
theorem sw_hdr (us : List (BitVec 32)) (j : Nat) : BitVec.setWidth 32 (hdrAt us j) = us.getD j 0#32 := by
  apply BitVec.eq_of_toNat_eq
  have h := (us.getD j 0#32).isLt
  simp only [hdrAt, BitVec.toNat_setWidth]
  show (us.getD j 0#32).toNat % 2 ^ 64 % 2 ^ 32 = (us.getD j 0#32).toNat
  omega

/-- A 64-bit field below `2^32` at unit `j`: unit `j` is its value. -/
theorem u64_lo {us : List (BitVec 32)} {j a : Nat} (h : u64At us j = BitVec.ofNat 64 a) (_ha : a < 2 ^ 32) :
    us.getD j 0#32 = BitVec.ofNat 32 a := by
  have hn := congrArg BitVec.toNat h
  unfold u64At at hn
  rw [BitVec.toNat_append_eq_mul_add, BitVec.toNat_ofNat] at hn
  have h0 := (us.getD j 0).isLt
  have h1 := (us.getD (j + 1) 0).isLt
  show us.getD j 0 = _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  omega

/-- `movl` of a unit below `2^32`, zero-extended. -/
theorem zx64_ofNat {a : Nat} (h : a < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 a) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- A natural literal's node takes at least four units. -/
theorem natLit_units (v : Nat) : 4 ≤ (Node.e (.natLit v)).units := by
  rw [ConLecheX86.Prove.Store.units_big rfl]
  have := two_le_words (Node.e (.natLit v))
  omega

/-! ## The regions -/

section Region

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (n : Nat) {nl nn : Nat}
    (hnl : nl + 32 ≤ cStackSlack) (hnn : nn + 32 ≤ cStackSlack)
    (hlit : (litOkK V nl).Meets 0 (Kraken.Labels.label! "lit_ok"))
    (hnat : (mkNatLitK V nn).Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    (hS : NatSlotRuns V)
    (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K n x R ra t).Region ((ConLecheX86.F2.Prove.F7.litMajorC V K n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hlive⟩, hrep, hφn, hφt, hlim, -⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have hok := hrep.1
  obtain ⟨ev, hv⟩ := Option.isSome_iff_exists.1 hlive
  obtain ⟨-, -, hi2, hiu, hi32⟩ := ConLecheX86.Prove.Store.live_facts2 hok hv
  have hu3 := ConLecheX86.F2.Prove.F5.Spine.three_le_units (Node.e ev)
  have hlenB : x.x.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  have hBw : WrOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact hacc.1.2.1
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := RdOK.of_wr hBw
  have hzx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.a.i := zx32 hdi hi32
  have hzi : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat < x.x.img.us.length := by
    rw [hzx]; omega
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have hr0 : RdOK s.regs.rsp.toBitVec 8 := RdOK.within_wr harea.2.2 (by
    have h1 := harea.1; have h2 := harea.2.1; simp only [BitVec.toNat_sub]; omega)
  have htag := tag_val hok.arena hv
  simp only [KCells, StoreCells2]
  rw [← h15, ← h14]
  xrun hk
  next =>
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1
      hsaved.2.2.2.2.2 hdf hkept (any_absorb (any_frame hm))
  next =>
    rename_i hg h9
    rw [hzx, htag] at h9
    xend
    have hnn : ∀ m, ev ≠ .natLit m := by rintro m rfl; simp [tagOf] at h9
    refine ret0 V K x.a.i x.σ x.x x.φ hsp rfl hdf hsaved hkept
      ⟨m_other hv hnn, ⟨hzx, hlive⟩, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _,
        Nat.le_refl _, fun _ _ _ => rfl⟩ ?_
    simp only [KCells, StoreCells2]
    rw [← h15, ← h14]
    xsep hm
  rename_i hg h9
  rw [hzx, htag] at h9
  obtain ⟨v, rfl⟩ : ∃ v, ev = .natLit v := by
    cases ev <;> simp [tagOf] at h9 <;> exact ⟨_, rfl⟩
  have hu4 := natLit_units v
  have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
  have h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlim; omega
  have h32 : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlim; omega
  rw [memRegion_split_below (n := 24) h24]
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) (by omega)
  have hr24 : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 24#64 - 8#64) := by
    have := harea.below (n := 32) h32
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 24#64 - 8#64 by bv_omega] at this
  have hal' : (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0 := by omega
  xrun hk
  xcallK2 (ConLecheX86.F2.Prove.F7.rmC.meets_of_le V hlit (Nat.le_refl _)) with
    (⟨x.S, x.B, x.fe, x.x, x.σ, x.φ, x.e, x.lo, x.lim, ⟨1⟩⟩ : KArgs V N1) (frame := FL)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, KCells, StoreCells2]
    rw [← h15, ← h14, hr24]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨rfl, Or.inl rfl⟩
  case hrep => exact hrep
  case hn => exact hφt
  case htop => exact hφt
  case hlo => exact hlim
  case hneed =>
    show x.lo.toNat + nl + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat; unfold cStackSlack at hlim hnl; omega
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
      (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    have hb1 : Red.natLitHF2 x.fe x.σ = .ok (v1, σ1) := hm1
    have hG1 : KGeom V x.x x1 := hgeo1
    have hX1 : x.σ.store.Ext σ1.store := hext1
    have hX1_pk := hext1_pk
    have hΦ1 : φ1 ≤ x.φ := hφ1
    have hv1 : σ1.store.viewE? x.a.i = some (.natLit v) := hX1.viewE? hv
    have hL1 : x1.img.us.length = x.x.img.us.length := hG1.1.1
    xrun hk
    rotate_left
    ·
      rename_i hb
      have hv0 := resB_false hres1 hb
      subst hv0
      xend
      exact ret3 V K x.a.i σ1 x1 φ1 hsp h24 rfl (by first | rfl | exact hdf) hsaved hkept
        ⟨m_keep hv hb1, ⟨hzx, hlive.ext hX1⟩, hrep1, hG1, hX1, hΦ1, hX1_pk⟩ hm
    rename_i hb
    have hv0 := resB_true hres1 hb
    subst hv0
    have hok1 := hrep1.1
    have hpay1 : PayloadOK2 σ1.store x1.img.us := V.payload hrep1.2.1
    have hlenB1 : x1.img.us.length ≤ 2 ^ 32 := by rw [hL1]; exact hlenB
    have hi1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 3 < x1.img.us.length := by
      rw [hzx, hL1]; omega
    have hB1 : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by rw [hL1]; exact hB
    have hbit : (fld (hdrAt x1.img.us x.a.i) 11 1 = 1) = (2 ^ 64 ≤ v) :=
      hpay1.natBit2 x.a.i _ (ConLecheX86.Link.node?_of_viewE hv1)
    have hhs1 : x1.hs = x.x.hs := hG1.2.2.2.1
    have hSl := hS x.fe σ1.store x1.img x1.hs hrep1.1 hrep1.2.2.2.1
    have hEF : EF V n x t := by
      refine ⟨?_, ?_, ?_, hφn, hφt, hlim, hacc, ?_, ?_, hi32⟩
      · rw [← hsaved.2.2.2.2.1]; exact h14
      · rw [← hsaved.2.2.2.2.2]; exact h15
      · rw [← hsp]; exact hal
      · rw [← hsp]; exact harea
      · rw [← hsp]; exact hge
    simp only [KCells, StoreCells2]
    rw [← h15, ← h14]
    xrun hk
    ·
      rename_i hbt _ hnz
      rw [hzx, ← sw_hdr x1.img.us x.a.i] at hbt
      rw [hzx] at hnz
      have hsm : v < 2 ^ 64 := by
        have h0 := (bit11 _).1 hbt
        rcases Nat.lt_or_ge v (2 ^ 64) with h | h
        · exact h
        · have h' : 2 ^ 64 ≤ v := h
          rw [← hbit] at h'; omega
      have hw1 := small_word1 hpay1 hv1 hsm
      rw [hw1] at hnz
      have hv0 : v ≠ 0 := by rintro rfl; simp at hnz
      obtain ⟨j, rfl⟩ : ∃ j, v = j + 1 := ⟨v - 1, by omega⟩
      rw [hzx, hw1]
      xcallK2 (ConLecheX86.F2.Prove.F7.rmC.meets_of_le V hnat (Nat.le_refl _)) with
        (⟨x.S, x.B, x.fe, x1, σ1, φ1, x.e, x.lo, x.lim, ⟨j⟩⟩ : KArgs V N1) (frame := FN)
      case hmem =>
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, KCells, StoreCells2]
        rw [← h15, ← h14, hr24]
        xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs =>
        show (BitVec.ofNat 64 (j + 1) - 1#64).toNat = j
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      case hrep => exact hrep1
      case hn => exact Nat.le_trans hΦ1 hφt
      case htop => exact Nat.le_trans hΦ1 hφt
      case hlo => exact hlim
      case hneed =>
        show x.lo.toNat + nn + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat; unfold cStackSlack at hlim hnn; omega
      case hacc => exact hacc.of_geom hG1
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal'
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2
          hkept (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
      case hret =>
        intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
        have hl2 : mkNatLitHF2 j σ1 = .ok (v2, σ2) := hm2
        have hG2 : KGeom V x.x x2 := hG1.trans hgeo2
        have hX2 : x.σ.store.Ext σ2.store := hX1.trans hext2
        have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext2 hX1_pk hext2_pk)
        have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hΦ1
        have hs71 : Red.const0F2 natSuccName σ1 = .ok ((x.x.hs.getD 71 0#32).toNat, σ1) := by
          have := (hSl.2.1 σ1 rfl).2; rw [hhs1] at this; exact this
        xrun hk
        xcut (.succ ⟨σ2, x2, φ2, v2⟩)
        · refine ⟨?_, ⟨by first | rfl | exact hdf, hkept, hsaved.2.2.2.1, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2⟩,
            hEF, hres2.1, hres2.2, hrep2, hG2, hX2, hΦ2, hX2_pk, ?_⟩
          · show s.regs.rsp.toBitVec - 24#64 = _; rw [hsp]
          · intro r σ' ha; exact m_succ hv hb1 hs71 (mkNatLitHMk_ok (by omega) hl2) ha
        · rw [hsaved.2.2.1, hsaved.2.1, hsaved.1] at hm
          xsep hm
    ·
      rename_i hbt
      rw [hzx, ← sw_hdr x1.img.us x.a.i] at hbt
      have hbig : 2 ^ 64 ≤ v := by
        have h1 := bit11_ne _ hbt
        rw [← hbit]; exact h1
      obtain ⟨hw1, hw4, hlimbs, hspan⟩ := big_facts hok1 hpay1 hv1 hbig
      obtain ⟨hk2, hvk⟩ := limbs_big hbig
      have hu2 : x1.img.us.getD (x.a.i + 2) 0#32 = BitVec.ofNat 32 (x.a.i + 6) := u64_lo hw1 (by omega)
      rw [hzx, hu2, zx64_ofNat (by omega)]
      have hq6 : (BitVec.ofNat 64 (x.a.i + 6)).toNat = x.a.i + 6 := by
        simp only [BitVec.toNat_ofNat]; omega
      xrun hk
      · xend
        exact ConLecheX86.F2.Prove.F7.rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1
          hsaved.2.2.2.2.2 (by first | rfl | exact hdf) hkept (by xabsorb2 hm)
      · xend
        exact ConLecheX86.F2.Prove.F7.rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1
          hsaved.2.2.2.2.2 (by first | rfl | exact hdf) hkept (by xabsorb2 hm)
      ·
        rename_i hg1 hg2 _
        have hkb : limbs v < 2 ^ 32 := by omega
        simp only [hq6] at hg2 ⊢
        have e8 : ∀ a : Nat, a + 6 + 2 = a + 8 := fun a => by omega
        rw [e8 x.a.i, hw4] at hg2 ⊢
        have hrcx : (BitVec.ofNat 64 (limbs v) * 8#64 + 15#64 &&& 18446744073709551600#64) =
            BitVec.ofNat 64 (16 * ((8 * limbs v + 15) / 16)) := by
          apply BitVec.eq_of_toNat_eq
          rw [mask16]
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
          omega
        rw [hrcx] at hg2 ⊢
        have hT := s.regs.rsp.toBitVec.isLt
        have hg1' : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat - 24 := by
          simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, hr24] at hg1; exact hg1
        have hg2' : 16 * ((8 * limbs v + 15) / 16) ≤ s.regs.rsp.toBitVec.toNat - 24 - x.lim.toNat := by
          simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub, BitVec.toNat_ofNat] at hg2
          omega
        refine exit_cut_ex (fun b : {b : List (BitVec 64) // b.length = limbs v} => Cut.limb ⟨σ1, x1, φ1, v, b.1⟩)
          (fun _ => rfl) (fun m0 hm0 => ?_)
        have hsplit := split_buf (lo := x.lo) (r := s.regs.rsp.toBitVec - 24#64) (k := limbs v)
          (c := 16 * ((8 * limbs v + 15) / 16)) (by omega) (by rw [hr24]; unfold cStackSlack at hlim; omega)
        have hm1 := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hsplit))) hm0
        simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hm1
        obtain ⟨buf, hm2⟩ := sat_ex hm1
        refine ⟨buf, ?_, ?_, ?_⟩
        · show LimbPre V n x t _ _
          unfold LimbPre
          dsimp only
          refine ⟨by rw [hsp], ⟨by first | rfl | exact hdf, hkept, hsaved.2.2.2.1, hsaved.2.2.2.2.1,
            hsaved.2.2.2.2.2⟩, hEF, hv, hbig, hb1, hrep1, hG1, hX1, hΦ1, hX1_pk, hspan, hlimbs, ?_, rfl, by simp,
            by simp, ?_, ?_, buf.2, ?_⟩
          · rw [h15]
            apply BitVec.eq_of_toNat_eq
            have hw : Width.W64.bits = 64 := rfl
            simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw]
            have := x.B.isLt
            have hai : x.a.i < 2 ^ 32 := hEF.2.2.2.2.2.2.2.2.2
            omega
          · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
            omega
          · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
            omega
          · simp [limbVal]
        · dsimp only [cuts]
          simp only [KCells, StoreCells2]
          rw [← h15, ← h14]
          rw [hsaved.2.2.1, hsaved.2.1, hsaved.1] at hm2
          xnormt
          xnorm_at hm2
          xsep hm2
        · show 1 + (limbs v - (0#64).toNat) < 2 ^ 64 + 2
          omega
    ·
      rename_i hbt _ hz
      rw [hzx, ← sw_hdr x1.img.us x.a.i] at hbt
      rw [hzx] at hz
      have hsm : v < 2 ^ 64 := by
        have h0 := (bit11 _).1 hbt
        rcases Nat.lt_or_ge v (2 ^ 64) with h | h
        · exact h
        · have h' : 2 ^ 64 ≤ v := h
          rw [← hbit] at h'; omega
      have hw1 := small_word1 hpay1 hv1 hsm
      rw [hw1] at hz
      have hv0 : v = 0 := by
        have := congrArg BitVec.toNat hz
        simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
        omega
      subst hv0
      have hlen4 : x1.hs.length = 4096 := hSl.1
      have hH1 : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x1.hs.length) := by
        rw [h14, hhs1]; exact hacc.2.2.2.1
      have hr70 : RdOK (s.regs.r14.toBitVec + 8472#64) 4 := RdOK.within hH1 (by
        rw [show s.regs.r14.toBitVec + 8472#64 - (s.regs.r14.toBitVec + 8192#64) = 280#64 by bv_omega, hlen4]
        decide)
      rw [ConLecheX86.Prove.Store.words32_cell (s.regs.r14.toBitVec + 8192#64) x1.hs 70 (by omega),
        show s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 (4 * 70) = s.regs.r14.toBitVec + 8472#64 by bv_omega]
      clear hH1
      xrun hk
      xend
      have hz70 := (hSl.2.1 σ1 rfl).1
      refine ret3 V K (x1.hs.getD 70 0#32).toNat σ1 x1 φ1 (w1 := s.regs.r12.toBitVec) (w2 := s.regs.rbp.toBitVec)
        (w3 := s.regs.rbx.toBitVec) hsp h24 rfl (by first | rfl | exact hdf) hsaved hkept
        ⟨m_zero hv hb1 hz70, ⟨?_, hSl.2.2.1⟩, hrep1, hG1, hX1, hΦ1, hX1_pk⟩ ?_
      · show (BitVec.setWidth 64 (x1.hs.getD 70 0#32)).toNat = _
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (x1.hs.getD 70 0#32).isLt; omega)]
      · simp only [KCells, StoreCells2]
        rw [← h15, ← h14, ConLecheX86.Prove.Store.words32_cell (s.regs.r14.toBitVec + 8192#64) x1.hs 70 (by omega),
          show s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 (4 * 70) + 4#64 = s.regs.r14.toBitVec + 8476#64 by
            bv_omega,
          show s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 (4 * 70) = s.regs.r14.toBitVec + 8472#64 by bv_omega,
          show (70 : Nat) + 1 = 71 from rfl]
        xsep hm

set_option maxHeartbeats 4000000 in
theorem r_succ {k : Nat} (hk : XInfixAt code k) (n : Nat) {na : Nat} (hna : na + 32 ≤ cStackSlack)
    (happ : (mkAppK V na).Meets 0 (Kraken.Labels.label! "st_mk_app")) (hS : NatSlotRuns V)
    (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) (g : SG V) :
    (cuts V K n x R ra t).Region ((ConLecheX86.F2.Prove.F7.litMajorC V K n).Outcome 0 x R ra t) (.succ g) := by
  xenter hk
  obtain ⟨hQ, ⟨hdf, hkept, h13, h14, h15⟩, ⟨hS14, hS15, hal, hφn, hφt, hlim, hacc, harea, hge, hi32⟩,
    hrax, hlive, hrep, hG, hX, hΦ, hX_pk, hcont⟩ := hpre
  have hSl := hS x.fe g.σ.store g.x.img g.x.hs hrep.1 hrep.2.2.2.1
  have hhs : g.x.hs = x.x.hs := hG.2.2.2.1
  have hl32 : g.l < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hlive
  have e14 : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS14
  have e15 : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hS15
  have hT := t.regs.rsp.toBitVec.isLt
  have hTs : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hQ]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hlim; omega
  have hlen4 : g.x.hs.length = 4096 := hSl.1
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 32) (by unfold cStackSlack at hlim; omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hQ]; bv_omega] at this
  have hr71 : RdOK (s.regs.r14.toBitVec + 8476#64) 4 := by
    have hH : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * g.x.hs.length) := by
      rw [e14, hhs]; exact hacc.2.2.2.1
    exact RdOK.within hH (by
      rw [show s.regs.r14.toBitVec + 8476#64 - (s.regs.r14.toBitVec + 8192#64) = 284#64 by bv_omega, hlen4]
      decide)
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) (by unfold cStackSlack at hlim; omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec from hQ.symm] at hsr hsw
  simp only [KCells, StoreCells2]
  rw [← e15, ← e14, ConLecheX86.Prove.Store.words32_cell (s.regs.r14.toBitVec + 8192#64) g.x.hs 71 (by omega),
    show s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 (4 * 71) = s.regs.r14.toBitVec + 8476#64 by bv_omega]
  xrun hk
  xcallK2 (ConLecheX86.F2.Prove.F7.rmC.meets_of_le V happ (Nat.le_refl _)) with
    (⟨x.S, x.B, x.fe, g.x, g.σ, g.φ, x.e, x.lo, x.lim, ⟨(x.x.hs.getD 71 0#32).toNat, g.l⟩⟩ : KArgs V HH)
    (frame := FA)
  case hmem =>
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, KCells, StoreCells2]
    rw [← e15, ← e14, ConLecheX86.Prove.Store.words32_cell (s.regs.r14.toBitVec + 8192#64) g.x.hs 71 (by omega),
      show s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 (4 * 71) + 4#64 = s.regs.r14.toBitVec + 8480#64 by
        bv_omega,
      show s.regs.r14.toBitVec + 8192#64 + BitVec.ofNat 64 (4 * 71) = s.regs.r14.toBitVec + 8476#64 by bv_omega,
      show (71 : Nat) + 1 = 72 from rfl]
    xent
  case h14 => exact e14
  case h15 => exact e15
  case hregs =>
    refine ⟨?_, zx32 hrax hl32, ?_, hlive⟩
    · show (BitVec.setWidth 64 (g.x.hs.getD 71 0#32)).toNat = _
      rw [hhs, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (x.x.hs.getD 71 0#32).isLt; omega)]
    · have := hSl.2.2.2; rw [hhs] at this; exact this
  case hrep => exact hrep
  case hn => exact Nat.le_trans hΦ hφt
  case htop => exact Nat.le_trans hΦ hφt
  case hlo => exact hlim
  case hneed => show x.lo.toNat + na + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlim hna; omega
  case hacc => exact hacc.of_geom hG
  case hxacc => trivial
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (by xabsorb2 hm')))
  case hret =>
    intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
    simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
    have ha2 : mkAppHF2 (x.x.hs.getD 71 0#32).toNat g.l g.σ = .ok (v2, σ2) := hm2
    have hG2 : KGeom V x.x x2 := hG.trans hgeo2
    have hX2 : x.σ.store.Ext σ2.store := hX.trans hext2
    have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext2 hX_pk hext2_pk)
    have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hΦ
    xrun hk
    xend
    rw [hQ, show t.regs.rsp.toBitVec - 24#64 + 8#64 = t.regs.rsp.toBitVec - 16#64 by bv_omega,
      show t.regs.rsp.toBitVec - 24#64 + 16#64 = t.regs.rsp.toBitVec - 8#64 by bv_omega,
      show t.regs.rsp.toBitVec - 24#64 + 24#64 = t.regs.rsp.toBitVec by bv_omega] at hm
    exact ret3 V K v2 σ2 x2 φ2 (s := t) (w1 := t.regs.r12.toBitVec) (w2 := t.regs.rbp.toBitVec)
      (w3 := t.regs.rbx.toBitVec) rfl (by unfold cStackSlack at hlim; omega)
      (by show s.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec + 8#64; rw [hQ]; bv_omega)
      (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept
      ⟨hcont v2 σ2 ha2, ⟨hres2.1, hres2.2⟩, hrep2, hG2, hX2, hΦ2, hX2_pk⟩ hm

end Region

end ConLecheX86.F2.Prove.F7.LitMajor
