import ConLecheX86.F2.Prove.F7.LitMajor
import ConLecheX86.F2.Prove.F7.LitMajorCode2
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2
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

section Region

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 4000000 in
theorem r_limb {k : Nat} (hk : XInfixAt code k) (n : Nat) {nn nb : Nat}
    (hnn : nn + 32 ≤ cStackSlack) (hnb : nb + 32 ≤ cStackSlack)
    (hnat : (mkNatLitK V nn).Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    (hbn : (ConLecheX86.F2.Prove.F7.mkBigNatK V nb).Meets 0 (Kraken.Labels.label! "st_mk_bignat"))
    (hS : NatSlotRuns V)
    (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) (g : LG V) :
    (cuts V K n x R ra t).Region ((ConLecheX86.F2.Prove.F7.litMajorC V K n).Outcome 0 x R ra t) (.limb g) := by
  xenter hk
  obtain ⟨hbp, hFR, hEF, hv, hbig, hb1, hrep, hG, hX, hΦ, hX_pk, hspan, hlimbs, hdi, hdx, hsi, hr8, hrspbp, hlimrsp,
    hbl, hinv⟩ := hpre
  replace hbp : s.regs.rbp.toBitVec = t.regs.rsp.toBitVec - 24#64 := hbp
  replace hv : x.σ.store.viewE? x.a.i = some (.natLit g.v) := hv
  replace hbig : 2 ^ 64 ≤ g.v := hbig
  replace hb1 : Red.natLitHF2 x.fe x.σ = .ok (true, g.σ) := hb1
  replace hrep : KRep V x.fe g.x g.σ := hrep
  replace hG : KGeom V x.x g.x := hG
  replace hX : x.σ.store.Ext g.σ.store := hX
  replace hΦ : g.φ ≤ x.φ := hΦ
  replace hspan : @LE.le Nat _ (x.a.i + 10 + 2 * limbs g.v) g.x.img.us.length := hspan
  replace hlimbs : ∀ j, j < limbs g.v →
      u64At g.x.img.us (x.a.i + 10 + 2 * j) = (limbList (limbs g.v) g.v).getD j 0#64 := hlimbs
  replace hdi : s.regs.rdi.toBitVec = x.B + BitVec.ofNat 64 (4 * (x.a.i + 10)) := hdi
  replace hdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 (limbs g.v) := hdx
  replace hsi : s.regs.rsi.toBitVec.toNat ≤ limbs g.v := hsi
  replace hr8 : s.regs.r8.toBitVec.toNat ≤ 1 := hr8
  replace hrspbp : s.regs.rsp.toBitVec.toNat + 16 * ((8 * limbs g.v + 15) / 16) = s.regs.rbp.toBitVec.toNat :=
    hrspbp
  replace hlimrsp : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := hlimrsp
  replace hbl : g.buf.length = limbs g.v := hbl
  replace hinv : limbVal (g.buf.take s.regs.rsi.toBitVec.toNat) + 1 =
      limbVal ((limbList (limbs g.v) g.v).take s.regs.rsi.toBitVec.toNat) +
        s.regs.r8.toBitVec.toNat * 2 ^ (64 * s.regs.rsi.toBitVec.toNat) := hinv
  obtain ⟨hdf, hkept, h13, h14, h15⟩ := id hFR
  obtain ⟨hS14, hS15, hal, hφn, hφt, hlim, hacc, harea, hge, hi32⟩ := id hEF
  replace hi32 : @LT.lt Nat _ x.a.i (2 ^ 32) := hi32
  obtain ⟨hk2, hvk⟩ := limbs_big hbig
  have e14 : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS14
  have e15 : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hS15
  have hT := t.regs.rsp.toBitVec.isLt
  have hP := s.regs.rsp.toBitVec.isLt
  have hBP := s.regs.rbp.toBitVec.isLt
  have hbpn : s.regs.rbp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hbp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hlim; omega
  have hkb : 8 * limbs g.v < 2 ^ 64 := by omega
  have hdxn : s.regs.rdx.toBitVec.toNat = limbs g.v := by rw [hdx, BitVec.toNat_ofNat]; omega
  have hacc' := hacc.of_geom hG
  have hlenB : g.x.img.us.length ≤ 2 ^ 32 := by rw [hrep.1.arena.len]; exact hrep.1.wf2.cap_le
  have hB : WrOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := e15 ▸ hacc'.1.2.1
  have hRd : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := RdOK.of_wr hB
  have hW := harea.2.2
  have hlo := harea.1
  simp only [KCells, StoreCells2]
  rw [← e15, ← e14]
  rcases Nat.lt_or_ge s.regs.rsi.toBitVec.toNat (limbs g.v) with hlt | hge'
  ·
    have hj : @LT.lt Nat _ (x.a.i + 10 + 2 * s.regs.rsi.toBitVec.toNat + 1) g.x.img.us.length := by omega
    have hea : s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (x.a.i + 10 + 2 * s.regs.rsi.toBitVec.toNat)) =
        s.regs.rdi.toBitVec + s.regs.rsi.toBitVec * 8#64 := by
      rw [hdi, e15]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    have hrd : RdOK (s.regs.rdi.toBitVec + s.regs.rsi.toBitVec * 8#64) 8 := by
      rw [← hea]; refine RdOK.within hRd ?_
      rw [show s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (x.a.i + 10 + 2 * s.regs.rsi.toBitVec.toNat)) -
        s.regs.r15.toBitVec = BitVec.ofNat 64 (4 * (x.a.i + 10 + 2 * s.regs.rsi.toBitVec.toNat)) by bv_omega,
        BitVec.toNat_ofNat]
      omega
    have hwr : WrOK (s.regs.rsp.toBitVec + s.regs.rsi.toBitVec * 8#64) 8 := by
      refine WrOK.within hW ?_
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
      omega
    have hbi : s.regs.rsi.toBitVec.toNat < g.buf.length := by omega
    rw [WordsU.words32_pair s.regs.r15.toBitVec g.x.img.us _ hj, hea,
      ConLecheX86.WordArrays.words_splitB s.regs.rsp.toBitVec s.regs.rsi.toBitVec g.buf hbi]
    xrun hk stops ["lit_major_to_ctor__limbs_done"]
    · rename_i heq
      exfalso
      have := congrArg BitVec.toNat heq
      omega
    · have hi1 : (s.regs.rsi.toBitVec + 1#64).toNat = s.regs.rsi.toBitVec.toNat + 1 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hwi : u64At g.x.img.us (x.a.i + 10 + 2 * s.regs.rsi.toBitVec.toNat) =
          (limbList (limbs g.v) g.v).getD s.regs.rsi.toBitVec.toNat 0#64 := hlimbs _ hlt
      have hc1 : ∀ c : Bool, (BitVec.ofNat 64 c.toNat).toNat ≤ 1 := by intro c; cases c <;> decide
      xcut (.limb ⟨g.σ, g.x, g.φ, g.v, g.buf.set s.regs.rsi.toBitVec.toNat
        (u64At g.x.img.us (x.a.i + 10 + 2 * s.regs.rsi.toBitVec.toNat) - s.regs.r8.toBitVec)⟩)
      · show LimbPre V n x t _ _
        unfold LimbPre
        dsimp only
        refine ⟨hbp, ⟨by first | rfl | exact hdf, hkept, h13, h14, h15⟩, hEF, hv, hbig, hb1, hrep, hG, hX, hΦ, hX_pk, hspan,
          hlimbs, hdi, hdx, by rw [hi1]; omega, hc1 _, hrspbp, hlimrsp, by rw [List.length_set]; exact hbl, ?_⟩
        rw [hi1, take_set_succ _ hbi, hwi]
        have h := inv_step' (L := limbList (limbs g.v) g.v) (done := g.buf.take s.regs.rsi.toBitVec.toNat)
          (by rw [limbList_length]; exact hlt) (by rw [List.length_take]; omega) hr8 hinv
        rw [h, ult_bit]
      · simp only [KCells, StoreCells2]
        rw [← e15, ← e14, WordsU.words32_pair s.regs.r15.toBitVec g.x.img.us _ hj, hea,
          words_set_split s.regs.rsp.toBitVec s.regs.rsi.toBitVec g.buf hbi]
        xsep hm
      all_goals (rw [hi1]; omega)
  ·
    have hsk : s.regs.rsi.toBitVec.toNat = limbs g.v := by omega
    have hsd : s.regs.rsi.toBitVec = s.regs.rdx.toBitVec := by apply BitVec.eq_of_toNat_eq; omega
    have hbuf : limbVal g.buf = g.v - 1 := by
      have h := hinv
      rw [hsk, List.take_of_length_le (show g.buf.length ≤ limbs g.v by omega)] at h
      exact inv_end (by rw [limbList_length]; exact hbl) (limbList_big hbig) (by omega)
        (by rw [limbList_length]; exact h) hr8
    obtain ⟨j, hj⟩ : ∃ j, g.v = j + 1 := ⟨g.v - 1, by omega⟩
    have hvj : x.σ.store.viewE? x.a.i = some (.natLit (j + 1)) := by rw [← hj]; exact hv
    have hSl := hS x.fe g.σ.store g.x.img g.x.hs hrep.1 hrep.2.2.2.1
    have hhs : g.x.hs = x.x.hs := hG.2.2.2.1
    have hs71 : Red.const0F2 natSuccName g.σ = .ok ((x.x.hs.getD 71 0#32).toNat, g.σ) := by
      have := (hSl.2.1 g.σ rfl).2; rw [hhs] at this; exact this
    have hd1 : 1 ≤ s.regs.rdx.toBitVec.toNat := by omega
    have hdl : s.regs.rdx.toBitVec.toNat ≤ g.buf.length := by omega
    have hrt : RdOK (s.regs.rsp.toBitVec + s.regs.rdx.toBitVec * 8#64 - 8#64) 8 := by
      refine RdOK.within_wr hW ?_
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
      omega
    have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
    have harea2 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
      refine ⟨?_, ?_, WrOK.within hW ?_⟩ <;> simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] <;>
        unfold cStackSlack at hlim <;> omega
    have hbc : s.regs.rbp.toBitVec.toNat =
        (s.regs.rsp.toBitVec + BitVec.ofNat 64 (16 * ((8 * limbs g.v + 15) / 16))).toNat := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hmb := merge_buf (lo := x.lo) (r := s.regs.rsp.toBitVec) g.buf hbl
      (c := 16 * ((8 * limbs g.v + 15) / 16)) (by omega) (by omega) (by unfold cStackSlack at hlim; omega)
    rw [words_split_top s.regs.rsp.toBitVec s.regs.rdx.toBitVec g.buf hd1 hdl]
    by_cases htop : g.buf.getD (s.regs.rdx.toBitVec.toNat - 1) 0#64 = 0#64
    · rcases Nat.lt_or_ge 2 (limbs g.v) with h3 | h2'
      ·
        have hne1 : s.regs.rdx.toBitVec - 1#64 ≠ 1#64 := by
          intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this; omega
        xrun hk
        xcallK2 (ConLecheX86.F2.Prove.F7.rmC.meets_of_le V hbn (Nat.le_refl _)) with
          (⟨x.S, x.B, x.fe, g.x, g.σ, g.φ, x.e, x.lo, x.lim,
            ⟨s.regs.rsp.toBitVec, g.buf.take (s.regs.rdx.toBitVec.toNat - 1)⟩⟩ : KArgs V BNA) (frame := FB2)
        case hmem =>
          simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, KCells, StoreCells2, bigNatSig]
          rw [← e15, ← e14]
          xent
        case h14 => exact e14
        case h15 => exact e15
        case hregs =>
          refine ⟨rfl, ?_⟩
          show (s.regs.rdx.toBitVec - 1#64).toNat = (g.buf.take (s.regs.rdx.toBitVec.toNat - 1)).length
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, List.length_take]; omega
        case hrep => exact hrep
        case hn => exact Nat.le_trans hΦ hφt
        case htop => exact Nat.le_trans hΦ hφt
        case hlo => exact hlim
        case hneed => show x.lo.toNat + nb + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlim hnb; omega
        case hacc => exact hacc'
        case hxacc =>
          show RdOK s.regs.rsp.toBitVec (8 * (g.buf.take (s.regs.rdx.toBitVec.toNat - 1)).length)
          refine RdOK.within_wr hW ?_
          simp only [BitVec.toNat_sub, List.length_take]; unfold cStackSlack at hlim; omega
        case harea => exact harea2
        case hal => exact hal0
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (by xabsorb2 hm')))
        case hret =>
          intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
          simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, bigNatSig]
          have hl2 : ConLecheX86.Model.M3c.mkNatLitHMkF2 (limbVal (g.buf.take (s.regs.rdx.toBitVec.toNat - 1))) g.σ =
            .ok (v2, σ2) := hm2
          rw [limbVal_dropTop (k := s.regs.rdx.toBitVec.toNat - 1) (by omega) htop, hbuf,
            show g.v - 1 = j by omega] at hl2
          xrun hk
          xcut (.succ ⟨σ2, x2, φ2, v2⟩)
          · refine ⟨hbp, ⟨by first | rfl | exact hdf, hkept, h13, h14, h15⟩, hEF, hres2.1, hres2.2, hrep2,
              hG.trans hgeo2, hX.trans hext2, Nat.le_trans hφ2 hΦ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext2 hX_pk hext2_pk), ?_⟩
            intro r σ' ha; exact m_succ hvj hb1 hs71 hl2 ha
          · rw [hbc]
            refine mono_mid hmb ?_
            rw [words_split_top s.regs.rsp.toBitVec s.regs.rdx.toBitVec g.buf hd1 hdl]
            xsep hm
          all_goals omega
      ·
        have heq1 : s.regs.rdx.toBitVec - 1#64 = 1#64 := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        have hr0 : RdOK s.regs.rsp.toBitVec 8 := RdOK.within_wr hW (by
          simp only [BitVec.toNat_sub]; unfold cStackSlack at hlim; omega)
        have e1 : s.regs.rdx.toBitVec.toNat - 1 = 1 := by omega
        rw [e1] at htop ⊢
        rw [take1_cells _ _ (by omega)]
        xrun hk
        xcallK2 (ConLecheX86.F2.Prove.F7.rmC.meets_of_le V hnat (Nat.le_refl _)) with
          (⟨x.S, x.B, x.fe, g.x, g.σ, g.φ, x.e, x.lo, x.lim, ⟨(g.buf.getD 0 0#64).toNat⟩⟩ : KArgs V N1)
          (frame := FN2)
        case hmem =>
          simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, KCells, StoreCells2]
          rw [← e15, ← e14]
          xent
        case h14 => exact e14
        case h15 => exact e15
        case hregs => rfl
        case hrep => exact hrep
        case hn => exact Nat.le_trans hΦ hφt
        case htop => exact Nat.le_trans hΦ hφt
        case hlo => exact hlim
        case hneed => show x.lo.toNat + nn + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlim hnn; omega
        case hacc => exact hacc'
        case hxacc => trivial
        case harea => exact harea2
        case hal => exact hal0
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (by xabsorb2 hm')))
        case hret =>
          intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
          simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
          have hl2 : mkNatLitHF2 (g.buf.getD 0 0#64).toNat g.σ = .ok (v2, σ2) := hm2
          have hv0 : (g.buf.getD 0 0#64).toNat = j := by
            rw [← limbVal_take1 (by omega), limbVal_dropTop (k := 1) (by omega) htop, hbuf]; omega
          have hj64 : j < 2 ^ 64 := by rw [← hv0]; exact BitVec.isLt _
          rw [hv0] at hl2
          replace hl2 := mkNatLitHMk_ok hj64 hl2
          xrun hk
          xcut (.succ ⟨σ2, x2, φ2, v2⟩)
          · refine ⟨hbp, ⟨by first | rfl | exact hdf, hkept, h13, h14, h15⟩, hEF, hres2.1, hres2.2, hrep2,
              hG.trans hgeo2, hX.trans hext2, Nat.le_trans hφ2 hΦ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext2 hX_pk hext2_pk), ?_⟩
            intro r σ' ha; exact m_succ hvj hb1 hs71 hl2 ha
          · rw [hbc]
            refine mono_mid hmb ?_
            rw [words_split_top s.regs.rsp.toBitVec s.regs.rdx.toBitVec g.buf hd1 hdl, e1, take1_cells _ _ (by omega)]
            xsep hm
          all_goals omega
    ·
      have hne1 : s.regs.rdx.toBitVec ≠ 1#64 := by
        intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
      xrun hk
      xcallK2 (ConLecheX86.F2.Prove.F7.rmC.meets_of_le V hbn (Nat.le_refl _)) with
        (⟨x.S, x.B, x.fe, g.x, g.σ, g.φ, x.e, x.lo, x.lim, ⟨s.regs.rsp.toBitVec, g.buf⟩⟩ : KArgs V BNA)
        (frame := FB1)
      case hmem =>
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, KCells, StoreCells2, bigNatSig]
        rw [← e15, ← e14, words_split_top s.regs.rsp.toBitVec s.regs.rdx.toBitVec g.buf hd1 hdl]
        xent
      case h14 => exact e14
      case h15 => exact e15
      case hregs => exact ⟨rfl, by show s.regs.rdx.toBitVec.toNat = g.buf.length; omega⟩
      case hrep => exact hrep
      case hn => exact Nat.le_trans hΦ hφt
      case htop => exact Nat.le_trans hΦ hφt
      case hlo => exact hlim
      case hneed => show x.lo.toNat + nb + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlim hnb; omega
      case hacc => exact hacc'
      case hxacc =>
        show RdOK s.regs.rsp.toBitVec (8 * g.buf.length)
        refine RdOK.within_wr hW ?_
        simp only [BitVec.toNat_sub]; unfold cStackSlack at hlim; omega
      case harea => exact harea2
      case hal => exact hal0
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (by xabsorb2 hm')))
      case hret =>
        intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, bigNatSig]
        have hl2 : ConLecheX86.Model.M3c.mkNatLitHMkF2 (limbVal g.buf) g.σ = .ok (v2, σ2) := hm2
        rw [hbuf, show g.v - 1 = j by omega] at hl2
        xrun hk
        xcut (.succ ⟨σ2, x2, φ2, v2⟩)
        · refine ⟨hbp, ⟨by first | rfl | exact hdf, hkept, h13, h14, h15⟩, hEF, hres2.1, hres2.2, hrep2,
            hG.trans hgeo2, hX.trans hext2, Nat.le_trans hφ2 hΦ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext2 hX_pk hext2_pk), ?_⟩
          intro r σ' ha; exact m_succ hvj hb1 hs71 hl2 ha
        · rw [hbc]
          refine mono_mid hmb ?_
          xsep hm
        all_goals omega

end Region

end ConLecheX86.F2.Prove.F7.LitMajor
