import ConLecheX86.F2.Prove.F7.LitMajorBig
import ConLecheX86.F2.Prove.F7.M2c.CtorView

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Model.M3c (mkNatLitHF2 mkAppHF2)
open ConLeche (natZeroName natSuccName)
open ConLecheX86.F2.Prove.Store.BigPlace (limb0)
open ConLecheX86.F2.Prove.Store.MkBigNat (InPlace)

namespace ConLecheX86.F2.Prove.F7.LitMajor
open ConLecheX86.F2.Prove.F7.LitMajorModel
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

section Region

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

omit [XHost] in
/-- A word of the predecessor, in the loops' memory. -/
theorem lmem_rd {x : KArgs V HD} {R : SepProp} {ra : Int64} {t : MachineData} {g : LG V} {d sp bp L0 : BitVec 64} {L : List (BitVec 64)} {Fr : SepProp}
    (h : LMem V x R ra t g sp bp = ((L0 ↦₆₄* L) ∗ (d ↦₆₄* g.buf) ∗ Fr)) {j : Nat} (hj : j < g.buf.length) :
    MemRd (Satisfies (LMem V x R ra t g sp bp)) (d + BitVec.ofNat 64 (8 * j)) .W64 (g.buf.getD j 0#64) := by
  have e : d + BitVec.ofNat 64 j * 8#64 = d + BitVec.ofNat 64 (8 * j) := by
    congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  rw [h, ConLecheX86.WordArrays.words_split d g.buf j hj, e]
  refine MemRd.of_pts64 (F := (L0 ↦₆₄* L) ∗ (d ↦₆₄* g.buf.take j) ∗ ((d + BitVec.ofNat 64 (8 * j) + 8#64) ↦₆₄* g.buf.drop (j + 1)) ∗ Fr) ?_
  exact Entails.of_eq (by ac_rfl)

set_option maxHeartbeats 16000000 in
theorem r_done {k : Nat} (hk : XInfixAt code k) (n : Nat) {nn nb : Nat} (hnn : nn + 32 ≤ cStackSlack) (hnb : nb + 32 ≤ cStackSlack)
    (hnat : (mkNatLitK V nn).Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    (hbn : (ConLecheX86.F2.Prove.F7.mkBigNatK V nb).Meets 0 (Kraken.Labels.label! "st_mk_bignat"))
    (hbp : (ConLecheX86.F2.Prove.F7.mkBigNatPlacedK V nb).Meets 0 (Kraken.Labels.label! "st_mk_bignat"))
    (hT : TFree V) (hS : NatSlotRuns V) (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) (g : LG V) :
    (cuts V K n x R ra t).Region ((ConLecheX86.F2.Prove.F7.litMajorC V K n).Outcome 0 x R ra t) (.done g) := by
  xenter hk
  obtain ⟨hLR, hbuf⟩ := hpre
  obtain ⟨⟨hbp0, hbx0, h120⟩, ⟨⟨hdf, hkept, h13, h14, h15⟩, hEF, hv, hbig, hb1, hrep, hG, hX, hΦ, hX_pk, htop, hlimbs⟩, hdx, hd, hbl⟩ := id hLR
  obtain ⟨hS14, hS15, hal, hφn, hφt, hlim, hacc, harea, hge, hi32⟩ := id hEF
  have hok := hrep.1
  obtain ⟨hk2, -⟩ := limbs_big hbig
  have e14 : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS14
  have e15 : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hS15
  have hlen := hok.arena.len
  have h1 := hok.wf2.top_le
  have h2 := hok.wf2.cap_le
  have hit := hok.top
  have hlm : g.x.img.limit = g.x.img.us.length := hok.limit.trans hlen.symm
  have hacc' := hacc.of_geom hG
  have hsl : cStackSlack = 331776 := rfl
  have hT' := t.regs.rsp.toBitVec.isLt
  have hbpn : s.regs.rbp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hbp0]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hk32 : limbs g.v < 2 ^ 32 := by omega
  have hdxn : s.regs.rdx.toBitVec.toNat = limbs g.v := by rw [hdx, BitVec.toNat_ofNat]; omega
  have hdx1 : (s.regs.rdx.toBitVec - 1#64).toNat = limbs g.v - 1 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  obtain ⟨Fr, hFr⟩ := lmem_split V (R := R) (ra := ra) (t := t) hd (by omega) (by omega) (limbs_at hlimbs)
  have h0 : LMem V x R ra t g s.regs.rsp.toBitVec s.regs.rbp.toBitVec = _ := hFr g.buf hbl
  clear hFr
  have eT : s.regs.rsi.toBitVec + BitVec.ofNat 64 (8 * (limbs g.v - 1)) = s.regs.rsi.toBitVec + s.regs.rdx.toBitVec * 8#64 - 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, hdxn]; omega
  have hrT := lmem_rd V h0 (j := limbs g.v - 1) (by omega)
  have hr0 := lmem_rd V h0 (j := 0) (by omega)
  rw [eT] at hrT
  rw [Nat.mul_zero, BitVec.add_zero] at hr0
  have hkT : RdOK (s.regs.rsi.toBitVec + s.regs.rdx.toBitVec * 8#64 - 8#64) 8 := by
    rw [← eT]; exact RdOK.of_wr ((dst_wr hLR).sub _ 8 (by omega))
  have hk0 : RdOK s.regs.rsi.toBitVec 8 := by
    have := RdOK.of_wr ((dst_wr hLR).sub 0 8 (by omega)); simpa using this
  clear h0 eT
  obtain ⟨j, hj⟩ : ∃ j, g.v = j + 1 := ⟨g.v - 1, by omega⟩
  have hvj : x.σ.store.viewE? x.a.i = some (.natLit (j + 1)) := by rw [← hj]; exact hv
  have hSl := hS x.fe g.σ.store g.x.img g.x.hs hrep.1 hrep.2.2.2.1
  have hhs : g.x.hs = x.x.hs := hG.2.2.2.1
  have hs71 : Red.const0F2 natSuccName g.σ = .ok ((x.x.hs.getD 71 0#32).toNat, g.σ) := by
    have := (hSl.2.1 g.σ rfl).2; rw [hhs] at this; exact this
  clear hSl
  obtain ⟨σ', x', φ', v, pl, buf⟩ := g
  dsimp only at *
  cases pl with
  | true =>
    obtain ⟨hd, hroom, hsb⟩ := hd
    dsimp only at hd hroom
    have hroomB : limb0 x'.img + 2 * buf.length ≤ x'.img.us.length := by rw [hbl]; exact hroom
    have hrepP := krep_put hT hrep hroomB
    have hGP := kgeom_put x' hroomB
    have haccP := hacc'.of_geom hGP
    have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsb]; omega
    have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by rw [hsb]; exact hbpn
    have harea2 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
      refine ⟨?_, ?_, WrOK.within harea.2.2 ?_⟩ <;> simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] <;> omega
    simp only [LMem, FM] at hrT hr0 ⊢
    rw [← hsb] at hrT hr0 ⊢
    xrun hk
    ·
      xcallKX2 (ConLecheX86.F2.Prove.F7.rmCX.meets_of_le V hbp (Nat.le_refl _)) with
        (⟨x.S, x.B, x.fe, x'.putAt buf, σ', φ', x.e, x.lo, x.lim, ⟨x.B, s.regs.rsi.toBitVec, buf.take (limbs v)⟩⟩ : KArgs V BNP) (frame := F1)
      case hmem =>
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, bigPlacedSig]
        xent
      case h14 => exact e14
      case h15 => exact e15
      case hregs => exact ⟨rfl, by show (s.regs.rdx.toBitVec).toNat = (buf.take (limbs v)).length; rw [List.length_take]; omega, e15⟩
      case hxi => exact inPlace_putAt hd hlm hroomB (by omega)
      case hrep => exact hrepP
      case hn => exact Nat.le_trans hΦ hφt
      case htop => exact Nat.le_trans hΦ hφt
      case hlo => exact hlim
      case hneed => show x.lo.toNat + nb + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hacc => exact haccP
      case hxacc => trivial
      case harea => exact harea2
      case hal => exact hal0
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (by xabsorb2 hm')))
      case hret =>
        intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, bigPlacedSig]
        have hl2 : ConLecheX86.Model.M3c.mkNatLitHMkF2 (limbVal (buf.take (limbs v))) σ' = .ok (v2, σ2) := hm2
        rw [List.take_of_length_le (Nat.le_of_eq hbl), hbuf, show v - 1 = j by omega] at hl2
        xrun hk
        xcut (.kept ⟨σ2, x2, φ2, v2⟩ v)
        · refine ⟨hbp0, ⟨by first | rfl | exact hdf, hkept, h13, h14, h15⟩, hEF, hres2.1, hres2.2, hrep2, (hG.trans hGP).trans hgeo2, hX.trans hext2, Nat.le_trans hφ2 hΦ,
            ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext2 hX_pk (kpads_put hit hroomB hext2_pk), hbx0, h120, hv, hbig, ?_⟩
          intro r σ' ha
          rw [hj]
          exact ⟨m_succ hvj hb1 hs71 hl2 ha, fun L σ'' hk hp => m_long (L := L) hvj hb1 hs71 hl2 ha hk hp⟩
        · simp only [FrW] at hm
          rw [← hsb]
          xsep hm
    ·
      rename_i h1
      exfalso
      have := congrArg BitVec.toNat h1
      rw [hdxn] at this; simp only [BitVec.toNat_ofNat] at this; omega
    ·
      rename_i htz' h1
      have htz : buf.getD (limbs v - 1) 0#64 = 0#64 := htz'
      xcallKX2 (ConLecheX86.F2.Prove.F7.rmCX.meets_of_le V hbp (Nat.le_refl _)) with
        (⟨x.S, x.B, x.fe, x'.putAt buf, σ', φ', x.e, x.lo, x.lim, ⟨x.B, s.regs.rsi.toBitVec, buf.take (limbs v - 1)⟩⟩ : KArgs V BNP) (frame := F2)
      case hmem =>
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, bigPlacedSig]
        xent
      case h14 => exact e14
      case h15 => exact e15
      case hregs => exact ⟨rfl, by show (s.regs.rdx.toBitVec - 1#64).toNat = (buf.take (limbs v - 1)).length; rw [List.length_take]; omega, e15⟩
      case hxi => exact inPlace_putAt hd hlm hroomB (by omega)
      case hrep => exact hrepP
      case hn => exact Nat.le_trans hΦ hφt
      case htop => exact Nat.le_trans hΦ hφt
      case hlo => exact hlim
      case hneed => show x.lo.toNat + nb + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hacc => exact haccP
      case hxacc => trivial
      case harea => exact harea2
      case hal => exact hal0
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (by xabsorb2 hm')))
      case hret =>
        intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, bigPlacedSig]
        have hl2 : ConLecheX86.Model.M3c.mkNatLitHMkF2 (limbVal (buf.take (limbs v - 1))) σ' = .ok (v2, σ2) := hm2
        rw [limbVal_dropTop (k := limbs v - 1) (by omega) htz, hbuf, show v - 1 = j by omega] at hl2
        xrun hk
        xcut (.kept ⟨σ2, x2, φ2, v2⟩ v)
        · refine ⟨hbp0, ⟨by first | rfl | exact hdf, hkept, h13, h14, h15⟩, hEF, hres2.1, hres2.2, hrep2, (hG.trans hGP).trans hgeo2, hX.trans hext2, Nat.le_trans hφ2 hΦ,
            ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext2 hX_pk (kpads_put hit hroomB hext2_pk), hbx0, h120, hv, hbig, ?_⟩
          intro r σ' ha
          rw [hj]
          exact ⟨m_succ hvj hb1 hs71 hl2 ha, fun L σ'' hk hp => m_long (L := L) hvj hb1 hs71 hl2 ha hk hp⟩
        · simp only [FrW] at hm
          rw [← hsb]
          xsep hm
    ·
      rename_i htz' h1
      have htz : buf.getD (limbs v - 1) 0#64 = 0#64 := htz'
      have hk21 : limbs v = 2 := by
        have := congrArg BitVec.toNat h1
        rw [hdx1, show (1#64).toNat = 1 from rfl] at this; omega
      have htz1 : buf.getD 1 0#64 = 0#64 := by
        have h := htz
        rw [show limbs v - 1 = 1 by omega] at h; exact h
      xcallK2 (ConLecheX86.F2.Prove.F7.rmC.meets_of_le V hnat (Nat.le_refl _)) with
        (⟨x.S, x.B, x.fe, x'.putAt buf, σ', φ', x.e, x.lo, x.lim, ⟨(buf.getD 0 0#64).toNat⟩⟩ : KArgs V N1) (frame := F3)
      case hmem =>
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
        xent
      case h14 => exact e14
      case h15 => exact e15
      case hregs => rfl
      case hrep => exact hrepP
      case hn => exact Nat.le_trans hΦ hφt
      case htop => exact Nat.le_trans hΦ hφt
      case hlo => exact hlim
      case hneed => show x.lo.toNat + nn + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hacc => exact haccP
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
        have hl2 : mkNatLitHF2 (buf.getD 0 0#64).toNat σ' = .ok (v2, σ2) := hm2
        have hv0 : (buf.getD 0 0#64).toNat = j := by
          rw [← limbVal_take1 (by omega), limbVal_dropTop (k := 1) (by omega) htz1, hbuf]; omega
        have hj64 : j < 2 ^ 64 := by rw [← hv0]; exact BitVec.isLt _
        rw [hv0] at hl2
        replace hl2 := mkNatLitHMk_ok hj64 hl2
        xrun hk
        xcut (.kept ⟨σ2, x2, φ2, v2⟩ v)
        · refine ⟨hbp0, ⟨by first | rfl | exact hdf, hkept, h13, h14, h15⟩, hEF, hres2.1, hres2.2, hrep2, (hG.trans hGP).trans hgeo2, hX.trans hext2, Nat.le_trans hφ2 hΦ,
            ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext2 hX_pk (kpads_put hit hroomB hext2_pk), hbx0, h120, hv, hbig, ?_⟩
          intro r σ' ha
          rw [hj]
          exact ⟨m_succ hvj hb1 hs71 hl2 ha, fun L σ'' hk hp => m_long (L := L) hvj hb1 hs71 hl2 ha hk hp⟩
        · simp only [FrW] at hm
          rw [← hsb]
          xsep hm
  | false =>
    obtain ⟨hd, hsb, hls⟩ := hd
    dsimp only at hd hsb hls
    have hBP := s.regs.rbp.toBitVec.isLt
    have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
    have harea2 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
      refine ⟨?_, ?_, WrOK.within harea.2.2 ?_⟩ <;> simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] <;> omega
    have hbc : s.regs.rbp.toBitVec.toNat = (s.regs.rsp.toBitVec + BitVec.ofNat 64 (16 * ((8 * limbs v + 15) / 16))).toNat := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hmb := merge_buf (lo := x.lo) (r := s.regs.rsp.toBitVec) buf hbl (c := 16 * ((8 * limbs v + 15) / 16)) (by omega) (by omega) (by omega)
    have hsplit := words_split_top s.regs.rsp.toBitVec s.regs.rdx.toBitVec buf (by omega) (by omega)
    rw [hdxn] at hsplit
    simp only [LMem] at hrT hr0 ⊢
    xrun hk
    ·
      xcallK2 (ConLecheX86.F2.Prove.F7.rmC.meets_of_le V hbn (Nat.le_refl _)) with
        (⟨x.S, x.B, x.fe, x', σ', φ', x.e, x.lo, x.lim, ⟨s.regs.rsi.toBitVec, buf.take (limbs v)⟩⟩ : KArgs V BNA) (frame := F4)
      case hmem =>
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, bigNatSig]
        rw [hd, List.take_of_length_le (Nat.le_of_eq hbl)]
        xent
      case h14 => exact e14
      case h15 => exact e15
      case hregs => exact ⟨rfl, by show (s.regs.rdx.toBitVec).toNat = (buf.take (limbs v)).length; rw [List.length_take]; omega⟩
      case hrep => exact hrep
      case hn => exact Nat.le_trans hΦ hφt
      case htop => exact Nat.le_trans hΦ hφt
      case hlo => exact hlim
      case hneed => show x.lo.toNat + nb + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hacc => exact hacc'
      case hxacc => 
        show RdOK s.regs.rsi.toBitVec (8 * (buf.take (limbs v)).length)
        rw [List.length_take]
        exact RdOK.of_wr (by simpa using (dst_wr hLR).sub 0 (8 * min (limbs v) buf.length) (by show 0 + 8 * min (limbs v) buf.length ≤ 8 * limbs v; omega))
      case harea => exact harea2
      case hal => exact hal0
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (by xabsorb2 hm')))
      case hret =>
        intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, bigNatSig]
        have hl2 : ConLecheX86.Model.M3c.mkNatLitHMkF2 (limbVal (buf.take (limbs v))) σ' = .ok (v2, σ2) := hm2
        rw [List.take_of_length_le (Nat.le_of_eq hbl), hbuf, show v - 1 = j by omega] at hl2
        xrun hk
        xcut (.kept ⟨σ2, x2, φ2, v2⟩ v)
        · refine ⟨hbp0, ⟨by first | rfl | exact hdf, hkept, h13, h14, h15⟩, hEF, hres2.1, hres2.2, hrep2, hG.trans hgeo2, hX.trans hext2, Nat.le_trans hφ2 hΦ,
            ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext2 hX_pk hext2_pk, hbx0, h120, hv, hbig, ?_⟩
          intro r σ' ha
          rw [hj]
          exact ⟨m_succ hvj hb1 hs71 hl2 ha, fun L σ'' hk hp => m_long (L := L) hvj hb1 hs71 hl2 ha hk hp⟩
        · rw [hbc]
          refine mono_mid hmb ?_
          rw [show (s.regs.rsp.toBitVec ↦₆₄* buf) = (s.regs.rsp.toBitVec ↦₆₄* buf.take (limbs v)) by rw [List.take_of_length_le (Nat.le_of_eq hbl)]]
          simp only [FrW] at hm
          rw [hd] at hm
          xsep hm
    ·
      rename_i h1
      exfalso
      have := congrArg BitVec.toNat h1
      rw [hdxn] at this; simp only [BitVec.toNat_ofNat] at this; omega
    ·
      rename_i htz' h1
      have htz : buf.getD (limbs v - 1) 0#64 = 0#64 := htz'
      xcallK2 (ConLecheX86.F2.Prove.F7.rmC.meets_of_le V hbn (Nat.le_refl _)) with
        (⟨x.S, x.B, x.fe, x', σ', φ', x.e, x.lo, x.lim, ⟨s.regs.rsi.toBitVec, buf.take (limbs v - 1)⟩⟩ : KArgs V BNA) (frame := F5)
      case hmem =>
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, bigNatSig]
        rw [hd, hsplit]
        xent
      case h14 => exact e14
      case h15 => exact e15
      case hregs => exact ⟨rfl, by show (s.regs.rdx.toBitVec - 1#64).toNat = (buf.take (limbs v - 1)).length; rw [List.length_take]; omega⟩
      case hrep => exact hrep
      case hn => exact Nat.le_trans hΦ hφt
      case htop => exact Nat.le_trans hΦ hφt
      case hlo => exact hlim
      case hneed => show x.lo.toNat + nb + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hacc => exact hacc'
      case hxacc => 
        show RdOK s.regs.rsi.toBitVec (8 * (buf.take (limbs v - 1)).length)
        rw [List.length_take]
        exact RdOK.of_wr (by simpa using (dst_wr hLR).sub 0 (8 * min (limbs v - 1) buf.length) (by show 0 + 8 * min (limbs v - 1) buf.length ≤ 8 * limbs v; omega))
      case harea => exact harea2
      case hal => exact hal0
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' h14 h15 hkept (by xabsorb2 hm')))
      case hret =>
        intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, bigNatSig]
        have hl2 : ConLecheX86.Model.M3c.mkNatLitHMkF2 (limbVal (buf.take (limbs v - 1))) σ' = .ok (v2, σ2) := hm2
        rw [limbVal_dropTop (k := limbs v - 1) (by omega) htz, hbuf, show v - 1 = j by omega] at hl2
        xrun hk
        xcut (.kept ⟨σ2, x2, φ2, v2⟩ v)
        · refine ⟨hbp0, ⟨by first | rfl | exact hdf, hkept, h13, h14, h15⟩, hEF, hres2.1, hres2.2, hrep2, hG.trans hgeo2, hX.trans hext2, Nat.le_trans hφ2 hΦ,
            ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext2 hX_pk hext2_pk, hbx0, h120, hv, hbig, ?_⟩
          intro r σ' ha
          rw [hj]
          exact ⟨m_succ hvj hb1 hs71 hl2 ha, fun L σ'' hk hp => m_long (L := L) hvj hb1 hs71 hl2 ha hk hp⟩
        · rw [hbc]
          refine mono_mid hmb ?_
          rw [hsplit]
          simp only [FrW] at hm
          rw [hd] at hm
          xsep hm
    ·
      rename_i htz' h1
      have htz : buf.getD (limbs v - 1) 0#64 = 0#64 := htz'
      have hk21 : limbs v = 2 := by
        have := congrArg BitVec.toNat h1
        rw [hdx1, show (1#64).toNat = 1 from rfl] at this; omega
      have htz1 : buf.getD 1 0#64 = 0#64 := by
        have h := htz
        rw [show limbs v - 1 = 1 by omega] at h; exact h
      xcallK2 (ConLecheX86.F2.Prove.F7.rmC.meets_of_le V hnat (Nat.le_refl _)) with
        (⟨x.S, x.B, x.fe, x', σ', φ', x.e, x.lo, x.lim, ⟨(buf.getD 0 0#64).toNat⟩⟩ : KArgs V N1) (frame := F6)
      case hmem =>
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
        xent
      case h14 => exact e14
      case h15 => exact e15
      case hregs => rfl
      case hrep => exact hrep
      case hn => exact Nat.le_trans hΦ hφt
      case htop => exact Nat.le_trans hΦ hφt
      case hlo => exact hlim
      case hneed => show x.lo.toNat + nn + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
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
        have hl2 : mkNatLitHF2 (buf.getD 0 0#64).toNat σ' = .ok (v2, σ2) := hm2
        have hv0 : (buf.getD 0 0#64).toNat = j := by
          rw [← limbVal_take1 (by omega), limbVal_dropTop (k := 1) (by omega) htz1, hbuf]; omega
        have hj64 : j < 2 ^ 64 := by rw [← hv0]; exact BitVec.isLt _
        rw [hv0] at hl2
        replace hl2 := mkNatLitHMk_ok hj64 hl2
        xrun hk
        xcut (.kept ⟨σ2, x2, φ2, v2⟩ v)
        · refine ⟨hbp0, ⟨by first | rfl | exact hdf, hkept, h13, h14, h15⟩, hEF, hres2.1, hres2.2, hrep2, hG.trans hgeo2, hX.trans hext2, Nat.le_trans hφ2 hΦ,
            ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext2 hX_pk hext2_pk, hbx0, h120, hv, hbig, ?_⟩
          intro r σ' ha
          rw [hj]
          exact ⟨m_succ hvj hb1 hs71 hl2 ha, fun L σ'' hk hp => m_long (L := L) hvj hb1 hs71 hl2 ha hk hp⟩
        · rw [hbc]
          refine mono_mid hmb ?_
          simp only [FrW] at hm
          xsep hm

end Region

end ConLecheX86.F2.Prove.F7.LitMajor
