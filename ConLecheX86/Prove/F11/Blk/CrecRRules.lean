import ConLecheX86.Prove.F11.Blk.CrecCuts
import ConLecheX86.Prove.F11.Blk.CrecRRecFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open X86WP.Loop
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.Store (pack fld)
open ConLecheX86.Prove.F11.G2
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecOK ListAt listWords crecSize c5Of kindOf tableAt
  tableWords AgreeBelow)
open ConLecheX86.Prove.Env.Halves (halves join32)
open ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11.Blk.CrecMakeCode

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace ConLecheX86.Prove.F11.Blk.CrecAny

variable [XHost]

attribute [local xside] RRec.MemWr.w32s_ix0_64 RRec.MemWr.w32s_ix_64 RRec.MemWr.w32s_hd_64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The region of the cut `rules`. -/
theorem r_rules {k : Nat} (hk : XInfixAt code k) (x : CmE) (ar : Bool) (g : CmG) (Rf : SepProp) (ra : Int64)
    (t : MachineData) : (cuts x ar g Rf ra t).Region (Out x ar Rf ra t) .rules := by
  xenter hk
  obtain ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hk6, hn0, hr9, hcx, hr8, hdx2, hdx, hdi⟩ := hpre
  have hsrc := hfx.2.2.1
  have hrw := (hsrc.2.2.2.2.2 hk6).1 hn0
  have hO := RRec.outA_len_rec x ar g hk6 hsrc.2.2.2.1 (fun hF => ⟨((hsrc.2.2.2.2.2 hk6).2 hF).2.1,
    ((hsrc.2.2.2.2.2 hk6).2 hF).2.2⟩)
  have hOF := RRec.outA_le x ar g hO hfit
  have hnf := RRec.outA_nF_le x ar g hk6
  have hnf2 : nL g + 4 * nRul x ≤ (outA x ar g).length := hnf
  obtain ⟨i, hi⟩ : ∃ i, s.regs.rdx.toBitVec.toNat = 2 * i := ⟨s.regs.rdx.toBitVec.toNat / 2, by omega⟩
  have hin : i < nRul x := by omega
  have hlen := RRec.restA_len x ar g (nL g) (2 * s.regs.rdx.toBitVec.toNat) (by omega) hOF
  have hw9 : WrOK s.regs.r9.toBitVec (4 * ((frA x ar).length - nL g)) := by
    have := hwT.sub (4 * nL g) (4 * ((frA x ar).length - nL g)) (by omega)
    rwa [hax, ← hr9] at this
  have hb2 : nL g + 4 * nRul x ≤ (frA x ar).length := by omega
  have h1 : RdFrom x.src (s.regs.rcx.toBitVec + s.regs.rdx.toBitVec * 8#64) .W64
      (g.rw.getD s.regs.rdx.toBitVec.toNat 0#64) := by
    have := (hrw.1 s.regs.rdx.toBitVec.toNat (by omega)).1
    rwa [show s.regs.rcx.toBitVec + s.regs.rdx.toBitVec * 8#64 =
      dwW x 4 + BitVec.ofNat 64 (8 * s.regs.rdx.toBitVec.toNat) by
        rw [hcx]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        omega]
  have h1' := h1.2
  have h2 : RdFrom x.src (s.regs.rcx.toBitVec + s.regs.rdx.toBitVec * 8#64 + 8#64) .W32
      ((g.rw.getD (s.regs.rdx.toBitVec.toNat + 1) 0#64).setWidth 32) := by
    have := (hrw.1 (s.regs.rdx.toBitVec.toNat + 1) (by omega)).2.1
    rwa [show s.regs.rcx.toBitVec + s.regs.rdx.toBitVec * 8#64 + 8#64 =
      dwW x 4 + BitVec.ofNat 64 (8 * (s.regs.rdx.toBitVec.toNat + 1)) by
        rw [hcx]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        omega]
  have h2' := h2.2
  have hnr : nRul x < 2 ^ 32 := by unfold nRul; exact Nat.mod_lt _ (by decide)
  have hd2 : (s.regs.rdx.toBitVec + 2#64).toNat = s.regs.rdx.toBitVec.toNat + 2 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hc := RRec.rules_c g (nRul x) (fireOff x g (oA x ar)) i hin
  have hv0 : (outA x ar g).getD (nL g + 2 * s.regs.rdx.toBitVec.toNat) 0#32 =
      BitVec.extractLsb' 0 32 (g.rw.getD s.regs.rdx.toBitVec.toNat 0#64) := by
    rw [show 2 * s.regs.rdx.toBitVec.toNat = 4 * i by omega, RRec.outA_rul x ar g hk6 _ (by omega), hc.1, hi]
  have hv1 : (outA x ar g).getD (nL g + (2 * s.regs.rdx.toBitVec.toNat + 1)) 0#32 =
      BitVec.extractLsb' 32 32 (g.rw.getD s.regs.rdx.toBitVec.toNat 0#64) := by
    rw [show 2 * s.regs.rdx.toBitVec.toNat + 1 = 4 * i + 1 by omega, RRec.outA_rul x ar g hk6 _ (by omega), hc.2.1,
      hi]
  have hv2 : (outA x ar g).getD (nL g + (2 * s.regs.rdx.toBitVec.toNat + 2)) 0#32 =
      BitVec.extractLsb' 0 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (g.rw.getD (s.regs.rdx.toBitVec.toNat + 1) 0#64)) |||
        s.regs.rdi.toBitVec) := by
    rw [hdi, RRec.rule_w2, show 2 * s.regs.rdx.toBitVec.toNat + 2 = 4 * i + 2 by omega,
      RRec.outA_rul x ar g hk6 _ (by omega), hc.2.2.1, hi]
  have hv3 : (outA x ar g).getD (nL g + (2 * s.regs.rdx.toBitVec.toNat + 2 + 1)) 0#32 =
      BitVec.extractLsb' 32 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (g.rw.getD (s.regs.rdx.toBitVec.toNat + 1) 0#64)) |||
        s.regs.rdi.toBitVec) := by
    rw [hdi, RRec.rule_w2, show 2 * s.regs.rdx.toBitVec.toNat + 2 + 1 = 4 * i + 3 by omega,
      RRec.outA_rul x ar g hk6 _ (by omega), hc.2.2.2, hi]
  have hs0 := RRec.restA_set x ar g (nL g) (2 * s.regs.rdx.toBitVec.toNat) _ (by omega) hOF hv0
  have hs1 := RRec.restA_set x ar g (nL g) (2 * s.regs.rdx.toBitVec.toNat + 1) _ (by omega) hOF hv1
  have hs2 := RRec.restA_set x ar g (nL g) (2 * s.regs.rdx.toBitVec.toNat + 2) _ (by omega) hOF hv2
  have hs3 := RRec.restA_set x ar g (nL g) (2 * s.regs.rdx.toBitVec.toNat + 2 + 1) _ (by omega) hOF hv3
  rw [show 2 * s.regs.rdx.toBitVec.toNat + 1 + 1 = 2 * s.regs.rdx.toBitVec.toNat + 2 by omega] at hs1
  simp only [frameM, areaM] at hmem ⊢
  have F := fun (_ : Unit) => And.intro hb <| And.intro hfx <| And.intro hfit <| And.intro hax <| And.intro h10 <|
    And.intro hwH <| And.intro hwT <| And.intro h14 <| And.intro hk6 <| And.intro hn0 <| And.intro hr9 <|
    And.intro hcx <| And.intro hr8 <| And.intro hdx2 <| And.intro hdx <| And.intro hdi <| And.intro hs0 <|
    And.intro hs1 <| And.intro hs2 <| And.intro hs3 <| And.intro hd2 <| And.intro hnr <| And.intro hnf2 hlen
  have G := And.intro hlen <| And.intro hb2 <| And.intro hi hin
  clear hb hfx hfit hax h10 hwH hwT h14 hk6 hn0 hr9 hcx hr8 hdx2 hdx hdi hs0 hs1 hs2 hs3 hd2 hnr hnf2 hlen hsrc hrw
    hO hOF hnf hb2 hi hin hc hv0 hv1 hv2 hv3
  xrun hk
  ·
    obtain ⟨hb, hfx, hfit, hax, h10, hwH, hwT, h14, hk6, hn0, hr9, hcx, hr8, hdx2, hdx, hdi, hs0, hs1, hs2, hs3,
      hd2, hnr, hnf2, hlen⟩ := F ()
    have hne : s.regs.rdx.toBitVec.toNat + 2 ≠ 2 * nRul x := by
      intro h
      have e : s.regs.rdx.toBitVec + 2#64 = s.regs.r8.toBitVec := BitVec.eq_of_toNat_eq (by rw [hd2, hr8]; exact h)
      have h' := (show (s.regs.rdx.toBitVec + 2#64 == s.regs.r8.toBitVec) = false by assumption)
      rw [e] at h'; exact absurd h' (by simp)
    xcut .rules
    · exact ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hk6, hn0, hr9, hcx, hr8,
        by show (s.regs.rdx.toBitVec + 2#64).toNat % 2 = 0; omega,
        by show (s.regs.rdx.toBitVec + 2#64).toNat < 2 * nRul x; omega, hdi⟩
    · rw [hs0, hs1, hs2, hs3] at hm
      simp only [frameM, areaM]
      rw [hd2, show 2 * (s.regs.rdx.toBitVec.toNat + 2) = 2 * s.regs.rdx.toBitVec.toNat + 2 + 1 + 1 by omega]
      rw [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
      xsep hm
    · simp only [mu, rank]
      omega
  ·
    obtain ⟨hb, hfx, hfit, hax, h10, hwH, hwT, h14, hk6, hn0, hr9, hcx, hr8, hdx2, hdx, hdi, hs0, hs1, hs2, hs3,
      hd2, hnr, hnf2, hlen⟩ := F ()
    have hl : s.regs.rdx.toBitVec.toNat + 2 = 2 * nRul x := by
      have := congrArg BitVec.toNat (show s.regs.rdx.toBitVec + 2#64 = s.regs.r8.toBitVec by assumption)
      rw [hd2, hr8] at this; exact this
    xcut .rulese
    · exact ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hk6, hr9,
        by show (s.regs.rdx.toBitVec + 2#64).toNat = 2 * nRul x; omega⟩
    · rw [hs0, hs1, hs2, hs3, show 2 * s.regs.rdx.toBitVec.toNat + 2 + 1 + 1 = 4 * nRul x by omega] at hm
      simp only [frameM, areaM]
      rw [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
      xsep hm
    · simp only [mu, rank, nF]
      omega

open ConLecheX86.Prove.Env.InstallCv (rdx_next rdx_last bit_odd bit_even) in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The region of the cut `rulese`. -/
theorem r_rulese {k : Nat} (hk : XInfixAt code k) (x : CmE) (ar : Bool) (g : CmG) (Rf : SepProp) (ra : Int64)
    (t : MachineData) : (cuts x ar g Rf ra t).Region (Out x ar Rf ra t) .rulese := by
  xenter hk
  obtain ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hk6, hr9, hdx⟩ := hpre
  have hsrc := hfx.2.2.1
  have hsi : s.regs.rsi.toBitVec = x.D := by rw [hb.2.2.2.2.2.2.1]; exact hfx.1.2.2.1
  have hd6 : RdFrom x.src (s.regs.rsi.toBitVec + 48#64) .W64 (dwW x 6) := by
    have := (hsrc.1 6 (by rw [hsrc.2.1]; omega)).1
    rw [hsi]; exact this
  have hd6' := hd6.2
  simp only [frameM, areaM] at hmem ⊢
  have hO := RRec.outA_len_rec x ar g hk6 hsrc.2.2.2.1 (fun hF => ⟨((hsrc.2.2.2.2.2 hk6).2 hF).2.1,
    ((hsrc.2.2.2.2.2 hk6).2 hF).2.2⟩)
  have hOF := RRec.outA_le x ar g hO hfit
  have hr9a : s.regs.r9.toBitVec = s.regs.rax.toBitVec + 48#64 + BitVec.ofNat 64 (4 * nL g) := by rw [hax]; exact hr9
  have hr9n : s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 8#64 = s.regs.r9.toBitVec + BitVec.ofNat 64 (4 * (4 * nRul x)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  cases hF : hasFire x
  ·
    have hOn := RRec.outA_len_nofire x ar g hk6 hF
    xrun hk
    all_goals first
      | (exfalso; have := RRec.fire_of_ne (by assumption); rw [hF] at this; exact Bool.false_ne_true this)
      | skip
    · xend
      obtain ⟨hsp, hsaved, hdf, hkept, hal, hstk, hsi', hrS⟩ := hb
      refine ret_out (b := nF x g) (j := 0) hfx hfit (by omega)
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hax ?_ hsi' ?_
      · show s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 8#64 = _
        rw [hr9n, hr9, BitVec.add_assoc _ (BitVec.ofNat 64 (4 * nL g)), BitVec.ofNat_add_ofNat]
        congr 2; simp only [nF]; omega
      · rw [hsp] at hm
        rw [show nF x g = nL g + 4 * nRul x from rfl, ← areaM_next x ar g (hFin x ar g) (nL g) (4 * nRul x) s _
          hfit (by simp only [nF] at hOn; omega) ?_ hr9a ?_]
        · simp only [areaM]
          xsep hm
        · rfl
        · show s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 8#64 = _
          exact hr9n
    · exact hb.2.2.2.2.2.2.2
  ·
    have hfw := (hsrc.2.2.2.2.2 hk6).2 hF
    have hOf := RRec.outA_len_fire x ar g hk6 hF
    have hFl := RRec.fireOut_len g hfw.2.1 hfw.2.2
    have hnf : nF x g + 2 + nLev g ≤ (outA x ar g).length := by simp only [rnd2] at hFl; omega
    have hfw0 : 0 < g.fw.length := by omega
    have h0 : RdFrom x.src (dwW x 6) .W64 (g.fw.getD 0 0#64) := by
      have := (hfw.1 0 hfw0).1; simp only [Nat.mul_zero, BitVec.add_zero] at this; exact this
    have h0' := h0.2
    have h4 : RdFrom x.src (dwW x 6 + 4#64) .W32 (((g.fw.getD 0 0#64) >>> 32).setWidth 32) := by
      have := (hfw.1 0 hfw0).2.2.1; simp only [Nat.mul_zero, Nat.zero_add] at this; exact this
    have h4' := h4.2
    have hnf2 : nL g + 4 * nRul x + 2 + nLev g ≤ (outA x ar g).length := hnf
    have hlen := RRec.restA_len x ar g (nL g) (4 * nRul x) (by omega) hOF
    have hr9f : s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 8#64 = topA x ar + 48#64 + BitVec.ofNat 64 (4 * nF x g) := by
      rw [hr9n, hr9, BitVec.add_assoc _ (BitVec.ofNat 64 (4 * nL g)), BitVec.ofNat_add_ofNat]
      congr 2; simp only [nF]; omega
    have hw9 : WrOK s.regs.r9.toBitVec (4 * ((frA x ar).length - nL g)) := by
      have := hwT.sub (4 * nL g) (4 * ((frA x ar).length - nL g)) (by omega)
      rwa [hax, ← hr9] at this
    have hb2 : nL g + 4 * nRul x + 2 ≤ (frA x ar).length := by omega
    have hnl : (BitVec.setWidth 32 (g.fw.getD 0 0#64 >>> 32)).toNat = nLev g := by
      have := (halves_getD g.fw 0 hfw0).2
      simp only [Nat.mul_zero, Nat.zero_add] at this
      unfold nLev; rw [this]
    have hr8 : (BitVec.setWidth 64 (BitVec.setWidth 32 (g.fw.getD 0 0#64 >>> 32))).toNat = nLev g := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hnl]
    have hv0 : (outA x ar g).getD (nL g + 4 * nRul x) 0#32 = BitVec.extractLsb' 0 32 (g.fw.getD 0 0#64) := by
      have := RRec.outA_nF x ar g hk6 hF 0
      rw [Nat.add_zero] at this
      exact this.trans (RRec.fire_w0 g).1
    have hv1 : (outA x ar g).getD (nL g + (4 * nRul x + 1)) 0#32 = BitVec.extractLsb' 32 32 (g.fw.getD 0 0#64) := by
      have := RRec.outA_nF x ar g hk6 hF 1
      rw [show nF x g + 1 = nL g + (4 * nRul x + 1) by simp only [nF]; omega] at this
      exact this.trans (RRec.fire_w0 g).2
    have hs1 := RRec.restA_set x ar g (nL g) (4 * nRul x) _ (by omega) hOF hv0
    have hs2 := RRec.restA_set x ar g (nL g) (4 * nRul x + 1) _ (by omega) hOF hv1
    rw [show 4 * nRul x + 1 + 1 = 4 * nRul x + 2 by omega] at hs2
    have nz : dwW x 6 ≠ 0#64 := fun h => by
      have := RRec.nofire_of_eq h; rw [hF] at this; exact Bool.false_ne_true this.symm
    have F := fun (_ : Unit) => And.intro hb <| And.intro hfx <| And.intro hfit <| And.intro hax <| And.intro h10 <|
      And.intro hwH <| And.intro hwT <| And.intro h14 <| And.intro hk6 <| And.intro hF <| And.intro hr9f <|
      And.intro hdx <| And.intro hs1 <| And.intro hs2 <| And.intro hr9n <| And.intro hr9a <| And.intro hr8 <|
      And.intro hnf <| And.intro hnf2 <| And.intro hb2 <| And.intro hr9 <| And.intro hOf <| And.intro hFl hlen
    have G := And.intro hlen <| And.intro hdx hb2
    clear hb hfx hfit hax h10 hwH hwT h14 hk6 hF hr9f hdx hs1 hs2 hr9n hr9a hr8 hnf hnf2 hb2 hr9 hOf hFl hlen hsrc
      hsi hO hOF hfw hfw0 hnl hv0 hv1
    xrun hk
    ·
      obtain ⟨hb, hfx, hfit, hax, h10, hwH, hwT, h14, hk6, hF, hr9f, hdx, hs1, hs2, hr9n, hr9a, hr8, hnf, hnf2, hb2,
        hr9, hOf, hFl, hlen⟩ := F ()
      have hz : nLev g = 0 := by
        have h := congrArg BitVec.toNat (show BitVec.setWidth 64 (BitVec.setWidth 32 (g.fw.getD 0 0#64 >>> 32)) = 0#64
          by assumption)
        rw [hr8] at h; exact h
      xcut .lve
      · exact ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hk6, hF, rfl, hr9f, by rw [hz]⟩
      · rw [hdx, show 2 * (2 * nRul x) = 4 * nRul x by omega, show 4 * nRul x + 1 = 4 * nRul x + 1 from rfl, hs1, hs2]
          at hm
        simp only [frameM, areaM]
        rw [hz, hr9n, show nF x g = nL g + 4 * nRul x from rfl,
          ← RRec.shift_mem x ar g _ _ (nL g) (4 * nRul x) 2 _ hr9a (by omega)]
        rw [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
        xsep hm
      · simp only [mu, rank]
        omega
    ·
      obtain ⟨hb, hfx, hfit, hax, h10, hwH, hwT, h14, hk6, hF, hr9f, hdx, hs1, hs2, hr9n, hr9a, hr8, hnf, hnf2, hb2,
        hr9, hOf, hFl, hlen⟩ := F ()
      have hz : nLev g ≠ 0 := by
        intro h0
        have h := (show (BitVec.setWidth 64 (BitVec.setWidth 32 (g.fw.getD 0 0#64 >>> 32)) == 0#64) = false
          by assumption)
        have e : BitVec.setWidth 64 (BitVec.setWidth 32 (g.fw.getD 0 0#64 >>> 32)) = 0#64 :=
          BitVec.eq_of_toNat_eq (by rw [hr8, h0]; rfl)
        rw [e] at h; exact absurd h (by decide)
      xcut .lv
      · exact ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hk6, hF, rfl, hr9f, hr8, by first | omega | exact Nat.pos_of_ne_zero hz⟩
      · rw [hdx, show 2 * (2 * nRul x) = 4 * nRul x by omega, hs1, hs2] at hm
        simp only [frameM, areaM]
        rw [hr9n, show nF x g = nL g + 4 * nRul x from rfl,
          ← RRec.shift_mem x ar g _ _ (nL g) (4 * nRul x) 2 _ hr9a (by omega)]
        rw [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
        xsep hm
      · simp only [mu, rank]
        omega

open ConLecheX86.Prove.Env.InstallCv (rdx_next rdx_last bit_odd bit_even) in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The region of the cut `lv`. -/
theorem r_lv {k : Nat} (hk : XInfixAt code k) (x : CmE) (ar : Bool) (g : CmG) (Rf : SepProp) (ra : Int64)
    (t : MachineData) : (cuts x ar g Rf ra t).Region (Out x ar Rf ra t) .lv := by
  xenter hk
  obtain ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hk6, hf, hcx, hr9, hr8, hdx⟩ := hpre
  have hsrc := hfx.2.2.1
  have hfw := (hsrc.2.2.2.2.2 hk6).2 hf
  have hO := RRec.outA_len_rec x ar g hk6 hsrc.2.2.2.1 (fun _ => ⟨hfw.2.1, hfw.2.2⟩)
  have hOF := RRec.outA_le x ar g hO hfit
  have hOf := RRec.outA_len_fire x ar g hk6 hf
  have hFl := RRec.fireOut_len g hfw.2.1 hfw.2.2
  have hlen := RRec.restA_len x ar g (nF x g) (2 + s.regs.rdx.toBitVec.toNat) (by simp only [rnd2] at hFl; omega) hOF
  have hb2 : nF x g + 2 + nLev g ≤ (frA x ar).length := by simp only [rnd2] at hFl; omega
  have hw9 : WrOK s.regs.r9.toBitVec (4 * ((frA x ar).length - nF x g)) := by
    have := hwT.sub (4 * nF x g) (4 * ((frA x ar).length - nF x g)) (by omega)
    rwa [hax, ← hr9] at this
  simp only [frameM, areaM] at hmem ⊢
  have h1 : RdFrom x.src (s.regs.rcx.toBitVec + s.regs.rdx.toBitVec * 4#64 + 8#64) .W32
      ((halves g.fw).getD (2 + s.regs.rdx.toBitVec.toNat) 0#32) := by
    have := srcWords_u32 hfw.1 (j := 2 + s.regs.rdx.toBitVec.toNat) (by omega)
    rwa [show s.regs.rcx.toBitVec + s.regs.rdx.toBitVec * 4#64 + 8#64 =
      dwW x 6 + BitVec.ofNat 64 (4 * (2 + s.regs.rdx.toBitVec.toNat)) by
        rw [hcx]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        omega]
  have h1' := h1.2
  have hpos : 0 < nLev g := by omega
  have hr8' : s.regs.r8.toBitVec.toNat = (nLev g - 1) + 1 := by omega
  have hdx' : s.regs.rdx.toBitVec.toNat < (nLev g - 1) + 1 := by omega
  have hv : (outA x ar g).getD (nF x g + (2 + s.regs.rdx.toBitVec.toNat)) 0#32 =
      (halves g.fw).getD (2 + s.regs.rdx.toBitVec.toNat) 0#32 := by
    rw [RRec.outA_nF _ _ _ hk6 hf, RRec.fire_lv g _ hdx hfw.2.1]
  have hset := RRec.restA_set x ar g (nF x g) (2 + s.regs.rdx.toBitVec.toNat) _
    (by simp only [rnd2] at hFl; omega) hOF hv
  have hnf : nF x g + 2 + nLev g ≤ (outA x ar g).length := by simp only [rnd2] at hFl; omega
  rw [show 2 + s.regs.rdx.toBitVec.toNat + 1 = 2 + (s.regs.rdx.toBitVec.toNat + 1) by omega] at hset
  have F := fun (_ : Unit) => And.intro hb <| And.intro hfx <| And.intro hfit <| And.intro hax <| And.intro h10 <|
    And.intro hwH <| And.intro hwT <| And.intro h14 <| And.intro hk6 <| And.intro hf <| And.intro hcx <|
    And.intro hr9 <| And.intro hr8 <| And.intro hdx <| And.intro hr8' <| And.intro hdx' <| And.intro hset <|
    And.intro hnf hlen
  have G := And.intro hlen <| And.intro hb2 hdx
  clear hb hfx hfit hax h10 hwH hwT h14 hk6 hf hcx hr9 hr8 hdx hr8' hdx' hset hnf hlen hsrc hfw hO hOF hOf hFl hb2
    hpos hv
  xrun hk
  ·
    obtain ⟨hb, hfx, hfit, hax, h10, hwH, hwT, h14, hk6, hf, hcx, hr9, hr8, hdx, hr8', hdx', hset, hnf,
      hlen⟩ := F ()
    have ⟨hd1, hd2⟩ := rdx_next (by assumption) hr8' hdx'
    xcut .lv
    · exact ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hk6, hf, hcx, hr9, hr8, by rw [hd1]; omega⟩
    · rw [show s.regs.rdx.toBitVec.toNat + 2 = 2 + s.regs.rdx.toBitVec.toNat by omega, hset] at hm
      simp only [frameM, areaM]
      rw [hd1, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
      xsep hm
    · simp only [mu, rank]
      rw [hd1]
      omega
  ·
    obtain ⟨hb, hfx, hfit, hax, h10, hwH, hwT, h14, hk6, hf, hcx, hr9, hr8, hdx, hr8', hdx', hset, hnf,
      hlen⟩ := F ()
    have hl := rdx_last (by assumption) hr8' hdx'
    have hl1 : (s.regs.rdx.toBitVec + 1#64).toNat = nLev g := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    xcut .lve
    · exact ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hk6, hf, hcx, hr9, hl1⟩
    · rw [show s.regs.rdx.toBitVec.toNat + 2 = 2 + s.regs.rdx.toBitVec.toNat by omega, hset,
        show s.regs.rdx.toBitVec.toNat + 1 = nLev g by omega] at hm
      simp only [frameM, areaM]
      rw [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
      xsep hm
    · simp only [mu, rank]
      omega

end ConLecheX86.Prove.F11.Blk.CrecAny
