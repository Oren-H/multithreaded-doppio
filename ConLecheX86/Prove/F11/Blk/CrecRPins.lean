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

theorem wpS_src {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P S F : SepProp}
    {ea : BitVec 64} {w : Width} {v : w.type} (hr : RdFrom S ea w v) (h : P ⊢ S ∗ F)
    (k : X86WP.MemRd (Satisfies P) ea w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k (MemRd.of_rdFrom h hr)

open ConLecheX86.Prove.Env.InstallCv (rdx_next rdx_last bit_odd bit_even low_bit) in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The region of the cut `lve`. -/
theorem r_lve {k : Nat} (hk : XInfixAt code k) (x : CmE) (ar : Bool) (g : CmG) (Rf : SepProp) (ra : Int64)
    (t : MachineData) : (cuts x ar g Rf ra t).Region (Out x ar Rf ra t) .lve := by
  xenter hk
  obtain ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hk6, hf, hcx, hr9, hdx⟩ := hpre
  have hsrc := hfx.2.2.1
  have hfw := (hsrc.2.2.2.2.2 hk6).2 hf
  have hO := RRec.outA_len_rec x ar g hk6 hsrc.2.2.2.1 (fun _ => ⟨hfw.2.1, hfw.2.2⟩)
  have hOF := RRec.outA_le x ar g hO hfit
  have hOf := RRec.outA_len_fire x ar g hk6 hf
  have hFl := RRec.fireOut_len g hfw.2.1 hfw.2.2
  have hnf : nF x g + 2 + rnd2 (nLev g) ≤ (outA x ar g).length := by omega
  have hlen := RRec.restA_len x ar g (nF x g) (2 + nLev g) (by simp only [rnd2] at hnf; omega) hOF
  have hw9 : WrOK s.regs.r9.toBitVec (4 * ((frA x ar).length - nF x g)) := by
    have := hwT.sub (4 * nF x g) (4 * ((frA x ar).length - nF x g)) (by omega)
    rwa [hax, ← hr9] at this
  simp only [frameM, areaM] at hmem ⊢
  have h0 := (hfw.1 0 (by omega)).2.2.2
  simp only [Nat.mul_zero, BitVec.add_zero] at h0
  rw [← hcx] at h0
  have h0' := h0.2
  have hnf' : nF x g + 2 + nLev g + nLev g % 2 ≤ (frA x ar).length := by simp only [rnd2] at hnf; omega
  rcases Nat.mod_two_eq_zero_or_one (nLev g) with hpar | hpar <;> by_cases hk1 : fireKind g = 1
  ·
    have hdp : s.regs.rdx.toBitVec.toNat % 2 = 0 := by omega
    have hbit : BitVec.setWidth 8 s.regs.rdx.toBitVec &&& 1#8 = 0#8 := BitVec.eq_of_toNat_eq (by rw [low_bit]; exact hdp)
    have hfk := hfw.2.2 hk1
    have hp0 : RdFrom x.src (s.regs.rcx.toBitVec + s.regs.rdx.toBitVec * 4#64 + 8#64) .W32
        ((halves g.fw).getD (2 + rnd2 (nLev g)) 0#32) := by
      have := srcWords_u32 hfw.1 (j := 2 + rnd2 (nLev g)) (by omega)
      rwa [show s.regs.rcx.toBitVec + s.regs.rdx.toBitVec * 4#64 + 8#64 =
        dwW x 6 + BitVec.ofNat 64 (4 * (2 + rnd2 (nLev g))) by
          rw [hcx]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, rnd2]
          omega]
    have hp0' := hp0.2
    have hki : BitVec.setWidth 8 (g.fw.getD 0 0#64) = 1#8 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth]; exact hk1)
    have F := fun (_ : Unit) => And.intro hb <| And.intro hfx <| And.intro hfit <| And.intro hax <| And.intro h10 <|
      And.intro hwH <| And.intro hwT <| And.intro h14 <| And.intro hk6 <| And.intro hf <| And.intro hcx <|
      And.intro hr9 <| And.intro hdx <| And.intro hOf <| And.intro hFl <| And.intro hnf <| And.intro hpar <|
      And.intro hk1 <| And.intro hdp hfk
    have G := And.intro hlen <| And.intro hnf' <| And.intro hdx hpar
    clear hb hfx hfit hax h10 hwH hwT h14 hk6 hf hcx hr9 hdx hOf hFl hnf hpar hk1 hdp hfk hsrc hfw hO hOF hlen hnf'
    refine wpS_src h0 (by xent) fun hR0 => ?_
    refine wpS_src hp0 (by xent) fun hRp => ?_
    xrun hk
    all_goals obtain ⟨hb, hfx, hfit, hax, h10, hwH, hwT, h14, hk6, hf, hcx, hr9, hdx, hOf, hFl, hnf, hpar, hk1, hdp,
        hfk⟩ := F ()
    all_goals first
      | (exfalso; have := bit_odd (by assumption); omega)
      | (exfalso; have := RRec.kind_ne (by assumption); unfold fireKind at hk1; omega)
      | skip
    xcut .pins
    · refine ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hk6, hf, hk1, ?_, ?_, ?_, by simp⟩
      · show s.regs.rcx.toBitVec + s.regs.rdx.toBitVec * 4#64 + 8#64 = dwW x 6 + BitVec.ofNat 64 (8 + 4 * rnd2 (nLev g))
        rw [hcx]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, rnd2]
        omega
      · show s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 4#64 + 8#64 =
          topA x ar + 48#64 + BitVec.ofNat 64 (4 * (nF x g + 2 + rnd2 (nLev g)))
        rw [hr9]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, rnd2]
        omega
      · have := ((halves g.fw).getD (2 + rnd2 (nLev g)) 0#32).isLt
        rw [BitVec.toNat_add, BitVec.toNat_setWidth]; simp only [BitVec.toNat_ofNat]; unfold nPin; omega
    · rw [show nF x g + 2 + rnd2 (nLev g) = nF x g + (2 + nLev g) by simp only [rnd2]; omega]
      rw [← areaM_next x ar g (hFin x ar g) (nF x g) (2 + nLev g) s _ hfit (by simp only [rnd2] at hnf; omega)
        ?_ ?_ ?_]
      · simp only [frameM, areaM]
        rw [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
        xsep hm
      · rfl
      · rw [hax]; exact hr9
      · show s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 4#64 + 8#64 = s.regs.r9.toBitVec + BitVec.ofNat 64 (4 * (2 + nLev g))
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        omega
    · simp only [mu, rank, rnd2]
      omega
  ·
    have hdp : s.regs.rdx.toBitVec.toNat % 2 = 0 := by omega
    have hbit : BitVec.setWidth 8 s.regs.rdx.toBitVec &&& 1#8 = 0#8 := BitVec.eq_of_toNat_eq (by rw [low_bit]; exact hdp)
    have hki : (BitVec.setWidth 8 (g.fw.getD 0 0#64) == 1#8) = false := by
      rw [beq_eq_false_iff_ne]; exact fun h => hk1 (RRec.kind_eq h)
    have F := fun (_ : Unit) => And.intro hb <| And.intro hfx <| And.intro hfit <| And.intro hax <| And.intro h10 <|
      And.intro hwH <| And.intro hwT <| And.intro h14 <| And.intro hk6 <| And.intro hf <| And.intro hcx <|
      And.intro hr9 <| And.intro hdx <| And.intro hOf <| And.intro hFl <| And.intro hnf <| And.intro hpar <|
      And.intro hk1 hdp
    have G := And.intro hlen <| And.intro hnf' <| And.intro hdx hpar
    clear hb hfx hfit hax h10 hwH hwT h14 hk6 hf hcx hr9 hdx hOf hFl hnf hpar hk1 hdp hsrc hfw hO hOF hlen hnf'
    refine wpS_src h0 (by xent) fun hR0 => ?_
    xrun hk
    all_goals obtain ⟨hb, hfx, hfit, hax, h10, hwH, hwT, h14, hk6, hf, hcx, hr9, hdx, hOf, hFl, hnf, hpar, hk1, hdp⟩ := F ()
    all_goals first
      | (exfalso; have := bit_odd (by assumption); omega)
      | (exfalso; have := RRec.kind_eq (by assumption); unfold fireKind at hk1; omega)
      | skip
    · xend
      obtain ⟨hsp, hsaved, hdf, hkept, hal, hstk, hsi, hrS⟩ := hb
      refine ret_out (b := nF x g) (j := 2 + nLev g) hfx hfit ?_ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp])
        hdf hsaved hkept hax hr9 hsi ?_
      · simp only [hk1, if_false, rnd2] at hFl; omega
      · rw [hsp] at hm
        simp only [areaM]
        xsep hm
    · exact hb.2.2.2.2.2.2.2
  ·
    have hdp : s.regs.rdx.toBitVec.toNat % 2 = 1 := by omega
    have hbit : (BitVec.setWidth 8 s.regs.rdx.toBitVec &&& 1#8 == 0#8) = false := by
      rw [beq_eq_false_iff_ne]; intro h; have := bit_even h; omega
    have hfk := hfw.2.2 hk1
    have hv : (outA x ar g).getD (nF x g + (2 + nLev g)) 0#32 = 0#32 := by
      rw [RRec.outA_nF _ _ _ hk6 hf, RRec.fire_lvpad g hpar hfw.2.1]
    have hpad := RRec.restA_set x ar g (nF x g) (2 + nLev g) _ (by simp only [rnd2] at hnf; omega) hOF hv
    have hp1 : RdFrom x.src (s.regs.rcx.toBitVec + (s.regs.rdx.toBitVec + 1#64) * 4#64 + 8#64) .W32
        ((halves g.fw).getD (2 + rnd2 (nLev g)) 0#32) := by
      have := srcWords_u32 hfw.1 (j := 2 + rnd2 (nLev g)) (by omega)
      rwa [show s.regs.rcx.toBitVec + (s.regs.rdx.toBitVec + 1#64) * 4#64 + 8#64 =
        dwW x 6 + BitVec.ofNat 64 (4 * (2 + rnd2 (nLev g))) by
          rw [hcx]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, rnd2]
          omega]
    have hp1' := hp1.2
    have hki : BitVec.setWidth 8 (g.fw.getD 0 0#64) = 1#8 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth]; exact hk1)
    have F := fun (_ : Unit) => And.intro hb <| And.intro hfx <| And.intro hfit <| And.intro hax <| And.intro h10 <|
      And.intro hwH <| And.intro hwT <| And.intro h14 <| And.intro hk6 <| And.intro hf <| And.intro hcx <|
      And.intro hr9 <| And.intro hdx <| And.intro hOf <| And.intro hFl <| And.intro hnf <| And.intro hpar <|
      And.intro hk1 <| And.intro hdp <| And.intro hfk hpad
    have G := And.intro hlen <| And.intro hnf' <| And.intro hdx hpar
    clear hb hfx hfit hax h10 hwH hwT h14 hk6 hf hcx hr9 hdx hOf hFl hnf hpar hk1 hdp hfk hpad hsrc hfw hO hOF hlen
      hnf' hv
    xstep 5
    · rename_i h; rw [h] at hbit; exact absurd hbit (by decide)
    refine wpS_src h0 (by xent) fun hR0 => ?_
    refine wpS_src hp1 (by xent) fun hRp => ?_
    xrun hk
    all_goals obtain ⟨hb, hfx, hfit, hax, h10, hwH, hwT, h14, hk6, hf, hcx, hr9, hdx, hOf, hFl, hnf, hpar, hk1, hdp, hfk,
        hpad⟩ := F ()
    all_goals first
      | (exfalso; have := bit_even (by assumption); omega)
      | (exfalso; have := RRec.kind_ne (by assumption); unfold fireKind at hk1; omega)
      | skip
    xcut .pins
    · refine ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hk6, hf, hk1, ?_, ?_, ?_, by simp⟩
      · show s.regs.rcx.toBitVec + (s.regs.rdx.toBitVec + 1#64) * 4#64 + 8#64 =
          dwW x 6 + BitVec.ofNat 64 (8 + 4 * rnd2 (nLev g))
        rw [hcx]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, rnd2]
        omega
      · show s.regs.r9.toBitVec + (s.regs.rdx.toBitVec + 1#64) * 4#64 + 8#64 =
          topA x ar + 48#64 + BitVec.ofNat 64 (4 * (nF x g + 2 + rnd2 (nLev g)))
        rw [hr9]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, rnd2]
        omega
      · have := ((halves g.fw).getD (2 + rnd2 (nLev g)) 0#32).isLt
        rw [BitVec.toNat_add, BitVec.toNat_setWidth]; simp only [BitVec.toNat_ofNat]; unfold nPin; omega
    · rw [show s.regs.rdx.toBitVec.toNat + 2 = 2 + nLev g by omega, hpad] at hm
      rw [show nF x g + 2 + rnd2 (nLev g) = nF x g + (2 + nLev g + 1) by simp only [rnd2]; omega]
      rw [← areaM_next x ar g (hFin x ar g) (nF x g) (2 + nLev g + 1) s _ hfit
        (by simp only [rnd2] at hnf; omega) ?_ ?_ ?_]
      · simp only [frameM, areaM]
        rw [BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
        xsep hm
      · rfl
      · rw [hax]; exact hr9
      · show s.regs.r9.toBitVec + (s.regs.rdx.toBitVec + 1#64) * 4#64 + 8#64 =
          s.regs.r9.toBitVec + BitVec.ofNat 64 (4 * (2 + nLev g + 1))
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        omega
    · simp only [mu, rank, rnd2]
      omega
  ·
    have hdp : s.regs.rdx.toBitVec.toNat % 2 = 1 := by omega
    have hbit : (BitVec.setWidth 8 s.regs.rdx.toBitVec &&& 1#8 == 0#8) = false := by
      rw [beq_eq_false_iff_ne]; intro h; have := bit_even h; omega
    have hv : (outA x ar g).getD (nF x g + (2 + nLev g)) 0#32 = 0#32 := by
      rw [RRec.outA_nF _ _ _ hk6 hf, RRec.fire_lvpad g hpar hfw.2.1]
    have hpad := RRec.restA_set x ar g (nF x g) (2 + nLev g) _ (by simp only [rnd2] at hnf; omega) hOF hv
    have hki : (BitVec.setWidth 8 (g.fw.getD 0 0#64) == 1#8) = false := by
      rw [beq_eq_false_iff_ne]; exact fun h => hk1 (RRec.kind_eq h)
    have F := fun (_ : Unit) => And.intro hb <| And.intro hfx <| And.intro hfit <| And.intro hax <| And.intro h10 <|
      And.intro hwH <| And.intro hwT <| And.intro h14 <| And.intro hk6 <| And.intro hf <| And.intro hcx <|
      And.intro hr9 <| And.intro hdx <| And.intro hOf <| And.intro hFl <| And.intro hnf <| And.intro hpar <|
      And.intro hk1 <| And.intro hdp hpad
    have G := And.intro hlen <| And.intro hnf' <| And.intro hdx hpar
    clear hb hfx hfit hax h10 hwH hwT h14 hk6 hf hcx hr9 hdx hOf hFl hnf hpar hk1 hdp hpad hsrc hfw hO hOF hlen hnf'
      hv
    xstep 5
    · rename_i h; rw [h] at hbit; exact absurd hbit (by decide)
    refine wpS_src h0 (by xent) fun hR0 => ?_
    xrun hk
    all_goals obtain ⟨hb, hfx, hfit, hax, h10, hwH, hwT, h14, hk6, hf, hcx, hr9, hdx, hOf, hFl, hnf, hpar, hk1, hdp,
        hpad⟩ := F ()
    all_goals first
      | (exfalso; have := bit_even (by assumption); omega)
      | (exfalso; have := RRec.kind_eq (by assumption); unfold fireKind at hk1; omega)
      | skip
    · xend
      obtain ⟨hsp, hsaved, hdf, hkept, hal, hstk, hsi, hrS⟩ := hb
      rw [show s.regs.rdx.toBitVec.toNat + 2 = 2 + nLev g by omega, hpad] at hm
      refine ret_out (b := nF x g) (j := 2 + nLev g + 1) hfx hfit ?_
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hax hr9 hsi ?_
      · simp only [hk1, if_false, rnd2] at hFl; omega
      · rw [hsp] at hm
        simp only [areaM]
        xsep hm
    · exact hb.2.2.2.2.2.2.2

open ConLecheX86.Prove.Env.InstallCv (rdx_next rdx_last bit_odd bit_even) in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The region of the cut `pins`. -/
theorem r_pins {k : Nat} (hk : XInfixAt code k) (x : CmE) (ar : Bool) (g : CmG) (Rf : SepProp) (ra : Int64)
    (t : MachineData) : (cuts x ar g Rf ra t).Region (Out x ar Rf ra t) .pins := by
  xenter hk
  obtain ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hk6, hf, hfk, hcx, hr9, hr8, hdx⟩ := hpre
  have hsrc := hfx.2.2.1
  have hfw := (hsrc.2.2.2.2.2 hk6).2 hf
  have hfw2 := hfw.2.2 hfk
  have hO := RRec.outA_len_rec x ar g hk6 hsrc.2.2.2.1 (fun _ => ⟨hfw.2.1, hfw.2.2⟩)
  have hOF := RRec.outA_le x ar g hO hfit
  have hOf := RRec.outA_len_fire x ar g hk6 hf
  have hFl := RRec.fireOut_len g hfw.2.1 hfw.2.2
  rw [if_pos hfk] at hFl
  simp only [frameM, areaM] at hmem ⊢
  have h1 : RdFrom x.src (s.regs.rcx.toBitVec + s.regs.rdx.toBitVec * 4#64) .W32
      ((halves g.fw).getD (2 + rnd2 (nLev g) + s.regs.rdx.toBitVec.toNat) 0#32) := by
    have := srcWords_u32 hfw.1 (j := 2 + rnd2 (nLev g) + s.regs.rdx.toBitVec.toNat) (by omega)
    rwa [show s.regs.rcx.toBitVec + s.regs.rdx.toBitVec * 4#64 =
      dwW x 6 + BitVec.ofNat 64 (4 * (2 + rnd2 (nLev g) + s.regs.rdx.toBitVec.toNat)) by
        rw [hcx]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        omega]
  have h1' := h1.2
  have hv : (outA x ar g).getD (nF x g + 2 + rnd2 (nLev g) + s.regs.rdx.toBitVec.toNat) 0#32 =
      (halves g.fw).getD (2 + rnd2 (nLev g) + s.regs.rdx.toBitVec.toNat) 0#32 := by
    rw [show nF x g + 2 + rnd2 (nLev g) + s.regs.rdx.toBitVec.toNat =
      nF x g + (2 + rnd2 (nLev g) + s.regs.rdx.toBitVec.toNat) by omega,
      RRec.outA_nF _ _ _ hk6 hf, RRec.fire_pin g hfk _ hdx hfw.2.1 hfw2]
  have hset := RRec.restA_set x ar g (nF x g + 2 + rnd2 (nLev g)) s.regs.rdx.toBitVec.toNat _
    (by omega) hOF hv
  have hlen := RRec.restA_len x ar g (nF x g + 2 + rnd2 (nLev g)) s.regs.rdx.toBitVec.toNat (by omega) hOF
  have hw9 : WrOK s.regs.r9.toBitVec (4 * ((frA x ar).length - (nF x g + 2 + rnd2 (nLev g)))) := by
    have := hwT.sub (4 * (nF x g + 2 + rnd2 (nLev g))) (4 * ((frA x ar).length - (nF x g + 2 + rnd2 (nLev g))))
      (by omega)
    rwa [hax, ← hr9] at this
  have hr8' : s.regs.r8.toBitVec.toNat = nPin g + 1 := hr8
  have hdx' : s.regs.rdx.toBitVec.toNat < nPin g + 1 := by omega
  have hO1 : nF x g + 2 + rnd2 (nLev g) + nPin g + 1 ≤ (outA x ar g).length := by
    rw [hOf, hFl]; split <;> omega
  have hO2 : nPin g % 2 = 0 → nF x g + 2 + rnd2 (nLev g) + (nPin g + 2) = (outA x ar g).length := by
    intro he; rw [hOf, hFl, if_pos he]; omega
  have hO3 : nPin g % 2 = 1 → nF x g + 2 + rnd2 (nLev g) + (nPin g + 1) = (outA x ar g).length := by
    intro he; rw [hOf, hFl, if_neg (by omega)]; omega
  refine wpS_src h1 (by xent) fun hR1 => ?_
  xstep 8
  all_goals clear hR1
  ·
    have ⟨hd1, hd2⟩ := rdx_next (by assumption) hr8' hdx'
    xcut .pins
    · exact ⟨hb, hfx, ⟨hfit, hax, h10, hwH, hwT⟩, h14, hk6, hf, hfk, hcx, hr9, hr8, by rw [hd1]; omega⟩
    · rw [hset] at hm
      simp only [frameM, areaM]
      rw [hd1, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
      xsep hm
    · simp only [mu, rank]; rw [hd1]; omega
  rotate_left
  ·
    rename_i hl _ hodd
    have hl1 := rdx_last hl hr8' hdx'
    have ho := bit_odd hodd
    have hp1 : (s.regs.rdx.toBitVec + 1#64).toNat = nPin g + 1 := by rw [hl, hr8']
    have hev : nPin g % 2 = 0 := by omega
    have hbj := hO2 hev
    have hl2 : ((restA x ar g (nF x g + 2 + rnd2 (nLev g)) s.regs.rdx.toBitVec.toNat).set
        s.regs.rdx.toBitVec.toNat ((halves g.fw).getD (2 + rnd2 (nLev g) + s.regs.rdx.toBitVec.toNat) 0#32)).length =
        (frA x ar).length - (nF x g + 2 + rnd2 (nLev g)) := by
      rw [List.length_set, hlen]
    have hlt : (s.regs.rdx.toBitVec + 1#64).toNat < (frA x ar).length - (nF x g + 2 + rnd2 (nLev g)) := by omega
    have hv2 : (outA x ar g).getD (nF x g + 2 + rnd2 (nLev g) + (nPin g + 1)) 0#32 = 0#32 := by
      rw [show nF x g + 2 + rnd2 (nLev g) + (nPin g + 1) = nF x g + (2 + rnd2 (nLev g) + (nPin g + 1)) by omega,
        RRec.outA_nF _ _ _ hk6 hf, RRec.fire_pinpad g hfk hev hfw.2.1 hfw2]
    have hset2 := RRec.restA_set x ar g (nF x g + 2 + rnd2 (nLev g)) (nPin g + 1) _ (by omega) hOF hv2
    xrun hk
    · xend
      refine ret_out (b := nF x g + 2 + rnd2 (nLev g)) (j := nPin g + 2) hfx hfit (by omega)
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hb.1]) hb.2.2.1 hb.2.1 hb.2.2.2.1 hax hr9 hb.2.2.2.2.2.2.1 ?_
      rw [hset, hp1, hl1, hset2] at hm
      rw [hb.1] at hm
      simp only [areaM]
      xsep hm
    · exact hb.2.2.2.2.2.2.2
  ·
    xrun hk
    rotate_left
    · exact hb.2.2.2.2.2.2.2
    rename_i hl _ hevb
    have hl1 := rdx_last hl hr8' hdx'
    have he := bit_even hevb
    have hp1 : (s.regs.rdx.toBitVec + 1#64).toNat = nPin g + 1 := by rw [hl, hr8']
    have hodd : nPin g % 2 = 1 := by omega
    have hbj := hO3 hodd
    xend
    refine ret_out (b := nF x g + 2 + rnd2 (nLev g)) (j := nPin g + 1) hfx hfit (by omega)
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hb.1]) hb.2.2.1 hb.2.1 hb.2.2.2.1 hax hr9 hb.2.2.2.2.2.2.1 ?_
    rw [hset, hl1] at hm
    rw [hb.1] at hm
    simp only [areaM]
    xsep hm

end ConLecheX86.Prove.F11.Blk.CrecAny
