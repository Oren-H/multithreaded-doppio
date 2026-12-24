import ConLecheX86.F2.Prove.F1.Gap.FrHead

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding streamM linesM lineStep headStep linesM_nil linesM_cons streamM_nil streamM_cons
open ConLecheX86.F2.Prove.F1.Lines
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.FrViewC16
open ConLecheX86.Prove.F1.FrParseC16
open_if_ns ConLecheX86.F2.Prove.F1.FrParseC16
open ConLecheX86.F2.Prove.Twin

open ConLecheX86.Model.Renum
open ConLecheX86.Hand.Prove.F1.Far (FarImg FarCells)
open ConLecheX86.Prove.F1.RenumLines (headStepR lineStepR linesR streamR streamR_cons linesR_append)

namespace ConLecheX86.F2.Prove.F1.Gap
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

set_option maxHeartbeats 4000000 in
theorem r_scanG {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.FrParse.code k) (room : Room) (dc : Nat) (x : FrArgsG V W) (R : SepProp)
    (ra : Int64) (t : MachineData) (a : Nat) (L : ListS) (e : Nat) :
    (fcuts room dc x R ra t).Region ((frParseG V W room).Outcome (dc + 48) x R ra t) (.scan a L e) := by
  xenter hk
  obtain ⟨hF, hL, h65, ha, hrax, h12⟩ := hpre
  have hF' := hF
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbx, hbp, hpos, hBl, hok, hrB, hrT, hrP, hrtb, hwtb, hrN, hacc, hstk, hdc⟩ := hF'
  have r0 := rd_at (Q := FrMemG dc x (ListPart x t.regs.r14.toBitVec L ∗ R) ra t (memRegion x.a.tb x.a.pb) x.a.q false s.regs.rsp.toBitVec)
    (addr := s.regs.rax.toBitVec) a .W8 (by simp only [FrMemG]; xent) (by simp only [Width.bytes]; lia) hrax
  have hrd : X86WP.RdOK s.regs.rax.toBitVec 1 := by rw [hrax]; exact hrB.sub a 1 (by lia)
  xrun hk
  ·
    xcut (.split 0 L e)
    · exact ⟨hF, hL, Or.inl rfl, Nat.zero_le _, h12⟩
    · exact hm
    · lia
  ·
    rename_i _ hne
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [hrax, hbx] at hne
      simp at hne
    xcut (.scan (a - 1) L e)
    · refine ⟨hF, hL, h65, by lia, ?_, h12⟩
      rw [hrax]
      apply BitVec.eq_of_toNat_eq
      simp only [Width.bits, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      lia
    · exact hm
    · lia
  ·
    rename_i hc
    xcut (.split (a + 1) L e)
    · refine ⟨hF, hL, Or.inr ⟨by lia, byte_lf_fh (by lia) hc⟩, by lia, ?_⟩
      rw [hrax, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    · exact hm
    · lia

set_option maxHeartbeats 4000000 in
theorem r_splitG {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.FrParse.code k) (room : Room) (dc : Nat) (x : FrArgsG V W) (R : SepProp)
    (ra : Int64) (t : MachineData) (qo : Nat) (L : ListS) (e : Nat) :
    (fcuts room dc x R ra t).Region ((frParseG V W room).Outcome (dc + 48) x R ra t) (.split qo L e) := by
  xenter hk
  obtain ⟨hF, hL, hsplit, hqo, h12⟩ := hpre
  have hF' := hF
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbx, hbp, hpos, hBl, hok, hrB, hrT, hrP, hrtb, hwtb, hrN, hacc, hstk, hdc⟩ := hF'
  have hcx : s.regs.rbp.toBitVec - s.regs.r12.toBitVec = BitVec.ofNat 64 (x.a.B.length - qo) := by
    rw [hbp, h12]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  rw [frmem_tl_fhG]
  refine wpS_open_region (by have := x.a.hpb; lia) fun T hT => ?_
  rw [← frmem_tl_fhG]
  have hrd : X86WP.RdOK (s.regs.r14.toBitVec + 744#64) 8 := by rw [h14]; exact hrT
  have hrd2 : X86WP.RdOK (s.regs.r14.toBitVec + 2168#64) 8 := by rw [h14]; exact hrP
  have hpb := x.a.hpb
  simp only [FrMemG]
  rw [← h14]
  xrun hk
  · xend
    exact fr_end_fhG h14 h15 hdf hkept (by simp only [FrMemG]; rw [← h14]; exact hm)
  · xend
    exact fr_end_fhG h14 h15 hdf hkept (by simp only [FrMemG]; rw [← h14]; exact hm)
  · rename_i hc1 hc2
    rw [hcx] at hc1 hc2
    have hlt1 : x.a.B.length - qo < x.a.pb := by
      simp [BitVec.ult, Nat.mod_eq_of_lt (show x.a.B.length - qo < 2 ^ 64 by lia),
        Nat.mod_eq_of_lt (show x.a.pb < 2 ^ 64 by lia)] at hc1; lia
    have hlt2 : x.a.B.length - qo + 65 ≤ x.a.pb := by
      simp [BitVec.ult, BitVec.toNat_add, Nat.mod_eq_of_lt (show x.a.B.length - qo < 2 ^ 64 by lia),
        Nat.mod_eq_of_lt (show x.a.pb < 2 ^ 64 by lia)] at hc2
      lia
    xcut (.ctest qo 0 T L e)
    · exact ⟨hF, hL, hsplit, hqo, h12, hlt2, Nat.zero_le _, by rw [hcx, Nat.sub_zero],
        by simpa using h12, rfl, hT, rfl⟩
    · simp only [FrMemG]; rw [← h14]; exact hm
    · lia

set_option maxHeartbeats 4000000 in
theorem r_ctestG {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.FrParse.code k) (room : Room) (dc : Nat) (x : FrArgsG V W) (R : SepProp)
    (ra : Int64) (t : MachineData) (qo i : Nat) (T : List (BitVec 8)) (L : ListS) (e : Nat) :
    (fcuts room dc x R ra t).Region ((frParseG V W room).Outcome (dc + 48) x R ra t) (.ctest qo i T L e) := by
  xenter hk
  obtain ⟨hR, hL, hsp, hqn, h12, hcap, hin, hcx, hsi, hdi, hTl, hTk⟩ := hpre
  obtain ⟨hsp0, hal, h14, h15, hdf, hkept, hbx, hbp, hn0, hn64, hok, hrB, hrS, hrP, hrT, hwT, hrN, hacc, hstk, hdc⟩ := hR
  have hc := x.a.hpb
  rcases Nat.lt_or_ge i (x.a.B.length - qo) with hi | hi
  · have r0 := rd_at (Q := FrMemG dc x (ListPart x t.regs.r14.toBitVec L ∗ R) ra t (x.a.tb ↦ₛ T) x.a.q false s.regs.rsp.toBitVec) (addr := s.regs.rsi.toBitVec)
      (qo + i) .W8 (by simp only [FrMemG]; xent) (by simp only [Width.bytes]; lia) hsi
    have hrd : X86WP.RdOK s.regs.rsi.toBitVec 1 := by rw [hsi]; exact hrB.sub (qo + i) 1 (by lia)
    have hwd : X86WP.WrOK s.regs.rdi.toBitVec 1 := by rw [hdi]; exact hwT.sub i 1 (by lia)
    have w0 := wr_tl_fcG (dc := dc) (x := x) (R := ListPart x t.regs.r14.toBitVec L ∗ R) (ra := ra) (t := t) (q := x.a.q) (b := false) (r := s.regs.rsp.toBitVec)
      (T := T) (wordOfBytes .W8 (List.take 1 (List.drop (qo + i) x.a.B))) hdi (by lia)
    xrun hk
    ·
      rename_i hz
      exfalso
      rw [hcx] at hz
      have := congrArg BitVec.toNat hz
      simp only [BitVec.toNat_ofNat] at this
      lia
    ·
      xcut (.ctest qo (i + 1)
        (replaceWindow T i 1 (bytesW .W8 (wordOfBytes .W8 (List.take 1 (List.drop (qo + i) x.a.B))))) L e)
      · refine ⟨⟨hsp0, hal, h14, h15, hdf, hkept, hbx, hbp, hn0, hn64, hok, hrB, hrS, hrP, hrT, hwT, hrN, hacc,
          hstk, hdc⟩, hL, hsp, hqn, h12, hcap, by lia, ?_, ?_, ?_, ?_, ?_⟩
        · show s.regs.rcx.toBitVec - 1#64 = _
          rw [hcx]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
        · show s.regs.rsi.toBitVec + 1#64 = _
          rw [hsi, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        · show s.regs.rdi.toBitVec + 1#64 = _
          rw [hdi, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        · (try simp only [replaceWindow, List.length_append, List.length_take, List.length_drop, bytesW_length,
            Width.bytes]); lia
        · rw [take1_of_lt (by lia), wob8_fc, bytesW8_fc]
          exact take_rw_fc (by simp only [List.length_drop]; lia) (by lia) hTk (by simp)
      · exact hm
      · lia
  · have hie : i = x.a.B.length - qo := by lia
    have hbp1 : s.regs.rbp.toBitVec - 1#64 = x.a.base + BitVec.ofNat 64 (x.a.B.length - 1) := by
      rw [hbp]
      have e : BitVec.ofNat 64 x.a.B.length = BitVec.ofNat 64 (x.a.B.length - 1) + 1#64 := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, BitVec.toNat_add]; lia
      rw [e, ← BitVec.add_assoc, BitVec.add_sub_cancel]
    have r1 := rd_at (Q := FrMemG dc x (ListPart x t.regs.r14.toBitVec L ∗ R) ra t (x.a.tb ↦ₛ T) x.a.q false s.regs.rsp.toBitVec)
      (addr := s.regs.rbp.toBitVec - 1#64)
      (x.a.B.length - 1) .W8 (by simp only [FrMemG]; xent) (by simp only [Width.bytes]; lia) hbp1
    have hrd1 : X86WP.RdOK (s.regs.rbp.toBitVec - 1#64) 1 := by
      rw [hbp1]; exact hrB.sub (x.a.B.length - 1) 1 (by lia)
    have hwd : X86WP.WrOK s.regs.rdi.toBitVec 1 := by rw [hdi]; exact hwT.sub i 1 (by lia)
    have w1 := wr_tl_fcG (dc := dc) (x := x) (R := ListPart x t.regs.r14.toBitVec L ∗ R) (ra := ra) (t := t) (q := x.a.q) (b := false) (r := s.regs.rsp.toBitVec)
      (T := T) (10#8) hdi (by lia)
    have hlb : wordOfBytes .W8 (List.take 1 (List.drop (x.a.B.length - 1) x.a.B)) = x.a.B[x.a.B.length - 1] := by
      rw [take1_of_lt (by lia), wob8_fc]
    have hgl : x.a.B.getLast? = some x.a.B[x.a.B.length - 1] := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by lia)]
    have hdq : (x.a.B.drop qo).length = i := by simp only [List.length_drop]; lia
    xrun hk
    ·
      rename_i hz
      rw [hlb] at hz
      have htl : tailOf x.a.B qo = x.a.B.drop qo := by
        simp only [tailOf, hgl, hz, ite_true, List.append_nil]
      xcut (.lf qo T L e)
      · refine ⟨⟨hsp0, hal, h14, h15, hdf, hkept, hbx, hbp, hn0, hn64, hok, hrB, hrS, hrP, hrT, hwT, hrN, hacc,
          hstk, hdc⟩, hL, hsp, hqn, h12, hcap, ?_, hTl, ?_⟩
        · rw [htl, hdq]; exact hdi
        · rw [htl, hdq, hTk, List.take_of_length_le (by lia)]
      · exact hm
      · lia
    ·
      rename_i hz
      rw [hlb] at hz
      have hne : x.a.B[x.a.B.length - 1] ≠ 0x0A#8 := by
        intro h; rw [h] at hz; exact absurd hz (by decide)
      have htl : tailOf x.a.B qo = x.a.B.drop qo ++ [0x0A#8] := by
        simp only [tailOf, hgl, Option.some.injEq, hne, ite_false]
      xcut (.lf qo (replaceWindow T i 1 (bytesW .W8 10#8)) L e)
      · refine ⟨⟨hsp0, hal, h14, h15, hdf, hkept, hbx, hbp, hn0, hn64, hok, hrB, hrS, hrP, hrT, hwT, hrN, hacc,
          hstk, hdc⟩, hL, hsp, hqn, h12, hcap, ?_, ?_, ?_⟩
        · show s.regs.rdi.toBitVec + 1#64 = _
          rw [htl, List.length_append, hdq, hdi, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_singleton]; lia
        · (try simp only [replaceWindow, List.length_append, List.length_take, List.length_drop, bytesW_length,
            Width.bytes]); lia
        · have hC : (x.a.B.drop qo ++ [0x0A#8]).length = i + 1 := by
            rw [List.length_append, hdq, List.length_singleton]
          have hCt : T.take i = (x.a.B.drop qo ++ [0x0A#8]).take i := by
            rw [hTk, List.take_append, hdq, Nat.sub_self, List.take_zero, List.append_nil]
          rw [htl, hC, bytesW8_fc, take_rw_fc (by lia) (by lia) hCt (b := 10#8) ?_,
            List.take_of_length_le (by lia)]
          simp only [List.getElem_append_right (show (x.a.B.drop qo).length ≤ i by lia), hdq, Nat.sub_self]
          rfl
      · exact hm
      · lia
    ·
      rename_i hz
      exfalso
      rw [hcx, show x.a.B.length - qo - i = 0 by lia] at hz
      exact absurd hz (by decide)

set_option maxHeartbeats 4000000 in
theorem r_doneG {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.FrParse.code k) (room : Room) (dc : Nat) (x : FrArgsG V W) (R : SepProp)
    (ra : Int64) (t : MachineData) (p' : PState) (m' r' : RenMap) (q' : PImg V W) (b' : Bool) (c' : BitVec 64 × BitVec 64 × BitVec 64) (ws' : List (BitVec 64)) :
    (fcuts room dc x R ra t).Region ((frParseG V W room).Outcome (dc + 48) x R ra t) (.done p' m' r' q' b' c' ws') := by
  xenter hk
  obtain ⟨hsp, h14, h15, hdf, hkept, hstk, hdc, hres⟩ := hpre
  obtain ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  simp only [FrMemG]
  xrun hk
  xend
  refine fr_ret_fhG (r := s.regs.rsp.toBitVec) hdc p' m' r' q' b' c' ws' hsp rfl hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept hres ?_
  simp only [FrMemG]
  exact hm

end ConLecheX86.F2.Prove.F1.Gap
