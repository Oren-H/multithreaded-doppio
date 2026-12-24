import ConLecheX86.F2.Prove.Nat.SqrRegs

open Kraken.X64

open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Nat.Sqr

open ConLecheX86.Prove.Nat ConLecheX86.F2.Prove.Nat ConLecheX86.F2.Prove.Nat.Col
open ConLecheX86.Prove.Nat.Mul (colLoop colStep colLoop_length colLoop_getD_of_ge words_cell words_cell_set wordsRO_cell0
  getD_append_left ult_ofNat addr_of_eq)
open ConLecheX86.F2.Prove.Nat.Mul (drop_getD wordsRO_four words_four words_four_set set4)

variable [XHost]

omit [XHost] in
/-- The top word's address: `-8` behind the `2 n` words is `+8` at the last pair. -/
theorem top_addr (p : BitVec 64) (i n : Nat) (h : i + 1 = n) (hn : n < 2 ^ 53) :
    p + BitVec.ofNat 64 (2 * n) * 8#64 + 18446744073709551608#64 = p + BitVec.ofNat 64 (2 * i) * 8#64 + 8#64 := by
  subst h
  rw [show BitVec.ofNat 64 (2 * (i + 1)) * 8#64 = BitVec.ofNat 64 (2 * i) * 8#64 + 16#64 by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega]
  rw [← BitVec.add_assoc, BitVec.add_assoc _ 16#64]
  rfl

theorem r_two {k : Nat} (hk : XInfixAt code k) (x : SqArgs) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) :
    (cuts x R ra t).Region (natSqrC.Outcome 0 x R ra t) (.two i) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hr9, hsi, h1, ha53, hfit, ho53, hra, hwo, hrS⟩, hr8, hi, hdi, hr11⟩ := hpre
  have hdn : s.regs.rdi.toBitVec.toNat = 2 * i := by rw [hdi, BitVec.toNat_ofNat]; omega
  have hWl : (outT x i).length = 2 * x.a.length := by simp only [outT, twoLoop_length, sqRows_length]
  have hlen : 0 + s.regs.rdi.toBitVec.toNat + 2 ≤ (outT x i ++ x.o.drop (2 * x.a.length)).length := by
    rw [List.length_append, hWl]; omega
  have hq : s.regs.r8.toBitVec = x.po + BitVec.ofNat 64 (8 * 0) := by rw [hr8]; simp
  have hpa : s.regs.r9.toBitVec + s.regs.rdi.toBitVec * 4#64 = x.pa + BitVec.ofNat 64 (8 * i) := by
    rw [hr9, hdi]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  have hrA : X86WP.RdOK (s.regs.r9.toBitVec + s.regs.rdi.toBitVec * 4#64) 8 := by rw [hpa]; exact hra.sub _ _ (by omega)
  have hwO : X86WP.WrOK s.regs.r8.toBitVec (8 * x.o.length) := hr8 ▸ hwo
  simp only [Mem]
  rw [wordsRO_cell0 x.pa _ x.a i hpa hi, words_two x.po s.regs.r8.toBitVec s.regs.rdi.toBitVec _ 0 hq hlen]
  have hc2 : s.regs.r11.toBitVec.toNat ≤ 2 := by rw [hr11]; exact twoLoop_carry _ _ _
  have hout := outT_succ x i hi (x.o.drop (2 * x.a.length))
  have hcar := carryT_succ x i hi (x.o.drop (2 * x.a.length))
  have h0i : 0 + s.regs.rdi.toBitVec.toNat = 2 * i := by omega
  have hfold := fun v0 v1 => words_two_set x.po s.regs.r8.toBitVec s.regs.rdi.toBitVec _ 0 hq hlen v0 v1
  rw [h0i] at hfold ⊢
  rw [← hr11] at hout hcar
  generalize (outT x i ++ x.o.drop (2 * x.a.length)).getD (2 * i) 0#64 = w0 at hout hcar ⊢
  generalize (outT x i ++ x.o.drop (2 * x.a.length)).getD (2 * i + 1) 0#64 = w1 at hout hcar ⊢
  generalize hai : x.a.getD i 0#64 = ai at hout hcar ⊢
  xstep 14
  rw [two_lo ai w0 w1, two_mid ai w0 w1 _ hc2, two_hi ai w0 w1 _ hc2]
  have hi2 : (s.regs.rdi.toBitVec + 2#64).toNat = 2 * (i + 1) := by rw [BitVec.toNat_add, hdn, BitVec.toNat_ofNat]; omega
  have hm' := fun v0 v1 => (hfold v0 v1).symm
  xrun hk
  ·
    have hlt : (s.regs.rdi.toBitVec + 2#64).ult s.regs.rsi.toBitVec = true := by assumption
    rw [hsi, ult_ofNat _ (by omega), hi2] at hlt
    simp only [decide_eq_true_eq] at hlt
    xcut (.two (i + 1))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hr9, hsi, h1, ha53, hfit, ho53, hra, hwo, hrS⟩, hr8, by omega, ?_, hcar.symm⟩
      show s.regs.rdi.toBitVec + 2#64 = _
      exact BitVec.eq_of_toNat_eq (by rw [hi2, BitVec.toNat_ofNat]; omega)
    · show m ⊨ _
      simp only [Mem]
      rw [hout, hm', wordsRO_cell0 x.pa _ x.a i hpa hi, hai]
      xsep hm
    · show x.a.length - (i + 1) < x.a.length - i
      omega
  ·
    have hge : (s.regs.rdi.toBitVec + 2#64).ult s.regs.rsi.toBitVec = false := by assumption
    rw [hsi, ult_ofNat _ (by omega), hi2] at hge
    simp only [decide_eq_false_iff_not] at hge
    have hia : i + 1 = x.a.length := by omega
    have hlast : outT x (i + 1) = sqrWords x.a := by rw [hia]; rfl
    have htopv : BitVec.ofNat 64 (twoSum ai w0 w1 s.regs.r11.toBitVec / 2 ^ 64) = (sqrWords x.a).getD (2 * x.a.length - 1) 0#64 := by
      have h : (outT x (i + 1) ++ x.o.drop (2 * x.a.length)).getD (2 * i + 1) 0#64 =
          (((outT x i ++ x.o.drop (2 * x.a.length)).set (2 * i) (BitVec.ofNat 64 (twoSum ai w0 w1 s.regs.r11.toBitVec))).set
            (2 * i + 1) (BitVec.ofNat 64 (twoSum ai w0 w1 s.regs.r11.toBitVec / 2 ^ 64))).getD (2 * i + 1) 0#64 := by rw [hout]
      rw [getD_append_left _ _ (by simp only [outT, twoLoop_length, sqRows_length]; omega),
        getD_set_self (by rw [List.length_set]; omega)] at h
      rw [← h, hlast, show 2 * i + 1 = 2 * x.a.length - 1 by omega]
    refine X86WP.wpS_cmp (X86WP.RdM.mem (addr_of_eq X86WP.AddrEq.base_idx_disp ?topEa)
      (X86WP.Heap.MemRd.of_pts64 (a := s.regs.r8.toBitVec + s.regs.rdi.toBitVec * 8#64 + 8#64)
        (v := BitVec.ofNat 64 (twoSum ai w0 w1 s.regs.r11.toBitVec / 2 ^ 64)) (F := ?topF) ?topPick)
      (X86WP.RdOK.within_wr hwO ?topAcc)) X86WP.OpRdM.imm ?topRest
    case topEa =>
      show s.regs.r8.toBitVec + s.regs.rsi.toBitVec * 8#64 + (-8 : Int64).toBitVec = _
      rw [show (-8 : Int64).toBitVec = 18446744073709551608#64 from rfl, hsi, hdi]
      exact top_addr _ _ _ hia ha53
    case topPick => xent
    case topAcc =>
      rw [BitVec.add_assoc, X86WP.bv_add_sub_cancel_left, BitVec.toNat_add, BitVec.toNat_mul, hdn]
      show (2 * i * 8 % 2 ^ 64 + 8) % 2 ^ 64 + 8 ≤ _
      omega
    case topRest =>
      xrun hk
      ·
        xend
        refine sqr_ret (sqrWords x.a ++ x.o.drop (2 * x.a.length)) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved
          hkept ?_ ?_
        · show SqrResult x s.regs.rsi.toBitVec _
          rw [hsi]
          refine sqr_result_top x hfit (by omega) h1 ?_
          rw [← htopv]
          exact ne_of_beq_false (by assumption)
        · show m ⊨ _
          rw [← hlast, hout, hm', wordsRO_cell0 x.pa _ x.a i hpa hi, hai, ← hsp]
          xsep hm
      ·
        xend
        refine sqr_ret (sqrWords x.a ++ x.o.drop (2 * x.a.length)) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved
          hkept ?_ ?_
        · show SqrResult x (s.regs.rsi.toBitVec - 1#64) _
          rw [hsi]
          exact sqr_result_dec x hfit (by omega) h1 (by rw [← htopv]; assumption)
        · show m ⊨ _
          rw [← hlast, hout, hm', wordsRO_cell0 x.pa _ x.a i hpa hi, hai, ← hsp]
          xsep hm

/-! ## The composition -/

/-- **`nat_sqr` meets its contract** on every host that holds its code, at every placement `k`, without a stack word. -/
theorem nat_sqr_meets_code {k : Nat} (hk : XInfixAt code k) : natSqrC.Meets 0 (Kraken.Labels.label! "nat_sqr") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun
      | .entry => r_entry hk x R ra t
      | .clear => r_clear hk x R ra t
      | .row i => r_row hk x R ra t i
      | .col4 i => r_col4 hk x R ra t i
      | .col i => r_col hk x R ra t i
      | .next i => r_next hk x R ra t i
      | .squares => r_squares hk x R ra t
      | .two i => r_two hk x R ra t i)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩ hmem

end ConLecheX86.F2.Prove.Nat.Sqr
