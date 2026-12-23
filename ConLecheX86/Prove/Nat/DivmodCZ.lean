import ConLecheX86.Prove.Nat.DivmodCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86 ConLecheX86.Limbs
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.Nat.Divmod

open ConLecheX86.Prove.Nat

variable [XHost]

omit [XHost] in
theorem natOfWords_replicate_zero (n : Nat) : natOfWords (List.replicate n 0#64) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, natOfWords_cons, ih]; rfl

omit [XHost] in
/-- `shlq $6` on a word below `2^53`: times 64, with no overflow. -/
theorem shl6_toNat (v : BitVec 64) (h : v.toNat < 2 ^ 53) : (v <<< 6).toNat = 64 * v.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

omit [XHost] in
theorem inc_toNat (v : BitVec 64) (h : v.toNat < 2 ^ 53) : (v + 1#64).toNat = v.toNat + 1 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

omit [XHost] in
/-- `a` as its low `m` words and the rest. -/
theorem a_split (x : DivArgs) (h : x.mw ≤ x.a.length) :
    (x.pa ↦₆₄ᵣ* x.a) =
      (x.pa ↦₆₄ᵣ* x.a.take x.mw) ∗ ((x.pa + BitVec.ofNat 64 (8 * x.mw)) ↦₆₄ᵣ* x.a.drop x.mw) := by
  conv => lhs; rw [← List.take_append_drop x.mw x.a]
  rw [ConLecheX86.WordArrays.pointsToWords64RO_append, List.length_take, Nat.min_eq_left h]

theorem r_cLoop {k : Nat} (hk : XInfixAt code k) (x : DivArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natDivC.Outcome 0 x R ra t) .cLoop := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hL, hdi, hcx, hj⟩ := hpre
  obtain ⟨ha53, hb53, hb1, haq, hbr, hq53, hr53, hca, hcb, hra, hrb, hwq, hwr⟩ := id hF
  obtain ⟨hdx, hsi, hr8, hr9, hr10, hb2, hba⟩ := id hL
  have hmw : x.mw = x.a.length - x.b.length + 1 := rfl
  have hrA : X86WP.RdOK s.regs.rdi.toBitVec (8 * x.a.length) := hdi ▸ hra
  have hwQ : X86WP.WrOK s.regs.r8.toBitVec (8 * x.q.length) := hr8 ▸ hwq
  have hcn : s.regs.rcx.toBitVec.toNat = x.mw := by rw [hcx]; exact toNat_ofNat_lt (by omega)
  have hjl : s.regs.r11.toBitVec.toNat < x.a.length := by omega
  have hlen : s.regs.r11.toBitVec.toNat <
      (x.a.take s.regs.r11.toBitVec.toNat ++ x.q.drop s.regs.r11.toBitVec.toNat).length := by
    simp only [List.length_append, List.length_take, List.length_drop]; omega
  have hWl : (x.a.take s.regs.r11.toBitVec.toNat).length = s.regs.r11.toBitVec.toNat := by
    rw [List.length_take]; omega
  have hi1 := inc_toNat s.regs.r11.toBitVec (by omega)
  have hlen' : s.regs.r11.toBitVec.toNat <
      (x.a.take (s.regs.r11.toBitVec.toNat + 1) ++ x.q.drop (s.regs.r11.toBitVec.toNat + 1)).length := by
    simp only [List.length_append, List.length_take, List.length_drop]; omega
  rw [← hdi, ← hr8, ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r11.toBitVec x.a hjl,
    ConLecheX86.WordArrays.words_splitB _ s.regs.r11.toBitVec _ hlen, Pilot.out_take _ _ hWl, Pilot.out_drop _ _ hWl]
  xrun hk
  ·
    rename_i hlt
    have hlt' := ult_true hlt
    rw [hi1, hcn] at hlt'
    xcut .cLoop
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hL, hdi, hcx, by rw [hi1]; omega⟩
    · rw [hdi, hr8] at hm
      rw [hi1, ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r11.toBitVec x.a hjl,
        ConLecheX86.WordArrays.words_splitB _ s.regs.r11.toBitVec _ hlen', take_succ_getD _ hjl,
        Pilot.new_take _ _ _ hWl, Pilot.new_getD _ _ _ hWl, Pilot.new_drop _ _ _ hWl]
      xsep hm
    · rw [hi1]; omega
  ·
    rename_i hge
    have hge' := ult_false hge
    rw [hi1, hcn] at hge'
    xcut .qzLoop
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hL, hdi, hcx, by rw [hi1]; omega, by rw [hi1]; omega⟩
    · rw [hdi, hr8] at hm
      rw [hi1, show s.regs.r11.toBitVec.toNat + 1 - x.mw = 0 by omega, List.replicate_zero, List.append_nil,
        show x.mw = s.regs.r11.toBitVec.toNat + 1 by omega,
        ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r11.toBitVec x.a hjl,
        ConLecheX86.WordArrays.words_splitB _ s.regs.r11.toBitVec _ hlen', take_succ_getD _ hjl,
        Pilot.new_take _ _ _ hWl, Pilot.new_getD _ _ _ hWl, Pilot.new_drop _ _ _ hWl]
      xsep hm
    · omega

theorem r_qzLoop {k : Nat} (hk : XInfixAt code k) (x : DivArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natDivC.Outcome 0 x R ra t) .qzLoop := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hL, hdi, hcx, hjm, hjl⟩ := hpre
  obtain ⟨ha53, hb53, hb1, haq, hbr, hq53, hr53, hca, hcb, hra, hrb, hwq, hwr⟩ := id hF
  obtain ⟨hdx, hsi, hr8, hr9, hr10, hb2, hba⟩ := id hL
  have hmw : x.mw = x.a.length - x.b.length + 1 := rfl
  have hwQ : X86WP.WrOK s.regs.r8.toBitVec (8 * x.q.length) := hr8 ▸ hwq
  have hsn : s.regs.rsi.toBitVec.toNat = x.a.length := by rw [hsi]; exact toNat_ofNat_lt (by omega)
  have hWl : (x.a.take x.mw ++ List.replicate (s.regs.r11.toBitVec.toNat - x.mw) 0#64).length =
      s.regs.r11.toBitVec.toNat := by
    rw [List.length_append, List.length_take, List.length_replicate]; omega
  have hlen : s.regs.r11.toBitVec.toNat <
      ((x.a.take x.mw ++ List.replicate (s.regs.r11.toBitVec.toNat - x.mw) 0#64) ++
        x.q.drop s.regs.r11.toBitVec.toNat).length := by
    rw [List.length_append, hWl, List.length_drop]; omega
  have hi1 := inc_toNat s.regs.r11.toBitVec (by omega)
  have hrep : x.a.take x.mw ++ List.replicate (s.regs.r11.toBitVec.toNat + 1 - x.mw) 0#64 =
      (x.a.take x.mw ++ List.replicate (s.regs.r11.toBitVec.toNat - x.mw) 0#64) ++ [0#64] := by
    rw [show s.regs.r11.toBitVec.toNat + 1 - x.mw = (s.regs.r11.toBitVec.toNat - x.mw) + 1 by omega,
      List.replicate_succ', List.append_assoc]
  have hlen' : s.regs.r11.toBitVec.toNat <
      (((x.a.take x.mw ++ List.replicate (s.regs.r11.toBitVec.toNat - x.mw) 0#64) ++ [0#64]) ++
        x.q.drop (s.regs.r11.toBitVec.toNat + 1)).length := by
    rw [List.length_append, List.length_append, hWl, List.length_drop, List.length_singleton]; omega
  rw [← hr8, ConLecheX86.WordArrays.words_splitB _ s.regs.r11.toBitVec _ hlen, Pilot.out_take _ _ hWl,
    Pilot.out_drop _ _ hWl]
  xrun hk
  ·
    rename_i hlt
    have hlt' := ult_true hlt
    rw [hi1, hsn] at hlt'
    xcut .qzLoop
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hL, hdi, hcx, by rw [hi1]; omega, by rw [hi1]; omega⟩
    · rw [hr8] at hm
      rw [hi1, hrep, ConLecheX86.WordArrays.words_splitB _ s.regs.r11.toBitVec _ hlen',
        Pilot.new_take _ _ _ hWl, Pilot.new_getD _ _ _ hWl, Pilot.new_drop _ _ _ hWl]
      xsep hm
    · rw [hi1]; omega
  ·
    rename_i hge _
    have hge' := ult_false hge
    rw [hi1, hsn] at hge'
    have hdi' : s.regs.rdi.toBitVec + s.regs.rcx.toBitVec * 8#64 = x.pa + BitVec.ofNat 64 (8 * x.mw) := by
      rw [hdi, hcx, ConLecheX86.WordArrays.ofNat_mul8]
    xcut .tLoop
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hL, hdi', hcx, by show 0 + 1 < x.b.length; omega⟩
    · rw [hr8, a_split x (by omega)] at hm
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.take_zero, List.drop_zero, List.nil_append]
      rw [qbuf, show x.a.length = s.regs.r11.toBitVec.toNat + 1 by omega, hrep,
        ConLecheX86.WordArrays.words_splitB _ s.regs.r11.toBitVec _ hlen',
        Pilot.new_take _ _ _ hWl, Pilot.new_getD _ _ _ hWl, Pilot.new_drop _ _ _ hWl]
      xsep hm
    · omega

theorem r_tLoop {k : Nat} (hk : XInfixAt code k) (x : DivArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natDivC.Outcome 0 x R ra t) .tLoop := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hL, hdi, hcx, hj⟩ := hpre
  obtain ⟨ha53, hb53, hb1, haq, hbr, hq53, hr53, hca, hcb, hra, hrb, hwq, hwr⟩ := id hF
  obtain ⟨hdx, hsi, hr8, hr9, hr10, hb2, hba⟩ := id hL
  have hmw : x.mw = x.a.length - x.b.length + 1 := rfl
  have hDl : (x.a.drop x.mw).length = x.b.length - 1 := by rw [List.length_drop]; omega
  have hrA : X86WP.RdOK s.regs.rdi.toBitVec (8 * (x.a.drop x.mw).length) := by
    rw [hdi]
    refine hra.within ?_
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega
  have hwR : X86WP.WrOK s.regs.r9.toBitVec (8 * x.r.length) := hr9 ▸ hwr
  have hcn : s.regs.rcx.toBitVec.toNat = x.mw := by rw [hcx]; exact toNat_ofNat_lt (by omega)
  have hbn : s.regs.r10.toBitVec.toNat = x.b.length := by rw [hr10]; exact toNat_ofNat_lt (by omega)
  have hjl : s.regs.r11.toBitVec.toNat < (x.a.drop x.mw).length := by omega
  have hWl : ((x.a.drop x.mw).take s.regs.r11.toBitVec.toNat).length = s.regs.r11.toBitVec.toNat := by
    rw [List.length_take]; omega
  have hlen : s.regs.r11.toBitVec.toNat <
      ((x.a.drop x.mw).take s.regs.r11.toBitVec.toNat ++ x.r.drop s.regs.r11.toBitVec.toNat).length := by
    rw [List.length_append, hWl, List.length_drop]; omega
  have hi1 := inc_toNat s.regs.r11.toBitVec (by omega)
  have hi2 : (s.regs.r11.toBitVec + 2#64).toNat = s.regs.r11.toBitVec.toNat + 2 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hlen' : s.regs.r11.toBitVec.toNat <
      ((x.a.drop x.mw).take (s.regs.r11.toBitVec.toNat + 1) ++ x.r.drop (s.regs.r11.toBitVec.toNat + 1)).length := by
    rw [List.length_append, List.length_take, List.length_drop]; omega
  rw [← hdi, ← hr9, ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r11.toBitVec _ hjl,
    ConLecheX86.WordArrays.words_splitB _ s.regs.r11.toBitVec _ hlen, Pilot.out_take _ _ hWl, Pilot.out_drop _ _ hWl]
  xrun hk
  ·
    rename_i hlt
    have hlt' := ult_true hlt
    rw [hi2, hbn] at hlt'
    xcut .tLoop
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hL, hdi, hcx, by rw [hi1]; omega⟩
    · rw [hdi, hr9] at hm
      rw [hi1, ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r11.toBitVec (x.a.drop x.mw) hjl,
        ConLecheX86.WordArrays.words_splitB _ s.regs.r11.toBitVec _ hlen', take_succ_getD _ hjl,
        Pilot.new_take _ _ _ hWl, Pilot.new_getD _ _ _ hWl, Pilot.new_drop _ _ _ hWl]
      xsep hm
    · rw [hi1]; omega
  ·
    rename_i hge
    have hge' := ult_false hge
    rw [hi2, hbn] at hge'
    have hj1 : s.regs.r11.toBitVec.toNat + 1 = x.b.length - 1 := by omega
    have hr : x.r.drop (s.regs.r11.toBitVec.toNat + 1) =
        x.r.getD (s.regs.r11.toBitVec.toNat + 1) 0#64 :: x.r.getD (s.regs.r11.toBitVec.toNat + 2) 0#64 ::
          x.r.drop (x.b.length + 1) := by
      rw [List.drop_eq_getElem_cons (by omega : s.regs.r11.toBitVec.toNat + 1 < x.r.length),
        List.drop_eq_getElem_cons (by omega : s.regs.r11.toBitVec.toNat + 1 + 1 < x.r.length),
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem (by omega), show x.b.length + 1 = s.regs.r11.toBitVec.toNat + 1 + 1 + 1 by omega]
      rfl
    have ep : s.regs.r9.toBitVec + s.regs.r11.toBitVec * 8#64 + 8#64 =
        s.regs.r9.toBitVec + (s.regs.r11.toBitVec + 1#64) * 8#64 := by
      rw [BitVec.add_mul, BitVec.add_assoc]; rfl
    rw [hr, pointsToWords64_cons, pointsToWords64_cons, ep]
    xrun hk
    have hc : (s.regs.rcx.toBitVec <<< 6).toNat = 64 * x.mw := by rw [shl6_toNat _ (by omega), hcn]
    have hst := qv_rv_start x.a x.b x.mw hcb (by omega)
    have hD : x.a.drop x.mw = (x.a.drop x.mw).take s.regs.r11.toBitVec.toNat ++
        [(x.a.drop x.mw).getD s.regs.r11.toBitVec.toNat 0#64] := by
      rw [← take_succ_getD _ hjl, List.take_of_length_le (by omega)]
    have hrb' : rbuf x (x.a.drop x.mw ++ [0#64, 0#64]) = (x.a.drop x.mw).take s.regs.r11.toBitVec.toNat ++
        ((x.a.drop x.mw).getD s.regs.r11.toBitVec.toNat 0#64 :: 0#64 :: 0#64 :: x.r.drop (x.b.length + 1)) := by
      unfold rbuf
      conv => lhs; rw [hD]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have e8 : BitVec.ofNat 64 (8 * s.regs.r11.toBitVec.toNat) = s.regs.r11.toBitVec * 8#64 := by
      rw [← ConLecheX86.WordArrays.ofNat_mul8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    xcut .bit (x.a.take x.mw ++ List.replicate (x.a.length - x.mw) 0#64) (x.a.drop x.mw ++ [0#64, 0#64])
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hL, ?_, ?_, ?_, ?_, ?_⟩
      · show (s.regs.rcx.toBitVec <<< 6).toNat ≤ 64 * x.a.length
        omega
      · rw [List.length_append, List.length_take, List.length_replicate]; omega
      · rw [List.length_append, hDl]; show x.b.length - 1 + 2 = _; omega
      · show natOfWords _ = qv x.A x.B (s.regs.rcx.toBitVec <<< 6).toNat
        rw [hc, hst.1, natOfWords_append, natOfWords_replicate_zero, Nat.mul_zero, Nat.add_zero]
      · show natOfWords _ = rv x.A x.B (s.regs.rcx.toBitVec <<< 6).toNat
        rw [hc, hst.2, natOfWords_append]
        show _ + _ * natOfWords (List.replicate 2 0#64) = _
        rw [natOfWords_replicate_zero, Nat.mul_zero, Nat.add_zero]
    · have e24 : x.pr + s.regs.r11.toBitVec * 8#64 + 8#64 + 16#64 =
          x.pr + s.regs.r11.toBitVec * 8#64 + 8#64 + 8#64 + 8#64 := by
        rw [BitVec.add_assoc (x.pr + s.regs.r11.toBitVec * 8#64 + 8#64) 8#64 8#64]; rfl
      rw [← ep, hdi, hr9, e24] at hm
      rw [a_split x (by omega), hrb', ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r11.toBitVec (x.a.drop x.mw) hjl,
        ConLecheX86.WordArrays.pointsToWords64_append, hWl, e8, pointsToWords64_cons, pointsToWords64_cons,
        pointsToWords64_cons]
      xsep hm
    · show 2 ^ 60 * (s.regs.rcx.toBitVec <<< 6).toNat + 2 ^ 55 <
        2 ^ 60 * (64 * x.a.length) + 2 ^ 56 + (2 ^ 54 - s.regs.r11.toBitVec.toNat)
      rw [hc]; omega

end ConLecheX86.Prove.Nat.Divmod
