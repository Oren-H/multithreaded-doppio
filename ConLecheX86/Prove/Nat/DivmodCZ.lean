import ConLecheX86.Prove.Nat.DivmodCuts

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

theorem r_cLoop {k : Nat} (hk : XInfixAt code k) (x : DivArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natDivC.Outcome 0 x R ra t) .cLoop := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hL, hdi, hj⟩ := hpre
  obtain ⟨ha53, hb53, hb1, haq, hbr, hq53, hr53, hca, hcb, hra, hrb, hwq, hwr⟩ := id hF
  obtain ⟨hdx, hsi, hr8, hr9, hr10, hb2, hba⟩ := id hL
  have hrA : X86WP.RdOK s.regs.rdi.toBitVec (8 * x.a.length) := hdi ▸ hra
  have hwQ : X86WP.WrOK s.regs.r8.toBitVec (8 * x.q.length) := hr8 ▸ hwq
  have hrS' : X86WP.RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hrS
  have hsn : s.regs.rsi.toBitVec.toNat = x.a.length := by rw [hsi]; exact toNat_ofNat_lt (by omega)
  rw [← hdi, ← hr8]
  xrun hk
  ·
    rename_i hlt'
    have hjl := ult_true hlt'
    rw [hsn] at hjl
    have hlen : s.regs.r11.toBitVec.toNat <
        (x.a.take s.regs.r11.toBitVec.toNat ++ x.q.drop s.regs.r11.toBitVec.toNat).length := by
      simp only [List.length_append, List.length_take, List.length_drop]; omega
    have hWl : (x.a.take s.regs.r11.toBitVec.toNat).length = s.regs.r11.toBitVec.toNat := by
      rw [List.length_take]; omega
    rw [ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r11.toBitVec x.a hjl,
      ConLecheX86.WordArrays.words_splitB _ s.regs.r11.toBitVec _ hlen,
      Pilot.out_take _ _ hWl, Pilot.out_drop _ _ hWl]
    have hi1 : (s.regs.r11.toBitVec + 1#64).toNat = s.regs.r11.toBitVec.toNat + 1 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    xrun hk
    xcut .cLoop
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hL, hdi, by rw [hi1]; omega⟩
    · rw [hdi, hr8] at hm
      rw [hi1, ConLecheX86.WordArrays.wordsRO_splitB _ s.regs.r11.toBitVec x.a hjl]
      have hlen' : s.regs.r11.toBitVec.toNat <
          (x.a.take (s.regs.r11.toBitVec.toNat + 1) ++ x.q.drop (s.regs.r11.toBitVec.toNat + 1)).length := by
        simp only [List.length_append, List.length_take, List.length_drop]; omega
      rw [ConLecheX86.WordArrays.words_splitB _ s.regs.r11.toBitVec _ hlen', take_succ_getD _ hjl,
        Pilot.new_take _ _ _ hWl, Pilot.new_getD _ _ _ hWl, Pilot.new_drop _ _ _ hWl]
      xsep hm
    · rw [hi1]; omega
  ·
    rename_i hge _
    have hjl := ult_false hge
    rw [hsn] at hjl
    have hj' : s.regs.r11.toBitVec.toNat = x.a.length := by omega
    xcut .zLoop
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hL, by simp⟩
    · rw [hj', List.take_of_length_le (Nat.le_refl _), hdi, hr8] at hm
      simp only [qbuf, List.drop_zero, List.nil_append]
      exact hm
    · omega

theorem r_zLoop {k : Nat} (hk : XInfixAt code k) (x : DivArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natDivC.Outcome 0 x R ra t) .zLoop := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hL, hj⟩ := hpre
  obtain ⟨ha53, hb53, hb1, haq, hbr, hq53, hr53, hca, hcb, hra, hrb, hwq, hwr⟩ := id hF
  obtain ⟨hdx, hsi, hr8, hr9, hr10, hb2, hba⟩ := id hL
  have hwR : X86WP.WrOK s.regs.r9.toBitVec (8 * x.r.length) := hr9 ▸ hwr
  have hrS' : X86WP.RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hrS
  have hsn : s.regs.rsi.toBitVec.toNat = x.a.length := by rw [hsi]; exact toNat_ofNat_lt (by omega)
  have hbn : s.regs.r10.toBitVec.toNat = x.b.length := by rw [hr10]; exact toNat_ofNat_lt (by omega)
  rw [← hr9]
  xrun hk
  ·
    rename_i hle
    have hjl := ult_false hle
    rw [hbn] at hjl
    have hlen : s.regs.r11.toBitVec.toNat <
        (List.replicate s.regs.r11.toBitVec.toNat 0#64 ++ x.r.drop s.regs.r11.toBitVec.toNat).length := by
      simp only [List.length_append, List.length_replicate, List.length_drop]; omega
    have hWl : (List.replicate s.regs.r11.toBitVec.toNat 0#64).length = s.regs.r11.toBitVec.toNat :=
      List.length_replicate
    rw [ConLecheX86.WordArrays.words_splitB _ s.regs.r11.toBitVec _ hlen,
      Pilot.out_take _ _ hWl, Pilot.out_drop _ _ hWl]
    have hi1 : (s.regs.r11.toBitVec + 1#64).toNat = s.regs.r11.toBitVec.toNat + 1 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    xrun hk
    xcut .zLoop
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hL, by rw [hi1]; omega⟩
    · rw [hr9] at hm
      rw [hi1]
      have hlen' : s.regs.r11.toBitVec.toNat <
          (List.replicate (s.regs.r11.toBitVec.toNat + 1) 0#64 ++
            x.r.drop (s.regs.r11.toBitVec.toNat + 1)).length := by
        simp only [List.length_append, List.length_replicate, List.length_drop]; omega
      rw [ConLecheX86.WordArrays.words_splitB _ s.regs.r11.toBitVec _ hlen', List.replicate_succ',
        Pilot.new_take _ _ _ hWl, Pilot.new_getD _ _ _ hWl, Pilot.new_drop _ _ _ hWl]
      xsep hm
    · rw [hi1]; omega
  ·
    rename_i hgt _ _
    have hjl := ult_true hgt
    rw [hbn] at hjl
    have hj' : s.regs.r11.toBitVec.toNat = x.b.length + 1 := by omega
    have hc : (s.regs.rsi.toBitVec <<< 6).toNat = 64 * x.a.length := by
      rw [shl6_toNat _ (by omega), hsn]
    xcut .bit x.a (List.replicate (x.b.length + 1) 0#64)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hrS⟩, hF, hL, ?_, rfl, List.length_replicate, ?_, ?_⟩
      · show (s.regs.rsi.toBitVec <<< 6).toNat ≤ 64 * x.a.length
        omega
      · show natOfWords x.a = qv x.A x.B (s.regs.rsi.toBitVec <<< 6).toNat
        rw [hc]; exact (qv_top _ _ _ (natOfWords_lt x.a)).symm
      · show natOfWords (List.replicate (x.b.length + 1) 0#64) = rv x.A x.B (s.regs.rsi.toBitVec <<< 6).toNat
        rw [hc, natOfWords_replicate_zero, rv_top _ _ _ (natOfWords_lt x.a)]
    · rw [hj', hr9] at hm
      simp only [rbuf]
      exact hm
    · show 2 ^ 60 * (s.regs.rsi.toBitVec <<< 6).toNat + 2 ^ 55 <
        2 ^ 60 * (64 * x.a.length) + 2 ^ 56 + (2 ^ 54 - s.regs.r11.toBitVec.toNat)
      rw [hc]; omega

end ConLecheX86.Prove.Nat.Divmod
