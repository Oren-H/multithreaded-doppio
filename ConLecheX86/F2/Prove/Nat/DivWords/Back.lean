import ConLecheX86.F2.Prove.Nat.DivWords.Addr
import ConLecheX86.Prove.Nat.DivmodStrip

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86 ConLecheX86.Limbs ConLecheX86.Pilot
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Nat.DivWords

open ConLecheX86.Prove.Nat ConLecheX86.Prove.Nat.Divmod

/-- The carry mask taken from the word above is the carry added to it. -/
theorem sub_mask (v : BitVec 64) (c : Bool) : v - ConLecheX86.Prove.Nat.mask c = v + BitVec.ofNat 64 c.toNat := by
  cases c
  · simp [ConLecheX86.Prove.Nat.mask]
  · show v - BitVec.allOnes 64 = v + 1#64
    rw [BitVec.sub_eq_add_neg]; congr 1

/-- The word above is 0: no add-back is left. -/
theorem Mid.zero {U b W : List (BitVec 64)} {g x : BitVec 64} {m : Nat} (h : Mid U b W g x m) (hx : x = 0#64) : Mid U b W g 0#64 0 := by
  have h0 : m = 0 := (short_word h.two).mp (h.top.symm.trans hx)
  subst h0; subst hx
  exact h

/-! ## The digit written, the window one place lower -/

/-- The window's end, one place lower. -/
theorem end_down (x : DivArgs) (j : Nat) : endA x (winA x (j + 1)) - 8#64 = endA x (winA x j) := by
  rw [endA, endA, winA, winA, Nat.mul_add, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 (8 * x.b.length) = N; generalize BitVec.ofNat 64 (8 * j) = J; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- From the end of the lowest window back to the buffer's start. -/
theorem end_home (p M : BitVec 64) : p + M * 8#64 - ((M + BitVec.ofNat 64 1) * 8#64 - 8#64) = p := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- The window with the digit `g` in its top word is the next window and one digit more above it. -/
theorem win_down (x : DivArgs) {j : Nat} (Q W : List (BitVec 64)) (g : BitVec 64) (_hW : W.length = x.b.length) (hb : 2 ≤ x.b.length) (hj : j + 1 < x.mw) (hba : x.b.length ≤ x.a.length) :
    (x.pq ↦₆₄* x.a.take (j + 1)) ∗ (((winA x (j + 1) ↦₆₄* W.take (x.b.length - 1)) ∗ ((endA x (winA x (j + 1)) - 8#64) ↦₆₄ g)) ∗ (endA x (winA x (j + 1)) ↦₆₄* above x (j + 1) Q)) =
      Win x j (g :: Q) (low x j W) := by
  have hmw : x.mw = x.a.length - x.b.length + 1 := rfl
  have hja : j < x.a.length := by lia
  obtain ⟨n', hn'⟩ : ∃ n', x.b.length = n' + 1 := ⟨x.b.length - 1, by lia⟩
  have hl : (x.a.take j).length = j := by rw [List.length_take]; lia
  have e1 : winA x j + 8#64 = winA x (j + 1) := by
    rw [winA, winA, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  have e2 : endA x (winA x (j + 1)) - 8#64 = endA x (winA x j) := by
    rw [← e1, endA, endA]; generalize BitVec.ofNat 64 (8 * x.b.length) = N; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : endA x (winA x j) + 8#64 = endA x (winA x (j + 1)) := by rw [← e2, BitVec.sub_add_cancel]
  have hlow : low x j W = x.a.getD j 0#64 :: W.take (x.b.length - 1) := by
    simp only [low, dvd, hn', List.take_succ_cons, Nat.add_sub_cancel]
  have hab : above x j (g :: Q) = g :: above x (j + 1) Q := by
    simp only [above]
    rw [show x.mw - 1 - j = (x.mw - 1 - (j + 1)) + 1 by lia, List.take_succ_cons, List.cons_append]
  rw [Win, hlow, hab, e2, take_succ_getD _ hja, ConLecheX86.WordArrays.pointsToWords64_append, hl]
  simp only [X86WP.Heap.pointsToWords64_cons, X86WP.Heap.pointsToWords64_nil, SepProp.sepConj_emp]
  rw [show x.pq + BitVec.ofNat 64 (8 * j) = winA x j from rfl, e1, e3]
  generalize endA x (winA x j) = A1
  generalize endA x (winA x (j + 1)) = A2
  generalize winA x (j + 1) = A3
  generalize winA x j = A4
  ac_rfl

/-- The same behind the last digit: the whole buffer. -/
theorem win_last (x : DivArgs) (Q W : List (BitVec 64)) (g : BitVec 64) (hW : W.length = x.b.length) (hb : 2 ≤ x.b.length) (_hba : x.b.length ≤ x.a.length) :
    (x.pq ↦₆₄* x.a.take 0) ∗ (((winA x 0 ↦₆₄* W.take (x.b.length - 1)) ∗ ((endA x (winA x 0) - 8#64) ↦₆₄ g)) ∗ (endA x (winA x 0) ↦₆₄* above x 0 Q)) =
      (x.pq ↦₆₄* qLast x (g :: Q) W) := by
  have hmw : x.mw = x.a.length - x.b.length + 1 := rfl
  obtain ⟨n', hn'⟩ : ∃ n', x.b.length = n' + 1 := ⟨x.b.length - 1, by lia⟩
  have hl : (W.take (x.b.length - 1)).length = x.b.length - 1 := by rw [List.length_take]; lia
  have e0 : winA x 0 = x.pq := BitVec.add_zero _
  have e2 : x.pq + BitVec.ofNat 64 (8 * (x.b.length - 1)) = endA x x.pq - 8#64 := by
    rw [endA, hn', Nat.add_sub_cancel, Nat.mul_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 (8 * n') = N; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : endA x x.pq - 8#64 + 8#64 = endA x x.pq := BitVec.sub_add_cancel _ _
  have hab : (g :: Q).take x.mw ++ x.q.drop x.a.length = g :: above x 0 Q := by
    simp only [above]
    rw [show x.mw = (x.mw - 1 - 0) + 1 by lia, List.take_succ_cons, List.cons_append]; rfl
  rw [e0, qLast, hab, ConLecheX86.WordArrays.pointsToWords64_append x.pq (W.take (x.b.length - 1)), hl, e2]
  simp only [List.take_zero, X86WP.Heap.pointsToWords64_cons, X86WP.Heap.pointsToWords64_nil, SepProp.emp_sepConj]
  rw [e3]
  ac_rfl

variable [XHost]

/-- **One word of the add-back.** -/
theorem r_add {k0 : Nat} (hk : XInfixAt code k0) (x : DivArgs) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (Q Rl W : List (BitVec 64)) (u k : Nat) :
    (cuts x R ra t).Region (natDivC.Outcome 8 x R ra t) (.add j Q Rl W u k) := by
  xenter hk
  obtain ⟨hA, hsp, hM, hnz, hkn, hr9, hr11⟩ := hpre
  have hF := hA.facts
  obtain ⟨ha53, hb53, hb1, haq, hbr, hq53, hr53, hca, hcb, hra, hrb, hwq, hwr⟩ := id hF
  have hBpos : 0 < x.B := strip_B_pos x hb1 hcb
  have hWl : (addLoop W x.b k).1.length = k := addLoop_length _ _ _
  have hlen : k < ((addLoop W x.b k).1 ++ W.drop k).length := by
    rw [List.length_append, hWl, List.length_drop, hM.len]; lia
  have ab : s.regs.rdi.toBitVec + s.regs.r9.toBitVec * 8#64 = x.pb + BitVec.ofNat 64 k * 8#64 := by rw [hA.rdi, hr9]; exact idx_addr x _ k
  have aw : s.regs.r8.toBitVec + s.regs.r9.toBitVec * 8#64 = winA x j + BitVec.ofNat 64 k * 8#64 := by rw [hA.r8, hr9]; exact idx_addr x _ k
  have rb := b_cell hF hkn
  have ww := w_cell hF hA.lt hA.le hkn
  have rw' := X86WP.RdOK.of_wr ww
  have rn : X86WP.RdOK s.regs.rsi.toBitVec 8 := by
    rw [hA.rsi]; have := (X86WP.RdOK.of_wr hwr).sub 0 8 (by lia); simpa using this
  have hc : (s.regs.r11.toBitVec != 0#64) = (addLoop W x.b k).2 := by rw [hr11, ConLecheX86.Prove.Nat.mask_ne]
  simp only [DMem, Win, Cells]
  rw [ConLecheX86.WordArrays.wordsRO_split x.pb x.b k hkn, ConLecheX86.WordArrays.words_split (winA x j) _ k hlen,
    Pilot.out_take _ _ hWl, Pilot.out_drop _ _ hWl, sub_cell_getD _ _ hWl, ← ab, ← aw, ← hA.rsi]
  rw [← ab] at rb
  rw [← aw] at ww rw'
  have hcar : (-s.regs.r11.toBitVec - -s.regs.r11.toBitVec - BitVec.ofNat 64 (X86WP.Flags.adc (x.b.getD k 0#64) (W.getD k 0#64) (s.regs.r11.toBitVec != 0#64)).cf.toNat) =
      ConLecheX86.Prove.Nat.mask (addLoop W x.b (k + 1)).2 := by
    rw [ConLecheX86.Prove.Nat.sbb_self', ConLecheX86.Pilot.adc_cf, hc]; rfl
  have hword : (addLoop W x.b k).1 ++ [x.b.getD k 0#64 + W.getD k 0#64 + BitVec.ofNat 64 (s.regs.r11.toBitVec != 0#64).toNat] = (addLoop W x.b (k + 1)).1 := by
    rw [addLoop_succ_fst, ConLecheX86.Pilot.adc_val, hc]
  have hmem' : ∀ (v : BitVec 64) (W' : List (BitVec 64)), (addLoop W x.b k).1 ++ [v] = W' → (((s.regs.r8.toBitVec + s.regs.r9.toBitVec * 8#64) ↦₆₄ v) ∗ ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (below t ∗
      (((x.pa ↦₆₄ᵣ* x.a) ∗ (((x.pb ↦₆₄ᵣ* x.b.take k) ∗ (((s.regs.rdi.toBitVec + s.regs.r9.toBitVec * 8#64) ↦₆₄ᵣ x.b.getD k 0#64) ∗
        ((s.regs.rdi.toBitVec + s.regs.r9.toBitVec * 8#64 + 8#64) ↦₆₄ᵣ* x.b.drop (k + 1)))) ∗ (((x.pq ↦₆₄* x.a.take j) ∗ (((winA x j ↦₆₄* (addLoop W x.b k).1) ∗
          ((s.regs.r8.toBitVec + s.regs.r9.toBitVec * 8#64 + 8#64) ↦₆₄* W.drop (k + 1))) ∗ (endA x (winA x j) ↦₆₄* above x j Q))) ∗
            ((s.regs.rsi.toBitVec ↦₆₄ BitVec.ofNat 64 x.b.length) ∗ (((s.regs.rsi.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 (j + 1)) ∗ (((s.regs.rsi.toBitVec + 16#64) ↦₆₄ BitVec.ofNat 64 x.mw) ∗
              ((s.regs.rsi.toBitVec + 24#64) ↦₆₄* x.r.drop 3))))))) ∗ R)))) = DMem x R ra t j Q (W' ++ W.drop (k + 1)) (below t) := fun v W' hW' => by
    subst hW'
    have hl' : k < ((addLoop W x.b k).1 ++ [v] ++ W.drop (k + 1)).length := by
      simp only [List.length_append, hWl, List.length_singleton, List.length_drop]; lia
    simp only [DMem, Win, Cells]
    rw [ConLecheX86.WordArrays.wordsRO_split x.pb x.b k hkn, ConLecheX86.WordArrays.words_split (winA x j) _ k hl',
      Pilot.new_take _ _ _ hWl, Pilot.new_getD _ _ _ hWl, Pilot.new_drop _ _ _ hWl, ← ab, ← aw, ← hA.rsi]
    ac_rfl
  have hback := hM.back hBpos hnz
  have hrcx : s.regs.rcx.toBitVec + 1#64 - 1#64 = s.regs.rcx.toBitVec := BitVec.add_sub_cancel _ _
  rw [hrcx] at hback
  xrun hk
  ·
    rename_i hne
    have hk1 : k + 1 < x.b.length := by
      refine Nat.lt_of_le_of_ne hkn fun h => ?_
      have := (idx_zero x hkn hb53).mpr h
      rw [hr9, idx_succ, this] at hne
      exact absurd hne (by decide)
    xcut (.add j Q Rl W u (k + 1))
    · exact ⟨⟨hA.saved, hA.df, hA.kept, hA.stk, hA.facts, hA.two, hA.le, hA.lt, hA.dig, hA.rdi, hA.r8, hA.rsi⟩, hsp, hM, hnz, hk1,
        by show s.regs.r9.toBitVec + 1#64 = _; rw [hr9, idx_succ], hcar⟩
    · rw [← hmem' _ _ hword]; exact hm
    · lia
  ·
    rename_i h0 hx
    have hk1 : k + 1 = x.b.length := (idx_zero x hkn hb53).mp (by rw [← idx_succ, ← hr9]; exact h0)
    rw [hcar, hk1] at hx
    have hW' : (addLoop W x.b (k + 1)).1 ++ W.drop (k + 1) = (addLoop W x.b x.b.length).1 := by
      rw [hk1, List.drop_of_length_le (by rw [hM.len]; exact Nat.le_refl _), List.append_nil]
    xcut (.right j Q Rl (addLoop W x.b x.b.length).1)
    · exact ⟨⟨hA.saved, hA.df, hA.kept, hA.stk, hA.facts, hA.two, hA.le, hA.lt, hA.dig, hA.rdi, hA.r8, hA.rsi⟩, hsp,
        hback.1.zero (by rw [← sub_mask, hx, BitVec.sub_self])⟩
    · rw [← hW', ← hmem' _ _ hword]; exact hm
    · lia
  ·
    have h0 : s.regs.r9.toBitVec + 1#64 = 0#64 := by assumption
    have hx := ‹(s.regs.r10.toBitVec == _) = false›
    have hk1 : k + 1 = x.b.length := (idx_zero x hkn hb53).mp (by rw [← idx_succ, ← hr9]; exact h0)
    rw [hcar, hk1] at hx
    have hW' : (addLoop W x.b (k + 1)).1 ++ W.drop (k + 1) = (addLoop W x.b x.b.length).1 := by
      rw [hk1, List.drop_of_length_le (by rw [hM.len]; exact Nat.le_refl _), List.append_nil]
    have hcar' := hcar
    rw [hk1] at hcar'
    have hx' : s.regs.r10.toBitVec + BitVec.ofNat 64 (addLoop W x.b x.b.length).2.toNat ≠ 0#64 := by
      rw [← sub_mask]; intro h; rw [BitVec.sub_eq_iff_eq_add, BitVec.zero_add] at h; rw [h] at hx; simp at hx
    have hcnt := (hback.1.back hBpos hx').2
    xcut (.add j Q Rl (addLoop W x.b x.b.length).1 (u - (addLoop W x.b x.b.length).2.toNat) 0)
    · refine ⟨⟨hA.saved, hA.df, hA.kept, hA.stk, hA.facts, hA.two, hA.le, hA.lt, hA.dig, hA.rdi, hA.r8, hA.rsi⟩, hsp, ?_, ?_, by lia, ?_, rfl⟩
      · rw [hcar', sub_mask]; exact hback.1
      · show s.regs.r10.toBitVec - _ ≠ _
        rw [hcar', sub_mask]; exact hx'
      · show s.regs.r9.toBitVec + 1#64 - BitVec.ofNat 64 x.b.length = _
        rw [h0]
    · rw [show (addLoop (addLoop W x.b x.b.length).1 x.b 0).1 ++ (addLoop W x.b x.b.length).1.drop 0 = (addLoop W x.b x.b.length).1 from rfl, ← hW', ← hmem' _ _ hword]
      exact hm
    · show 2 ^ 130 * (j + 1) + 2 ^ 60 * ((s.regs.rcx.toBitVec - 1#64).toNat + 1) + (x.b.length - 0) < _
      lia

/-- **The digit takes its place**: on to the next, or to the remainder's way home. -/
theorem r_right {k0 : Nat} (hk : XInfixAt code k0) (x : DivArgs) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (Q Rl W : List (BitVec 64)) :
    (cuts x R ra t).Region (natDivC.Outcome 8 x R ra t) (.right j Q Rl W) := by
  xenter hk
  obtain ⟨hA, hsp, hM⟩ := hpre
  have hF := hA.facts
  obtain ⟨ha53, hb53, hb1, haq, hbr, hq53, hr53, hca, hcb, hra, hrb, hwq, hwr⟩ := id hF
  have hBpos : 0 < x.B := strip_B_pos x hb1 hcb
  have h2 := hA.two
  have hle := hA.le
  have hlt := hA.lt
  have hWl := hM.len
  have hmw : x.mw = x.a.length - x.b.length + 1 := rfl
  obtain ⟨m', hm'⟩ : ∃ m', x.b.length = m' + 1 := ⟨x.b.length - 1, by lia⟩
  have hD := Digits.step hBpos (by lia : j < x.a.length) hA.dig hWl hM.ge hM.left
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hD
  have ew : winA x j + BitVec.ofNat 64 (x.b.length - 1) * 8#64 = s.regs.r8.toBitVec - 8#64 := by
    rw [hA.r8, endA, ← ConLecheX86.WordArrays.ofNat_mul8 x.b.length, hm', BitVec.ofNat_add, Nat.add_sub_cancel]
    generalize BitVec.ofNat 64 m' = M; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have ww := w_cell hF hA.lt hA.le (k := x.b.length - 1) (by lia)
  rw [ew] at ww
  have rw' := X86WP.RdOK.of_wr ww
  have wr : ∀ i, i < 3 → X86WP.WrOK (s.regs.rsi.toBitVec + BitVec.ofNat 64 (8 * i)) 8 := fun i hi => by rw [hA.rsi]; exact hwr.sub (8 * i) 8 (by lia)
  have w8 : X86WP.WrOK (s.regs.rsi.toBitVec + 8#64) 8 := wr 1 (by decide)
  have r8 := X86WP.RdOK.of_wr w8
  have r16 : X86WP.RdOK (s.regs.rsi.toBitVec + 16#64) 8 := X86WP.RdOK.of_wr (wr 2 (by decide))
  have r0 : X86WP.RdOK s.regs.rsi.toBitVec 8 := by have := X86WP.RdOK.of_wr (wr 0 (by decide)); simpa using this
  have htop : W.drop (x.b.length - 1 + 1) = [] := List.drop_of_length_le (by lia)
  simp only [DMem, Win, Cells]
  rw [ConLecheX86.WordArrays.words_split (winA x j) W (x.b.length - 1) (by lia), htop, ew, ← hA.rsi]
  simp only [X86WP.Heap.pointsToWords64_nil, SepProp.sepConj_emp]
  have hcnt : BitVec.ofNat 64 (j + 1) - 1#64 = BitVec.ofNat 64 j := by rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  xrun hk
  ·
    rename_i hne
    rw [hcnt] at hne
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := by
      refine ⟨j - 1, ?_⟩
      have : j ≠ 0 := fun h => by rw [h] at hne; exact absurd hne (by decide)
      lia
    have er : s.regs.r8.toBitVec - 8#64 = endA x (winA x j') := by rw [hA.r8]; exact end_down x j'
    xcut (.digit j' (s.regs.rcx.toBitVec :: Q) W)
    · refine ⟨⟨hA.saved, hA.df, hA.kept, hA.stk, hA.facts, hA.two, hA.le, by lia, hD, hA.rdi, er, hA.rsi⟩, hsp, ?_⟩
      show W.getD (x.b.length - 1) 0#64 = (x.a.getD j' 0#64 :: W).getD x.b.length 0#64
      rw [hm', Nat.add_sub_cancel, List.getD_cons_succ]
    · rw [hcnt, ← hA.r8] at hm
      simp only [DMem, Cells]
      rw [← win_down x Q W _ hWl h2 (by lia) hle, ← hA.rsi, ← hA.r8]
      generalize (winA x (j' + 1) ↦₆₄* W.take (x.b.length - 1)) = P1 at hm ⊢
      generalize (s.regs.r8.toBitVec ↦₆₄* above x (j' + 1) Q) = P2 at hm ⊢
      generalize (x.pq ↦₆₄* x.a.take (j' + 1)) = P3 at hm ⊢
      xsep hm
    · lia
  ·
    rename_i h0 _
    rw [hcnt] at h0
    have hj0 : j = 0 := by
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat] at this; lia
    subst hj0
    have er : s.regs.r8.toBitVec - 8#64 = x.pq + BitVec.ofNat 64 (8 * (x.b.length - 1)) := by
      rw [← ew, ConLecheX86.WordArrays.ofNat_mul8, show winA x 0 = x.pq from BitVec.add_zero _]
    xcut (.rLoop (s.regs.rcx.toBitVec :: Q) W)
    · refine ⟨⟨hsp, hA.saved, hA.df, hA.kept, hA.stk⟩, hF, h2, hle, hD, ?_, hA.rsi, rfl, er, ?_, rfl, ?_⟩
      · show s.regs.r8.toBitVec - 8#64 - (BitVec.ofNat 64 x.b.length * 8#64 - 8#64) = x.pq
        rw [er, hm', Nat.add_sub_cancel, ← ConLecheX86.WordArrays.ofNat_mul8, BitVec.ofNat_add]
        exact end_home _ _
      · show BitVec.ofNat 64 x.b.length - 1#64 = _
        rw [hm', Nat.add_sub_cancel, BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
      · show 0 < _; lia
    · rw [hcnt, ← hA.r8] at hm
      have hcells : (x.pr ↦₆₄* rLast x) = (s.regs.rsi.toBitVec ↦₆₄ BitVec.ofNat 64 x.b.length) ∗ (((s.regs.rsi.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 0) ∗
          (((s.regs.rsi.toBitVec + 16#64) ↦₆₄ BitVec.ofNat 64 x.mw) ∗ ((s.regs.rsi.toBitVec + 24#64) ↦₆₄* x.r.drop 3))) := by
        rw [hA.rsi]
        simp only [rLast, X86WP.Heap.pointsToWords64_cons]
        rw [show x.pr + 8#64 + 8#64 = x.pr + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show x.pr + 16#64 + 8#64 = x.pr + 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      show m ⊨ BMem x R ra t _ (rLast x)
      simp only [BMem]
      rw [← win_last x Q W _ hWl h2 hle, hcells, ← hA.r8]
      generalize (winA x 0 ↦₆₄* W.take (x.b.length - 1)) = P1 at hm ⊢
      generalize (s.regs.r8.toBitVec ↦₆₄* above x 0 Q) = P2 at hm ⊢
      generalize (x.pq ↦₆₄* x.a.take 0) = P3 at hm ⊢
      xsep hm

end ConLecheX86.F2.Prove.Nat.DivWords
