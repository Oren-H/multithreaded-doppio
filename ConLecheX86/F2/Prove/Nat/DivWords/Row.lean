import ConLecheX86.F2.Prove.Nat.DivWords.Addr
import ConLecheX86.F2.Prove.Nat.MulFour

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86 ConLecheX86.Limbs ConLecheX86.Pilot
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Nat.DivWords

open ConLecheX86.Prove.Nat ConLecheX86.Prove.Nat.Divmod
open ConLecheX86.F2.Prove.Nat.Mul (drop_getD)

/-! ## The arrays around the column's cells -/

/-- An array with the cell behind its first `k` words. -/
theorem words_one (p : BitVec 64) (P T : List (BitVec 64)) (v : BitVec 64) {k : Nat} (hP : P.length = k) :
    (p ↦₆₄* (P ++ v :: T)) = (p ↦₆₄* P) ∗ ((p + BitVec.ofNat 64 k * 8#64) ↦₆₄ v) ∗ ((p + BitVec.ofNat 64 k * 8#64 + 8#64) ↦₆₄* T) := by
  rw [ConLecheX86.WordArrays.pointsToWords64_append, hP, pointsToWords64_cons, ConLecheX86.WordArrays.ofNat_mul8]

/-- An array with the four cells behind its first `k` words. -/
theorem words_four (p : BitVec 64) (P T : List (BitVec 64)) (v0 v1 v2 v3 : BitVec 64) {k : Nat} (hP : P.length = k) :
    (p ↦₆₄* (P ++ v0 :: v1 :: v2 :: v3 :: T)) = (p ↦₆₄* P) ∗ ((p + BitVec.ofNat 64 k * 8#64) ↦₆₄ v0) ∗ ((p + BitVec.ofNat 64 k * 8#64 + 8#64) ↦₆₄ v1) ∗
      ((p + BitVec.ofNat 64 k * 8#64 + 16#64) ↦₆₄ v2) ∗ ((p + BitVec.ofNat 64 k * 8#64 + 24#64) ↦₆₄ v3) ∗ ((p + BitVec.ofNat 64 k * 8#64 + 32#64) ↦₆₄* T) := by
  rw [words_one p P _ v0 hP, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons]
  generalize p + BitVec.ofNat 64 k * 8#64 = q
  rw [show q + 8#64 + 8#64 = q + 16#64 by rw [BitVec.add_assoc]; rfl, show q + 16#64 + 8#64 = q + 24#64 by rw [BitVec.add_assoc]; rfl,
    show q + 24#64 + 8#64 = q + 32#64 by rw [BitVec.add_assoc]; rfl]

/-- The lent array around the four cells from `k` on. -/
theorem wordsRO_four (p : BitVec 64) (b : List (BitVec 64)) {k : Nat} (h : k + 4 ≤ b.length) :
    (p ↦₆₄ᵣ* b) = (p ↦₆₄ᵣ* b.take k) ∗ ((p + BitVec.ofNat 64 k * 8#64) ↦₆₄ᵣ b.getD k 0#64) ∗ ((p + BitVec.ofNat 64 k * 8#64 + 8#64) ↦₆₄ᵣ b.getD (k + 1) 0#64) ∗
      ((p + BitVec.ofNat 64 k * 8#64 + 16#64) ↦₆₄ᵣ b.getD (k + 2) 0#64) ∗ ((p + BitVec.ofNat 64 k * 8#64 + 24#64) ↦₆₄ᵣ b.getD (k + 3) 0#64) ∗
      ((p + BitVec.ofNat 64 k * 8#64 + 32#64) ↦₆₄ᵣ* b.drop (k + 4)) := by
  rw [ConLecheX86.WordArrays.wordsRO_split p b k (by lia), drop_getD (n := k + 1) (by lia), drop_getD (n := k + 1 + 1) (by lia),
    drop_getD (n := k + 1 + 1 + 1) (by lia), pointsToWords64RO_cons, pointsToWords64RO_cons, pointsToWords64RO_cons]
  generalize p + BitVec.ofNat 64 k * 8#64 = q
  rw [show q + 8#64 + 8#64 = q + 16#64 by rw [BitVec.add_assoc]; rfl, show q + 16#64 + 8#64 = q + 24#64 by rw [BitVec.add_assoc]; rfl,
    show q + 24#64 + 8#64 = q + 32#64 by rw [BitVec.add_assoc]; rfl]

/-! ## The window's words -/

/-- The dividend's word of column `k` in front of those behind it. -/
theorem low_drop (x : DivArgs) (j : Nat) {Rl : List (BitVec 64)} (h : Rl.length = x.b.length) {k : Nat} (hk : k < x.b.length) :
    (low x j Rl).drop k = (dvd x j Rl).getD k 0#64 :: (low x j Rl).drop (k + 1) := by
  rw [drop_getD (by rw [low_length x j h]; exact hk), low_getD x j Rl hk]

/-- The window before column `k`. -/
theorem passW_cell (x : DivArgs) (j : Nat) {Rl : List (BitVec 64)} (h : Rl.length = x.b.length) (g : BitVec 64) {k : Nat} (hk : k < x.b.length) :
    passW x j Rl g k = (passLoop g (dvd x j Rl) x.b k).1 ++ (dvd x j Rl).getD k 0#64 :: (low x j Rl).drop (k + 1) := by
  unfold passW; rw [low_drop x j h hk]

/-- The word that column `k` leaves. -/
abbrev passV (x : DivArgs) (j : Nat) (Rl : List (BitVec 64)) (g : BitVec 64) (k : Nat) : BitVec 64 :=
  (dvd x j Rl).getD k 0#64 - BitVec.ofNat 64 ((x.b.getD k 0#64).toNat * g.toNat + (passLoop g (dvd x j Rl) x.b k).2.toNat)

/-- The window behind column `k`. -/
theorem passW_succ (x : DivArgs) (j : Nat) (Rl : List (BitVec 64)) (g : BitVec 64) (k : Nat) :
    passW x j Rl g (k + 1) = (passLoop g (dvd x j Rl) x.b k).1 ++ passV x j Rl g k :: (low x j Rl).drop (k + 1) := by
  unfold passW
  rw [passLoop_succ_fst, List.append_assoc]
  rfl

/-- The window behind the columns `k` to `k + 3`. -/
theorem passW_four (x : DivArgs) (j : Nat) (Rl : List (BitVec 64)) (g : BitVec 64) (k : Nat) :
    passW x j Rl g (k + 4) = (passLoop g (dvd x j Rl) x.b k).1 ++ passV x j Rl g k :: passV x j Rl g (k + 1) :: passV x j Rl g (k + 2) :: passV x j Rl g (k + 3) ::
      (low x j Rl).drop (k + 4) := by
  unfold passW
  rw [show k + 4 = k + 3 + 1 from rfl, passLoop_succ_fst, passLoop_succ_fst g _ _ (k + 2), passLoop_succ_fst g _ _ (k + 1), passLoop_succ_fst g _ _ k]
  simp only [List.append_assoc, List.singleton_append]
  rfl

/-- The window behind the pass. -/
theorem passW_end (x : DivArgs) (j : Nat) {Rl : List (BitVec 64)} (h : Rl.length = x.b.length) (g : BitVec 64) :
    passW x j Rl g x.b.length = (passLoop g (dvd x j Rl) x.b x.b.length).1 := by
  unfold passW
  rw [List.drop_eq_nil_of_le (Nat.le_of_eq (low_length x j h)), List.append_nil]

/-- The next carry word. -/
theorem passC (g : BitVec 64) (U b : List (BitVec 64)) (k : Nat) :
    BitVec.ofNat 64 (((b.getD k 0#64).toNat * g.toNat + (passLoop g U b k).2.toNat) / 2 ^ 64 +
      (decide ((U.getD k 0#64).toNat < ((b.getD k 0#64).toNat * g.toNat + (passLoop g U b k).2.toNat) % 2 ^ 64)).toNat) = (passLoop g U b (k + 1)).2 := rfl

theorem idx_four (x : DivArgs) (k : Nat) : idx x k + 4#64 = idx x (k + 4) := by
  unfold idx
  rw [BitVec.ofNat_add]
  generalize BitVec.ofNat 64 x.b.length = N
  generalize BitVec.ofNat 64 k = K
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

variable [XHost]

/-- Four cells of `b` may be read. -/
theorem b_cells {x : DivArgs} (hF : Facts x) {k : Nat} (hk : k + 4 ≤ x.b.length) : X86WP.RdOK (x.pb + BitVec.ofNat 64 k * 8#64) 32 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hrb, -, -⟩ := hF
  rw [ConLecheX86.WordArrays.ofNat_mul8]; exact hrb.sub (8 * k) 32 (by lia)

/-- Four cells of the window may be read and written. -/
theorem w_cells {x : DivArgs} (hF : Facts x) {j k : Nat} (hj : j < x.mw) (hba : x.b.length ≤ x.a.length) (hk : k + 4 ≤ x.b.length) :
    X86WP.WrOK (winA x j + BitVec.ofNat 64 k * 8#64) 32 := by
  obtain ⟨-, -, -, haq, -, -, -, -, -, -, -, hwq, -⟩ := hF
  unfold DivArgs.mw at hj
  rw [ConLecheX86.WordArrays.ofNat_mul8, winA, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hwq.sub (8 * j + 8 * k) 32 (by lia)

/-- What a digit's cuts keep, at registers that a block did not touch. -/
theorem At.same {x : DivArgs} {t : MachineData} {j : Nat} {Q Rl : List (BitVec 64)} {s q : MachineData} (h : At x t j Q Rl s) (h1 : Kraken.X64.SysV.SavedRegs t q)
    (h2 : q.df = false) (h3 : Kept t q) (h4 : q.regs.rdi = s.regs.rdi) (h5 : q.regs.r8 = s.regs.r8) (h6 : q.regs.rsi = s.regs.rsi) : At x t j Q Rl q :=
  ⟨h1, h2, h3, h.stk, h.facts, h.two, h.le, h.lt, h.dig, by rw [h4]; exact h.rdi, by rw [h5]; exact h.r8, by rw [h6]; exact h.rsi⟩

/-! ## The regions -/

/-- **One column.** -/
theorem r_sub {k0 : Nat} (hk : XInfixAt code k0) (x : DivArgs) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (Q Rl : List (BitVec 64)) (k : Nat) :
    (cuts x R ra t).Region (natDivC.Outcome 8 x R ra t) (.sub j Q Rl k) := by
  xenter hk
  obtain ⟨hA, hsp, hr10, hN, hkn, hr9, hr11⟩ := hpre
  have hF := hA.facts
  have hb53 : x.b.length < 2 ^ 53 := hF.2.1
  have hRl := hA.dig.len
  have hWl : (passLoop s.regs.rcx.toBitVec (dvd x j Rl) x.b k).1.length = k := passLoop_length _ _ _ _
  have ab : s.regs.rdi.toBitVec + s.regs.r9.toBitVec * 8#64 = x.pb + BitVec.ofNat 64 k * 8#64 := by rw [hA.rdi, hr9]; exact idx_addr x _ k
  have aw : s.regs.r8.toBitVec + s.regs.r9.toBitVec * 8#64 = winA x j + BitVec.ofNat 64 k * 8#64 := by rw [hA.r8, hr9]; exact idx_addr x _ k
  have rb := b_cell hF hkn
  have ww := w_cell hF hA.lt hA.le hkn
  have h9 : s.regs.r9.toBitVec + 1#64 = idx x (k + 1) := by rw [hr9, idx_succ]
  simp only [DMem, Win]
  rw [ConLecheX86.WordArrays.wordsRO_split x.pb x.b k hkn, passW_cell x j hRl _ hkn, words_one (winA x j) _ _ _ hWl, ← ab, ← aw]
  rw [← ab] at rb
  rw [← aw] at ww
  have hc := (pass_hi (x.b.getD k 0#64) s.regs.rcx.toBitVec s.regs.r11.toBitVec ((dvd x j Rl).getD k 0#64)).trans
    (show _ = (passLoop s.regs.rcx.toBitVec (dvd x j Rl) x.b (k + 1)).2 by rw [hr11]; rfl)
  have hv : (dvd x j Rl).getD k 0#64 - (s.regs.r11.toBitVec + x.b.getD k 0#64 * s.regs.rcx.toBitVec) = passV x j Rl s.regs.rcx.toBitVec k := by rw [pass_lo, hr11]
  as_aux_lemma =>
    xrun hk
    case ht =>
      rename_i h
      have hlt : k + 1 < x.b.length := by
        rw [h9] at h
        have : k + 1 ≠ x.b.length := fun e => by rw [(idx_zero x hkn hb53).mpr e] at h; exact absurd h (by decide)
        lia
      xcut (.sub j Q Rl (k + 1))
      · exact ⟨hA.same hA.saved hA.df hA.kept rfl rfl rfl, hsp, hr10, hN, hlt, h9, hc⟩
      · rw [hv] at hm
        simp only [DMem, Win]
        rw [ConLecheX86.WordArrays.wordsRO_split x.pb x.b k hkn, passW_succ, words_one (winA x j) _ _ _ hWl, ← ab, ← aw]
        xsep hm
      · show 2 ^ 130 * (j + 1) + 2 ^ 129 + (x.b.length - (k + 1)) < 2 ^ 130 * (j + 1) + 2 ^ 129 + (x.b.length - k)
        lia
    case hf =>
      rename_i h
      have he : k + 1 = x.b.length := (idx_zero x hkn hb53).mp (h9.symm.trans h)
      xcut (.top j Q Rl)
      · exact ⟨hA.same hA.saved hA.df hA.kept rfl rfl rfl, hsp, hr10, hN, h, hc.trans (by rw [he])⟩
      · rw [hv] at hm
        simp only [DMem, Win]
        rw [ConLecheX86.WordArrays.wordsRO_split x.pb x.b k hkn, ← passW_end x j hRl, ← he, passW_succ, words_one (winA x j) _ _ _ hWl, ← ab, ← aw]
        xsep hm
      · show 2 ^ 130 * (j + 1) + 2 ^ 129 < 2 ^ 130 * (j + 1) + 2 ^ 129 + (x.b.length - k)
        lia

/-- **Four columns.** -/
theorem r_sub4 {k0 : Nat} (hk : XInfixAt code k0) (x : DivArgs) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (Q Rl : List (BitVec 64)) (k : Nat) :
    (cuts x R ra t).Region (natDivC.Outcome 8 x R ra t) (.sub4 j Q Rl k) := by
  xenter hk
  obtain ⟨hA, hsp, hr10, hN, h4, hr9, hr11⟩ := hpre
  have hF := hA.facts
  have hb53 : x.b.length < 2 ^ 53 := hF.2.1
  have hRl := hA.dig.len
  have hWl : (passLoop s.regs.rcx.toBitVec (dvd x j Rl) x.b k).1.length = k := passLoop_length _ _ _ _
  have ab : s.regs.rdi.toBitVec + s.regs.r9.toBitVec * 8#64 = x.pb + BitVec.ofNat 64 k * 8#64 := by rw [hA.rdi, hr9]; exact idx_addr x _ k
  have aw : s.regs.r8.toBitVec + s.regs.r9.toBitVec * 8#64 = winA x j + BitVec.ofNat 64 k * 8#64 := by rw [hA.r8, hr9]; exact idx_addr x _ k
  have rb := b_cells hF h4
  have ww := w_cells hF hA.lt hA.le h4
  have h9 : s.regs.r9.toBitVec + 4#64 = idx x (k + 4) := by rw [hr9, idx_four]
  simp only [DMem, Win]
  rw [wordsRO_four x.pb x.b h4, passW_cell x j hRl _ (by lia), low_drop x j hRl (show k + 1 < _ by lia), low_drop x j hRl (show k + 1 + 1 < _ by lia),
    low_drop x j hRl (show k + 1 + 1 + 1 < _ by lia), words_four (winA x j) _ _ _ _ _ _ hWl, ← ab, ← aw]
  rw [← ab] at rb
  rw [← aw] at ww
  have c0 := passC s.regs.rcx.toBitVec (dvd x j Rl) x.b k
  have c1 := passC s.regs.rcx.toBitVec (dvd x j Rl) x.b (k + 1)
  have c2 := passC s.regs.rcx.toBitVec (dvd x j Rl) x.b (k + 1 + 1)
  have c3 := passC s.regs.rcx.toBitVec (dvd x j Rl) x.b (k + 1 + 1 + 1)
  xstep 7
  rw [hr11, pass_hi, pass_lo (x.b.getD k 0#64), c0]
  xstep 7
  rw [pass_hi, pass_lo (x.b.getD (k + 1) 0#64), c1]
  xstep 7
  rw [pass_hi, pass_lo (x.b.getD (k + 2) 0#64), c2]
  xstep 7
  rw [pass_hi, pass_lo (x.b.getD (k + 3) 0#64), c3]
  have hz : (s.regs.r9.toBitVec + 4#64 == 0#64) = false → k + 4 < x.b.length := fun h => by
    rw [h9] at h
    have : k + 4 ≠ x.b.length := fun e => by rw [(idx_zero x h4 hb53).mpr e] at h; exact absurd h (by decide)
    lia
  have hq : k + 4 < x.b.length → (s.regs.r9.toBitVec + 4#64).toNat + (x.b.length - (k + 4)) = 2 ^ 64 := fun h => by
    rw [h9]
    simp only [idx, BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  as_aux_lemma =>
    xrun hk
    ·
      rename_i h
      have he : k + 4 = x.b.length := (idx_zero x h4 hb53).mp (h9.symm.trans h)
      xcut (.top j Q Rl)
      · exact ⟨hA.same hA.saved hA.df hA.kept rfl rfl rfl, hsp, hr10, hN, h, by rw [← he]⟩
      · simp only [DMem, Win]
        rw [wordsRO_four x.pb x.b h4, ← passW_end x j hRl, ← he, passW_four, words_four (winA x j) _ _ _ _ _ _ hWl, ← ab, ← aw]
        xsep hm
      · show 2 ^ 130 * (j + 1) + 2 ^ 129 < 2 ^ 130 * (j + 1) + 2 ^ 129 + (x.b.length - k)
        lia
    ·
      rename_i h0 h
      have hlt := hz h0
      have hq' := hq hlt
      have h8 : k + 4 + 4 ≤ x.b.length := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h
        lia
      xcut (.sub4 j Q Rl (k + 4))
      · exact ⟨hA.same hA.saved hA.df hA.kept rfl rfl rfl, hsp, hr10, hN, h8, h9, rfl⟩
      · simp only [DMem, Win]
        rw [wordsRO_four x.pb x.b h4, passW_four, words_four (winA x j) _ _ _ _ _ _ hWl, ← ab, ← aw]
        xsep hm
      · show 2 ^ 130 * (j + 1) + 2 ^ 129 + (x.b.length - (k + 4)) < 2 ^ 130 * (j + 1) + 2 ^ 129 + (x.b.length - k)
        lia
    ·
      rename_i h0 h
      have hlt := hz h0
      xcut (.sub j Q Rl (k + 4))
      · exact ⟨hA.same hA.saved hA.df hA.kept rfl rfl rfl, hsp, hr10, hN, hlt, h9, rfl⟩
      · simp only [DMem, Win]
        rw [wordsRO_four x.pb x.b h4, passW_four, words_four (winA x j) _ _ _ _ _ _ hWl, ← ab, ← aw]
        xsep hm
      · show 2 ^ 130 * (j + 1) + 2 ^ 129 + (x.b.length - (k + 4)) < 2 ^ 130 * (j + 1) + 2 ^ 129 + (x.b.length - k)
        lia

/-- **Behind the pass**: the carry word from the word above. -/
theorem r_top {k0 : Nat} (hk : XInfixAt code k0) (x : DivArgs) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (Q Rl : List (BitVec 64)) :
    (cuts x R ra t).Region (natDivC.Outcome 8 x R ra t) (.top j Q Rl) := by
  xenter hk
  obtain ⟨hA, hsp, hr10, hN, hr9, hr11⟩ := hpre
  have hF := hA.facts
  obtain ⟨-, hb53, hb1, -, hbr, -, -, -, hcb, -, -, -, hwr⟩ := id hF
  have hRl := hA.dig.len
  have rr : X86WP.RdOK s.regs.rsi.toBitVec 8 := by
    rw [hA.rsi]; exact X86WP.RdOK.of_wr (by simpa using hwr.sub 0 8 (by lia))
  have hB : 0 < natOfWords x.b :=
    Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (natOfWords_ge_of_canonical x.b hcb (List.length_pos_iff.mp hb1))
  obtain ⟨m, hM⟩ := Mid.start hB (by simp only [dvd, List.length_cons, hRl]) hN.1 hN.2
  rw [← hr11, show (dvd x j Rl).getD x.b.length 0#64 = s.regs.r10.toBitVec from hr10.symm] at hM
  simp only [DMem, Cells]
  rw [← hA.rsi]
  as_aux_lemma =>
    xrun hk
    case ht =>
      rename_i h
      have h0 : s.regs.r10.toBitVec - s.regs.r11.toBitVec = 0#64 := by rw [h]; exact BitVec.sub_self _
      have hm0 : m = 0 := (short_word hM.two).mp (hM.top.symm.trans h0)
      rw [h0, hm0] at hM
      xcut (.right j Q Rl (passLoop s.regs.rcx.toBitVec (dvd x j Rl) x.b x.b.length).1)
      · exact ⟨hA.same hA.saved hA.df hA.kept rfl rfl rfl, hsp, hM⟩
      · simp only [DMem, Cells]
        rw [← hA.rsi]
        xsep hm
      · show 2 ^ 130 * (j + 1) < 2 ^ 130 * (j + 1) + 2 ^ 129
        lia
    ·
      rename_i h _
      have h0 : s.regs.r10.toBitVec - s.regs.r11.toBitVec ≠ 0#64 := fun e => by
        have e' : s.regs.r10.toBitVec = s.regs.r11.toBitVec := by
          have := congrArg (· + s.regs.r11.toBitVec) e
          simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using this
        rw [e'] at h; simp at h
      xcut (.add j Q Rl (passLoop s.regs.rcx.toBitVec (dvd x j Rl) x.b x.b.length).1 m 0)
      · refine ⟨hA.same hA.saved hA.df hA.kept rfl rfl rfl, hsp, ?_, h0, hb1, ?_, rfl⟩
        · exact hM
        · show s.regs.r9.toBitVec - _ = _
          rw [hr9]
      · simp only [DMem, Cells, addLoop, List.nil_append, List.drop_zero]
        rw [← hA.rsi]
        xsep hm
      · show 2 ^ 130 * (j + 1) + 2 ^ 60 * ((s.regs.rcx.toBitVec - 1#64).toNat + 1) + (x.b.length - 0) < 2 ^ 130 * (j + 1) + 2 ^ 129
        have := (s.regs.rcx.toBitVec - 1#64).isLt
        lia

end ConLecheX86.F2.Prove.Nat.DivWords
