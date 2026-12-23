import ConLecheX86.Hand.Kept.FreeRange
import ConLecheX86.F2.Compose.PinsF2MHsx

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Walk.Support (Supp supp_sepConj)
open ConLecheX86.F2.Compose.PinsM.Hsx (supp_bytes words32_step words32_head)
open ConLecheX86.F2.Prove.Kept.MemoTable

namespace ConLecheX86.Hand.Kept.FrSupp

/-- `emp` is supported. -/
theorem supp_emp {Q : BitVec 64 → HeapCell → Prop} : Supp Q emp := by
  rintro _ rfl
  exact ⟨fun x c hc => (by cases hc), fun x => rfl⟩

/-- A 64-bit word's support. -/
theorem supp_word64 {Q : BitVec 64 → HeapCell → Prop} (p v : BitVec 64)
    (hq : ∀ x b, (x - p).toNat < 8 → Q x (.rw b)) : Supp Q (p ↦₆₄ v) := by
  rw [pointsTo64_eq]
  exact supp_bytes p _ fun x b hx => hq x b (by simpa using hx)

theorem words64_step (x p : BitVec 64) (n : Nat) (_hn : 8 * (n + 1) ≤ 2 ^ 64)
    (hx : (x - (p + 8#64)).toNat < 8 * n) : (x - p).toNat < 8 * (n + 1) := by
  bv_omega

/-- A list of 64-bit words' support. -/
theorem supp_words64 {Q : BitVec 64 → HeapCell → Prop} :
    ∀ (vs : List (BitVec 64)) (p : BitVec 64), 8 * vs.length ≤ 2 ^ 64 →
      (∀ x b, (x - p).toNat < 8 * vs.length → Q x (.rw b)) → Supp Q (p ↦₆₄* vs)
  | [], _, _, _ => by
    show Supp Q emp
    exact supp_emp
  | v :: vs, p, hl, hq => by
    show Supp Q ((p ↦₆₄ v) ∗ ((p + 8#64) ↦₆₄* vs))
    refine supp_sepConj ?_ (supp_words64 vs (p + 8#64) (by simp at hl; omega) fun x b hx =>
      hq x b (words64_step x p vs.length (by simpa using hl) hx))
    exact supp_word64 p v fun x b hx => hq x b (by simp only [List.length_cons]; omega)

/-- A list of 32-bit words' support (the heap library's `↦₃₂*`). -/
theorem supp_words32 {Q : BitVec 64 → HeapCell → Prop} :
    ∀ (vs : List (BitVec 32)) (p : BitVec 64), 4 * vs.length ≤ 2 ^ 64 →
      (∀ x b, (x - p).toNat < 4 * vs.length → Q x (.rw b)) → Supp Q (p ↦₃₂* vs)
  | [], _, _, _ => by
    show Supp Q emp
    exact supp_emp
  | v :: vs, p, hl, hq => by
    show Supp Q ((p ↦₃₂ v) ∗ ((p + 4#64) ↦₃₂* vs))
    refine supp_sepConj ?_ (supp_words32 vs (p + 4#64) (by simp at hl; omega) fun x b hx =>
      hq x b (words32_step x p vs.length (by simpa using hl) hx))
    rw [pointsTo32_eq]
    exact supp_bytes p _ fun x b hx => hq x b (by simpa using words32_head x p vs.length (by simpa using hx))

/-- A span inside a window is inside the window (over atoms). -/
theorem span_in (x S : BitVec 64) (w o n L : Nat) (hw : w < 2 ^ 64) (ho : o + n ≤ L) (hL : L < 2 ^ 64)
    (hx : (x - (S + BitVec.ofNat 64 w + BitVec.ofNat 64 o)).toNat < n) :
    (x - (S + BitVec.ofNat 64 w)).toNat < L := by
  have h1 : (BitVec.ofNat 64 o).toNat = o := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have : x - (S + BitVec.ofNat 64 w) = (x - (S + BitVec.ofNat 64 w + BitVec.ofNat 64 o)) + BitVec.ofNat 64 o := by
    bv_omega
  rw [this, BitVec.toNat_add, h1]
  omega

theorem cnt_at (S : BitVec 64) :
    S + BitVec.ofNat 64 FrLpu.cntOff = S + BitVec.ofNat 64 FrLpu.dictOff + BitVec.ofNat 64 256 := by
  rw [BitVec.add_assoc]; congr 1

theorem tbl_at (S : BitVec 64) :
    S + BitVec.ofNat 64 FrLpu.tblOff = S + BitVec.ofNat 64 FrLpu.dictOff + BitVec.ofNat 64 4194304 := by
  rw [BitVec.add_assoc]; congr 1

theorem dict2_at (S : BitVec 64) :
    S + BitVec.ofNat 64 FrLpu.dict2Off = S + BitVec.ofNat 64 FrLpu.dictOff + BitVec.ofNat 64 512 := by
  rw [BitVec.add_assoc]; congr 1

theorem cnt2_at (S : BitVec 64) :
    S + BitVec.ofNat 64 FrLpu.cnt2Off = S + BitVec.ofNat 64 FrLpu.dictOff + BitVec.ofNat 64 768 := by
  rw [BitVec.add_assoc]; congr 1

theorem tbl2_at (S : BitVec 64) :
    S + BitVec.ofNat 64 FrLpu.tbl2Off = S + BitVec.ofNat 64 FrLpu.dictOff + BitVec.ofNat 64 20971520 := by
  rw [BitVec.add_assoc]; congr 1

theorem dictOff_lt : FrLpu.dictOff < 2 ^ 64 := by simp [FrLpu.dictOff]
theorem win_lt : 8 * FrLpu.winWords < 2 ^ 64 := by simp [FrLpu.winWords]
theorem cnt_fits : 256 + 8 ≤ 8 * FrLpu.winWords := by simp [FrLpu.winWords]
theorem tbl_fits : 4194304 + 8 * FrLpu.tblWords ≤ 8 * FrLpu.winWords := by simp [FrLpu.tblWords, FrLpu.winWords]
theorem dict_fits : 4 * FrLpu.dictWords ≤ 8 * FrLpu.winWords := by simp [FrLpu.dictWords, FrLpu.winWords]
theorem dict_len : 4 * FrLpu.dictWords ≤ 2 ^ 64 := by simp [FrLpu.dictWords]
theorem tbl_len : 8 * FrLpu.tblWords ≤ 2 ^ 64 := by simp [FrLpu.tblWords]
theorem dict2_fits : 512 + 4 * FrLpu.dict2Words ≤ 8 * FrLpu.winWords := by simp [FrLpu.dict2Words, FrLpu.winWords]
theorem cnt2_fits : 768 + 8 ≤ 8 * FrLpu.winWords := by simp [FrLpu.winWords]
theorem tbl2_fits : 20971520 + 8 * FrLpu.tbl2Words ≤ 8 * FrLpu.winWords := by
  simp [FrLpu.tbl2Words, FrLpu.winWords]
theorem dict2_len : 4 * FrLpu.dict2Words ≤ 2 ^ 64 := by simp [FrLpu.dict2Words]
theorem tbl2_len : 8 * FrLpu.tbl2Words ≤ 2 ^ 64 := by simp [FrLpu.tbl2Words]

/-- **The LPU tenant's cells lie in its window** (for an image of the tenant's lengths). -/
theorem lpu_cells_supp {Q : BitVec 64 → HeapCell → Prop} (S : BitVec 64) (f : FrLpu.Img)
    (hd : f.dw.length = FrLpu.dictWords) (hw : f.ws.length = FrLpu.tblWords)
    (hd2 : f.dw2.length = FrLpu.dict2Words) (hw2 : f.ws2.length = FrLpu.tbl2Words)
    (hIN : ∀ x b, (x - (S + BitVec.ofNat 64 FrLpu.dictOff)).toNat < 8 * FrLpu.winWords → Q x (.rw b)) :
    Supp Q (FrLpu.cells S f) := by
  unfold FrLpu.cells FrLpu.cells1 FrLpu.cells2
  refine supp_sepConj (supp_sepConj ?_ (supp_sepConj ?_ ?_)) (supp_sepConj ?_ (supp_sepConj ?_ ?_))
  · refine supp_words32 _ _ (hd ▸ dict_len) fun x b hx => hIN x b ?_
    rw [hd] at hx
    exact Nat.lt_of_lt_of_le hx dict_fits
  · rw [cnt_at]
    exact supp_word64 _ _ fun x b hx => hIN x b
      (span_in x S FrLpu.dictOff 256 8 (8 * FrLpu.winWords) dictOff_lt cnt_fits win_lt hx)
  · rw [tbl_at]
    refine supp_words64 _ _ (hw ▸ tbl_len) fun x b hx => hIN x b ?_
    rw [hw] at hx
    exact span_in x S FrLpu.dictOff 4194304 (8 * FrLpu.tblWords) (8 * FrLpu.winWords) dictOff_lt tbl_fits win_lt hx
  · rw [dict2_at]
    refine supp_words32 _ _ (hd2 ▸ dict2_len) fun x b hx => hIN x b ?_
    rw [hd2] at hx
    exact span_in x S FrLpu.dictOff 512 (4 * FrLpu.dict2Words) (8 * FrLpu.winWords) dictOff_lt dict2_fits win_lt hx
  · rw [cnt2_at]
    exact supp_word64 _ _ fun x b hx => hIN x b
      (span_in x S FrLpu.dictOff 768 8 (8 * FrLpu.winWords) dictOff_lt cnt2_fits win_lt hx)
  · rw [tbl2_at]
    refine supp_words64 _ _ (hw2 ▸ tbl2_len) fun x b hx => hIN x b ?_
    rw [hw2] at hx
    exact span_in x S FrLpu.dictOff 20971520 (8 * FrLpu.tbl2Words) (8 * FrLpu.winWords) dictOff_lt tbl2_fits win_lt hx

/-- **The LX tenant's cells lie in its window and LX's base word** (for an image of the window's length): the
window's words from `S + FrLx.WIN_BASE`, the base word at `S + 3632`. -/
theorem lx_cells_supp {Q : BitVec 64 → HeapCell → Prop} (S : BitVec 64) (f : FrLx.Img)
    (hl : f.lxws.length = FrLx.WIN_WORDS)
    (hIN : ∀ x b, (x - (S + BitVec.ofNat 64 FrLx.WIN_BASE)).toNat < 8 * FrLx.WIN_WORDS → Q x (.rw b))
    (hBW : ∀ x b, (x - (S + 3632#64)).toNat < 8 → Q x (.rw b)) :
    Supp Q (FrLx.cells S f) := by
  rw [FrLx.cells_def]
  unfold ConLecheX86.Hand.Lx.LxCells
  refine supp_sepConj (ConLecheX86.F2.Walk.Support.supp_pure _) (supp_sepConj (supp_word64 _ _ hBW) ?_)
  refine supp_words64 _ _ (by rw [hl]; simp [FrLx.WIN_WORDS]) fun x b hx => hIN x b ?_
  rw [hl] at hx
  exact hx

/-- **The WSC tenant's cells lie in its table's area** (for an image of the table's length). -/
theorem wsc_cells_supp {Q : BitVec 64 → HeapCell → Prop} (S : BitVec 64) (f : FrWsc.Img)
    (hl : f.ws.length = ConLecheX86.Hand.Prove.F0.CellsLayout.WSC_WORDS)
    (hIN : ∀ x b, (x - (S + BitVec.ofNat 64 ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC)).toNat < ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES → Q x (.rw b)) :
    Supp Q (FrWsc.cells S f) := by
  unfold FrWsc.cells
  refine supp_words64 _ _ (by rw [hl]; decide) fun x b hx => hIN x b ?_
  rw [hl, ← ConLecheX86.Hand.Prove.F0.CellsLayout.wsc_bytes] at hx
  exact hx

/-- **The LLQ tenant's cells lie in its table's area** (for an image of the table's length). -/
theorem llq_cells_supp {Q : BitVec 64 → HeapCell → Prop} (S : BitVec 64) (f : FrLlq.Img)
    (hl : f.ws.length = ConLecheX86.Hand.Prove.F0.CellsLayout.LLQ_WORDS)
    (hIN : ∀ x b, (x - (S + BitVec.ofNat 64 ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ)).toNat < ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES → Q x (.rw b)) :
    Supp Q (FrLlq.cells S f) := by
  unfold FrLlq.cells
  refine supp_words64 _ _ (by rw [hl]; decide) fun x b hx => hIN x b ?_
  rw [hl, ← ConLecheX86.Hand.Prove.F0.CellsLayout.llq_bytes] at hx
  exact hx

/-- **PWM's cells lie in its two state words and its table's area** (for an image of the table's length). -/
theorem pwm_cells_supp {Q : BitVec 64 → HeapCell → Prop} (S : BitVec 64) (f : FrPwm.Img)
    (hl : f.slots.length = FrPwm.PWM_WORDS)
    (hPB : ∀ x b, (x - (S + 1576#64)).toNat < 8 → Q x (.rw b))
    (hPC : ∀ x b, (x - (S + 1584#64)).toNat < 8 → Q x (.rw b))
    (hPT : ∀ x b, (x - f.base).toNat < FrPwm.C_PWM_BYTES → Q x (.rw b)) :
    Supp Q (FrPwm.cells S f) := by
  rw [FrPwm.cells_def]
  refine supp_sepConj (supp_word64 _ _ hPB) (supp_sepConj (supp_word64 _ _ hPC) ?_)
  refine supp_words64 _ _ (by rw [hl]; simp [FrPwm.PWM_WORDS, ConLecheX86.Hand.Prove.F0.PwmLayout.PWM_WORDS])
    fun x b hx => hPT x b ?_
  rw [hl, ← FrPwm.pwm_bytes] at hx
  exact hx

/-- **The sixth tenant's cells lie in the counts' table's area, the explicit stack's two state words and its free bytes**
(for an image of the table's length). -/
theorem xs_cells_supp {Q : BitVec 64 → HeapCell → Prop} (S : BitVec 64) (f : FrXs.Img)
    (hl : f.cnt.length = ConLecheX86.Hand.Prove.F0.CellsLayout.LVCNT_WORDS)
    (hXT : ∀ x b, (x - (S + 680#64)).toNat < 8 → Q x (.rw b))
    (hXL : ∀ x b, (x - (S + 688#64)).toNat < 8 → Q x (.rw b))
    (hXS : ∀ x b, (x - f.top).toNat < f.lim.toNat - f.top.toNat → Q x (.rw b))
    (hXC : ∀ x b, (x - (S + BitVec.ofNat 64 ConLecheX86.Hand.Prove.F0.CellsLayout.W_LVCNT)).toNat < ConLecheX86.Hand.Prove.F0.CellsLayout.C_LVCNT_BYTES → Q x (.rw b)) :
    Supp Q (FrXs.cells S f) := by
  unfold FrXs.cells FrXs.cntCells FrXs.stkCells
  refine supp_sepConj ?_ (supp_sepConj (supp_word64 _ _ hXT) (supp_sepConj (supp_word64 _ _ hXL) ?_))
  · refine supp_words64 _ _ (by rw [hl]; decide) fun x b hx => hXC x b ?_
    rw [hl, ← ConLecheX86.Hand.Prove.F0.CellsLayout.lvcnt_bytes] at hx
    exact hx
  · exact ConLecheX86.F2.Walk.Support.supp_memRegion f.top _ hXS

/-- **The free range's cells lie in the free range, LX's base word and the two tables' areas** (for an image
whose tenants have the tenants' lengths), PWM's two state words and table, and the sixth tenant's places. -/
theorem frCells_supp {Q : BitVec 64 → HeapCell → Prop} (S : BitVec 64) (f : FrImg)
    (hd : f.lpu.dw.length = FrLpu.dictWords) (hw : f.lpu.ws.length = FrLpu.tblWords)
    (hd2 : f.lpu.dw2.length = FrLpu.dict2Words) (hw2 : f.lpu.ws2.length = FrLpu.tbl2Words)
    (hl : f.lx.lxws.length = FrLx.WIN_WORDS)
    (hIN : ∀ x b, (x - (S + BitVec.ofNat 64 FR_BASE)).toNat < FR_BYTES → Q x (.rw b))
    (hBW : ∀ x b, (x - (S + 3632#64)).toNat < 8 → Q x (.rw b))
    (hl2 : f.wsc.ws.length = ConLecheX86.Hand.Prove.F0.CellsLayout.WSC_WORDS) (hl3 : f.llq.ws.length = ConLecheX86.Hand.Prove.F0.CellsLayout.LLQ_WORDS)
    (hWSC : ∀ x b, (x - (S + BitVec.ofNat 64 ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC)).toNat < ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES → Q x (.rw b))
    (hLLQ : ∀ x b, (x - (S + BitVec.ofNat 64 ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ)).toNat < ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES → Q x (.rw b))
    (hl4 : f.pwm.slots.length = FrPwm.PWM_WORDS)
    (hPB : ∀ x b, (x - (S + 1576#64)).toNat < 8 → Q x (.rw b))
    (hPC : ∀ x b, (x - (S + 1584#64)).toNat < 8 → Q x (.rw b))
    (hPT : ∀ x b, (x - f.pwm.base).toNat < FrPwm.C_PWM_BYTES → Q x (.rw b))
    (hl5 : f.xs.cnt.length = ConLecheX86.Hand.Prove.F0.CellsLayout.LVCNT_WORDS)
    (hXT : ∀ x b, (x - (S + 680#64)).toNat < 8 → Q x (.rw b))
    (hXL : ∀ x b, (x - (S + 688#64)).toNat < 8 → Q x (.rw b))
    (hXS : ∀ x b, (x - f.xs.top).toNat < f.xs.lim.toNat - f.xs.top.toNat → Q x (.rw b))
    (hXC : ∀ x b, (x - (S + BitVec.ofNat 64 ConLecheX86.Hand.Prove.F0.CellsLayout.W_LVCNT)).toNat < ConLecheX86.Hand.Prove.F0.CellsLayout.C_LVCNT_BYTES → Q x (.rw b)) :
    Supp Q (frCells S f) := by
  unfold frCells
  refine supp_sepConj (lpu_cells_supp S f.lpu hd hw hd2 hw2 fun x b hx => hIN x b ?_)
    (supp_sepConj (lx_cells_supp S f.lx hl (fun x b hx => hIN x b ?_) hBW)
      (supp_sepConj (wsc_cells_supp S f.wsc hl2 hWSC)
        (supp_sepConj (llq_cells_supp S f.llq hl3 hLLQ) (supp_sepConj (pwm_cells_supp S f.pwm hl4 hPB hPC hPT)
          (xs_cells_supp S f.xs hl5 hXT hXL hXS hXC)))))
  · have e : FrLpu.dictOff = FR_BASE := rfl
    rw [e] at hx
    have : 8 * FrLpu.winWords ≤ FR_BYTES := by simp [FrLpu.winWords, FR_BYTES]
    omega
  · have e : S + BitVec.ofNat 64 FrLx.WIN_BASE = S + BitVec.ofNat 64 FR_BASE + BitVec.ofNat 64 25165824 := by
      rw [BitVec.add_assoc]; congr 1
    rw [e] at hx
    have h1 : FR_BASE < 2 ^ 64 := by simp [FR_BASE]
    have h2 : 25165824 + 8 * FrLx.WIN_WORDS ≤ FR_BYTES := by simp [FrLx.WIN_WORDS, FR_BYTES]
    have h3 : FR_BYTES < 2 ^ 64 := by simp [FR_BYTES]
    exact span_in x S FR_BASE 25165824 (8 * FrLx.WIN_WORDS) FR_BYTES h1 h2 h3 hx

/-- **The free range's cells at the entry image lie in the free range, LX's base word, the two tables'
areas, PWM's two state words and table at `pb`, and the sixth tenant's places, its stack from `xb` to `xl`.** -/
theorem frCells_supp_entry {Q : BitVec 64 → HeapCell → Prop} (S pb xb xl : BitVec 64)
    (hIN : ∀ x b, (x - (S + BitVec.ofNat 64 FR_BASE)).toNat < FR_BYTES → Q x (.rw b))
    (hBW : ∀ x b, (x - (S + 3632#64)).toNat < 8 → Q x (.rw b))
    (hWSC : ∀ x b, (x - (S + BitVec.ofNat 64 ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC)).toNat < ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES → Q x (.rw b))
    (hLLQ : ∀ x b, (x - (S + BitVec.ofNat 64 ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ)).toNat < ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES → Q x (.rw b))
    (hPB : ∀ x b, (x - (S + 1576#64)).toNat < 8 → Q x (.rw b))
    (hPC : ∀ x b, (x - (S + 1584#64)).toNat < 8 → Q x (.rw b))
    (hPT : ∀ x b, (x - pb).toNat < FrPwm.C_PWM_BYTES → Q x (.rw b))
    (hXT : ∀ x b, (x - (S + 680#64)).toNat < 8 → Q x (.rw b))
    (hXL : ∀ x b, (x - (S + 688#64)).toNat < 8 → Q x (.rw b))
    (hXS : ∀ x b, (x - xb).toNat < xl.toNat - xb.toNat → Q x (.rw b))
    (hXC : ∀ x b, (x - (S + BitVec.ofNat 64 ConLecheX86.Hand.Prove.F0.CellsLayout.W_LVCNT)).toNat < ConLecheX86.Hand.Prove.F0.CellsLayout.C_LVCNT_BYTES → Q x (.rw b)) :
    Supp Q (frCells S (frEntry pb xb xl)) :=
  frCells_supp S (frEntry pb xb xl) (by simp only [frEntry, FrLpu.entry, List.length_replicate])
    (by simp only [frEntry, FrLpu.entry, List.length_replicate])
    (by simp only [frEntry, FrLpu.entry, List.length_replicate])
    (by simp only [frEntry, FrLpu.entry, List.length_replicate])
    (by simp only [frEntry, FrLx.entry, List.length_replicate]; exact FrLx.win_words.symm) hIN hBW
    (by simp only [frEntry, FrWsc.entry, List.length_replicate])
    (by simp only [frEntry, FrLlq.entry, List.length_replicate]) hWSC hLLQ
    (by simp only [frEntry, FrPwm.entry, List.length_replicate]) hPB hPC hPT
    (by simp only [frEntry, FrXs.entry, List.length_replicate]) hXT hXL hXS hXC

end ConLecheX86.Hand.Kept.FrSupp
