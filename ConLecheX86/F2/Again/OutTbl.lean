import ConLecheX86.F2.Again.OutSupp
import ConLecheX86.F2.Prove.Kept.SecondUse

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap small)
open ConLecheX86.F2.Prove.View (KeptW)
open ConLecheX86.Prove.View (oRuleB oRuleM oRuleS oLeqvB oLeqvM oLeqvS)
open ConLecheX86.F2.Prove.View.EntryCellsM (keptEntry)
open ConLecheX86.F2.Walk.Support (Supp supp_sepConj supp_memRegion supp_pure)
open ConLecheX86.F2.Compose.PinsM.HsuppPE (supp_word64 supp_word32 supp_words64 supp_words32T supp_emp pow_mono lgLocal_le)
open ConLecheX86.F2.Compose.FrPost.CellsHalfJ5 (lZ liZ)
open ConLecheX86.F2.Prove.Kept.MemoTable
open ConLecheX86.Hand.Kept.FrSupp (lpu_cells_supp lx_cells_supp wsc_cells_supp llq_cells_supp pwm_cells_supp hmw_cells_supp ctx_cells_supp ask_cells_supp home_cells_supp)
open ConLecheX86.Hand.Prove.F0.MemoLayout (lgInstM)
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.Kept (XCells PairCells LGCells DCells)
open ConLecheX86.Prove.Store (T1MCells T2MCells LitCell)

namespace ConLecheX86.F2.Again

/-! ## The small map's areas, as numbers -/

theorem z_pwm (L : Nat) : inZero (small L).pwm 16777216 = true := (by decide : inZero (small 0).pwm 16777216 = true)

theorem z_ask (L : Nat) : inZero (small L).ask 33554432 = true := (by decide : inZero (small 0).ask 33554432 = true)

theorem z_pair2 (L : Nat) : inZero (small L).pair2 268435456 = true := (by decide : inZero (small 0).pair2 268435456 = true)

theorem z_x2 (L : Nat) : inZero (small L).x2 134217728 = true := (by decide : inZero (small 0).x2 134217728 = true)

theorem z_xmap (L : Nat) : inZero (small L).xmap 268435456 = true :=
  (congrArg (inZero · 268435456) (rfl : (small L).xmap = 2885681152)).trans (by decide : inZero 2885681152 268435456 = true)

theorem z_xrec (L : Nat) : inZero (small L).xrec 536870912 = true :=
  (congrArg (inZero · 536870912) (rfl : (small L).xrec = 8589934592)).trans (by decide : inZero 8589934592 536870912 = true)

theorem z_pair (L : Nat) : inZero (small L).pair 134217728 = true :=
  (congrArg (inZero · 134217728) (rfl : (small L).pair = 2751463424)).trans (by decide : inZero 2751463424 134217728 = true)

theorem z_lmemo (L : Nat) : inZero (small L).lmemo 67108864 = true :=
  (congrArg (inZero · 67108864) (rfl : (small L).lmemo = 3154116608)).trans (by decide : inZero 3154116608 67108864 = true)

theorem z_rulet (L : Nat) : inZero (small L).rulet 16777216 = true :=
  (congrArg (inZero · 16777216) (rfl : (small L).rulet = 536870912)).trans (by decide : inZero 536870912 16777216 = true)

theorem z_leqv (L : Nat) : inZero (small L).leqv 16777216 = true :=
  (congrArg (inZero · 16777216) (rfl : (small L).leqv = 553648128)).trans (by decide : inZero 553648128 16777216 = true)

theorem z_walk (L : Nat) : inZero (small L).walk 16777216 = true :=
  (congrArg (inZero · 16777216) (rfl : (small L).walk = 587202560)).trans (by decide : inZero 587202560 16777216 = true)

theorem z_lbv (L : Nat) : inZero (small L).lbv 67108864 = true :=
  (congrArg (inZero · 67108864) (rfl : (small L).lbv = 9126805504)).trans (by decide : inZero 9126805504 67108864 = true)

theorem z_t1m (L : Nat) : inZero (small L).t1m 536870912 = true := (by decide : inZero (small 0).t1m 536870912 = true)

theorem z_t2m (L : Nat) : inZero (small L).t2m 268435456 = true := (by decide : inZero (small 0).t2m 268435456 = true)

theorem z_t1b (L : Nat) : inZero ((small L).arena - ConLecheX86.F2.Prove.F0.LayoutMap.T1B_BYTES) 268435456 = true :=
  (congrArg (fun o => inZero (o - 268435456) 268435456) (rfl : (small L).arena = 10267656192)).trans (by decide : inZero (10267656192 - 268435456) 268435456 = true)

/-- A table's places when its log is at most `b`, as a number. -/
theorem pow_num {k b n : Nat} (h : k ≤ b) (hn : 2 ^ b = n) : 2 ^ k ≤ n := hn ▸ Nat.pow_le_pow_right (by decide) h

/-! ## The free range's tenants without the explicit stack's stretch -/

/-- The tenants' cells but the free stretch of the explicit stack and the entries of the questions asked later. -/
def frFixed (S : BitVec 64) (f : FrImg) : SepProp :=
  (ConLecheX86.Hand.Kept.FrLpu.cells S f.lpu ∗ ConLecheX86.Hand.Kept.FrLx.cells S f.lx ∗ ConLecheX86.Hand.Kept.FrWsc.cells S f.wsc ∗ ConLecheX86.Hand.Kept.FrLlq.cells S f.llq ∗
    ConLecheX86.Hand.Kept.FrPwm.cells S f.pwm ∗ ConLecheX86.Hand.Kept.FrXs.tabCells S f.xs ∗ ConLecheX86.Hand.Kept.FrCtx.cells S f.ctx ∗ ConLecheX86.Hand.Kept.FrAsk.cells S f.ask ∗
    ConLecheX86.Hand.Kept.FrHome.cells S f.home ∗ ((S + 3888#64) ↦₃₂ f.len)) ∗ (((S + 680#64) ↦₆₄ f.xs.top) ∗ ((S + 688#64) ↦₆₄ f.xs.lim)) ∗
    (((S + 58265664#64) ↦₆₄ f.later.n) ∗ ((S + 58265672#64) ↦₆₄ f.later.sum) ∗ ((S + 58265680#64) ↦₆₄ f.later.cnt))

theorem frCells_split (S : BitVec 64) (f : FrImg) :
    frCells S f = frFixed S f ∗ (memRegion f.xs.top (f.xs.lim.toNat - f.xs.top.toNat) ∗ (X86WP.Heap.pointsToWords32 (S + 58720320#64) f.later.ws)) := by
  rw [frCells_eq_stk]
  unfold frFixed frCellsNS ConLecheX86.Hand.Kept.FrXs.stkCells ConLecheX86.Hand.Kept.FrLater.cells
  ac_rfl

/-- All the memo field's cells but these two. -/
def tblFixed (S : BitVec 64) (m : TblImg) : SepProp := tblCells S m ∗ ((S + 640#64) ↦₆₄ m.zmask) ∗ frFixed S m.fr

theorem tblAll_split (S : BitVec 64) (m : TblImg) :
    tblAll S m = tblFixed S m ∗ (memRegion m.fr.xs.top (m.fr.xs.lim.toNat - m.fr.xs.top.toNat) ∗ (X86WP.Heap.pointsToWords32 (S + 58720320#64) m.fr.later.ws)) := by
  unfold tblAll tblRest tblFixed
  rw [frCells_split]
  ac_rfl

variable {p : Places}

/-- **The tenants' cells at the entry image.** -/
theorem frFixed_out (L : Nat) (xb xl : BitVec 64) :
    Supp (Kq p) (frFixed p.S (frEntry (p.S + BitVec.ofNat 64 (small L).pwm) xb xl (p.S + BitVec.ofNat 64 (small L).ask) (p.S + BitVec.ofNat 64 (small L).pair2))) := by
  have hFR : ∀ x b, (x - (p.S + BitVec.ofNat 64 ConLecheX86.F2.Prove.Kept.MemoTable.FR_BASE)).toNat < ConLecheX86.F2.Prove.Kept.MemoTable.FR_BYTES → Kq p x (.rw b) := zero_out (by decide)
  have h2 : ∀ x b, (x - (p.S + BitVec.ofNat 64 ConLecheX86.Hand.Prove.F0.CellsLayout.W_LVCNT)).toNat < ConLecheX86.Hand.Prove.F0.CellsLayout.C_LVCNT_BYTES → Kq p x (.rw b) := zero_out (by decide)
  have h3 : ∀ x b, (x - (p.S + BitVec.ofNat 64 ConLecheX86.Hand.Prove.F0.CellsLayout.W_FMASK)).toNat < ConLecheX86.Hand.Prove.F0.CellsLayout.C_FMASK_BYTES → Kq p x (.rw b) := zero_out (by decide)
  unfold frFixed
  refine supp_sepConj ?_ (supp_sepConj (supp_sepConj (wd 680 _ (by decide)) (wd 688 _ (by decide)))
    (supp_sepConj (supp_word64 _ _ (zero_out (by decide))) (supp_sepConj (supp_word64 _ _ (zero_out (o := 58265672) (by decide))) (supp_word64 _ _ (zero_out (o := 58265680) (by decide))))))
  refine supp_sepConj (lpu_cells_supp p.S _ (by simp only [frEntry, ConLecheX86.Hand.Kept.FrLpu.entry, List.length_replicate]) (by simp only [frEntry, ConLecheX86.Hand.Kept.FrLpu.entry, List.length_replicate])
    (by simp only [frEntry, ConLecheX86.Hand.Kept.FrLpu.entry, List.length_replicate]) (by simp only [frEntry, ConLecheX86.Hand.Kept.FrLpu.entry, List.length_replicate]) (zero_out (by decide))) ?_
  refine supp_sepConj (lx_cells_supp p.S _ (by simp only [frEntry, ConLecheX86.Hand.Kept.FrLx.entry, List.length_replicate]; exact ConLecheX86.Hand.Kept.FrLx.win_words.symm) (zero_out (by decide)) (blk_out (by decide))) ?_
  refine supp_sepConj (wsc_cells_supp p.S _ (by simp only [frEntry, ConLecheX86.Hand.Kept.FrWsc.entry, List.length_replicate]) (zero_out (by decide))) ?_
  refine supp_sepConj (llq_cells_supp p.S _ (by simp only [frEntry, ConLecheX86.Hand.Kept.FrLlq.entry, List.length_replicate]) (zero_out (by decide))) ?_
  refine supp_sepConj (pwm_cells_supp p.S _ (by simp only [frEntry, ConLecheX86.Hand.Kept.FrPwm.entry, List.length_replicate]) (blk_out (by decide)) (blk_out (by decide)) (zero_out (z_pwm L))) ?_
  refine supp_sepConj ?_ ?_
  · unfold ConLecheX86.Hand.Kept.FrXs.tabCells ConLecheX86.Hand.Kept.FrXs.cntCells ConLecheX86.Hand.Kept.FrXs.maskCells
    refine supp_sepConj ?_ (supp_sepConj ?_ (hmw_cells_supp p.S _ fun o ho => blk_out ?_))
    · refine supp_words64 _ _ (by simp only [frEntry, ConLecheX86.Hand.Kept.FrXs.entry, List.length_replicate]; decide) fun x b hx => h2 x b ?_
      simp only [frEntry, ConLecheX86.Hand.Kept.FrXs.entry, List.length_replicate] at hx
      rw [← ConLecheX86.Hand.Prove.F0.CellsLayout.lvcnt_bytes] at hx
      exact hx
    · refine supp_words64 _ _ (by simp only [frEntry, ConLecheX86.Hand.Kept.FrXs.entry, List.length_replicate]; decide) fun x b hx => h3 x b ?_
      simp only [frEntry, ConLecheX86.Hand.Kept.FrXs.entry, List.length_replicate] at hx
      rw [← ConLecheX86.Hand.Prove.F0.CellsLayout.fmask_bytes] at hx
      exact hx
    · exact (by decide : ∀ o ∈ ConLecheX86.Hand.Kept.HmW.offs, inBlk o 8 = true) o ho
  refine supp_sepConj (ctx_cells_supp p.S _ ConLecheX86.Hand.Kept.FrCtx.entry_len (by simp only [frEntry, ConLecheX86.Hand.Kept.FrCtx.entry, List.length_replicate])
    (by simp only [frEntry, ConLecheX86.Hand.Kept.FrCtx.entry, List.length_replicate]) (by simp only [frEntry, ConLecheX86.Hand.Kept.FrCtx.entry, List.length_replicate])
    (blk_out (by decide)) (blk_out (by decide)) (blk_out (by decide)) (blk_out (by decide)) (blk_out (by decide)) (blk_out (by decide)) (blk_out (by decide)) (zero_out (by decide)) (zero_out (o := 2637824) (by decide)) (zero_out (by decide))) ?_
  refine supp_sepConj (ask_cells_supp p.S _ (by simp only [frEntry, ConLecheX86.Hand.Kept.FrAsk.entry, List.length_replicate]) (by simp only [frEntry, ConLecheX86.Hand.Kept.FrAsk.entry, List.length_replicate])
    (by simp only [frEntry, ConLecheX86.Hand.Kept.FrAsk.entry, List.length_replicate]) (zero_out (by decide)) (zero_out (by decide)) (blk_out (by decide)) (zero_out (z_ask L))) ?_
  exact supp_sepConj (home_cells_supp p.S _ (by simp only [frEntry, ConLecheX86.Hand.Kept.FrHome.entry, List.length_replicate]) (blk_out (by decide)) (blk_out (by decide)) (zero_out (z_pair2 L)))
    (ConLecheX86.Hand.Kept.FrSupp.len_cell_supp p.S _ (blk_out (by decide)))

/-- **The memo field's cells at the entry image**, when the instantiation memo's used part is one of the stretches. -/
theorem tblFixed_out (L inl : Nat) (hib : p.ib = p.S + BitVec.ofNat 64 (small L).inst) (hn : p.n = 8 * (2 ^ lgInstM (small L) inl + 2 ^ lgInstM (small L) inl)) :
    Supp (Kq p) (tblFixed p.S (ConLecheX86.Hand.KeptTblEntry.tblEntry (small L) p.S inl)) := by
  have hlg : 2 ^ lgInstM (small L) inl ≤ 2 ^ 21 := Nat.pow_le_pow_right (by decide) (ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM_le (small L) inl)
  have hIN : ∀ x b, (x - (p.S + BitVec.ofNat 64 (small L).inst)).toNat < p.n → Kq p x (.rw b) := fun x b hx => part_out (b := p.ib) (n := p.n) (by simp) x b (by rw [hib]; exact hx)
  unfold tblFixed tblCells tbl1Cells tbl2Cells tbl3Cells tagCells ConLecheX86.Hand.Kept.WkTab.doorCells ConLecheX86.Hand.Kept.WkTab.doorReg ConLecheX86.F2.Prove.Walk.Wn.NumCells ConLecheX86.Hand.Kept.WkTab.WkCells ConLecheX86.Hand.Kept.WkTab.wkHints
  dsimp only [ConLecheX86.Hand.KeptTblEntry.tblEntry]
  refine supp_sepConj (supp_sepConj (supp_sepConj (wd 920 _ (by decide)) <| supp_sepConj (wd 3584 _ (by decide)) <| supp_sepConj (wd 3592 _ (by decide)) ?_)
      (supp_sepConj (supp_sepConj (wd 3600 _ (by decide)) <| supp_sepConj (wd 3608 _ (by decide)) ?_) <| supp_sepConj ?_ <|
        supp_sepConj (supp_sepConj (wd 3616 _ (by decide)) <| supp_sepConj (wd 3624 _ (by decide)) <|
          supp_sepConj (arReg 276828160 524288 (by decide)) (arReg 277352448 262144 (by decide))) <|
        supp_sepConj (supp_sepConj (supp_sepConj (ConLecheX86.F2.Walk.Support.supp_memRegion _ _ (blk_out (by decide))) <| supp_sepConj (ConLecheX86.F2.Walk.Support.supp_memRegion _ _ (blk_out (by decide))) <|
          supp_sepConj (ConLecheX86.F2.Walk.Support.supp_memRegion _ _ (blk_out (by decide))) (ConLecheX86.F2.Walk.Support.supp_memRegion _ _ (blk_out (by decide)))) (ConLecheX86.F2.Walk.Support.supp_memRegion _ _ (blk_out (by decide)))) <|
        supp_sepConj (wd32 3640 _ (by decide)) <| supp_sepConj (wd32 3644 _ (by decide)) <| supp_sepConj (wd 3648 _ (by decide)) <|
          supp_sepConj ?_ <| supp_sepConj (supp_sepConj (wd32 3896 _ (by decide)) <| supp_sepConj (wd32 3900 _ (by decide)) <| supp_sepConj (wd 96 _ (by decide)) <| supp_sepConj (wd 3936 _ (by decide)) <| supp_sepConj (wd 3944 _ (by decide)) <| supp_sepConj (wd32 3912 _ (by decide)) <|
            supp_sepConj (wd32 3904 _ (by decide)) <| supp_sepConj (wd32 3908 _ (by decide)) ?_) <| supp_sepConj ?_ ?_))
    (supp_sepConj (wd 640 _ (by decide)) (frFixed_out L _ _))
  ·
    refine supp_words64 _ _ (by rw [List.length_replicate]; lia) fun x b hx => hIN x b ?_
    rw [List.length_replicate] at hx
    rw [hn]
    change (x - (p.S + BitVec.ofNat 64 (small L).inst)).toNat < 8 * 2 ^ lgInstM (small L) inl at hx
    lia
  ·
    refine supp_words64 _ _ (by rw [List.length_replicate]; lia) fun x b hx => hIN x b ?_
    rw [List.length_replicate] at hx
    rw [hn]
    change (x - (p.S + BitVec.ofNat 64 (small L).inst + BitVec.ofNat 64 (2 ^ lgInstM (small L) inl * 8))).toNat < 8 * 2 ^ lgInstM (small L) inl at hx
    generalize 2 ^ lgInstM (small L) inl = k at hx hlg ⊢
    have hd : (BitVec.ofNat 64 (k * 8)).toNat = k * 8 := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by lia)
    generalize BitVec.ofNat 64 (k * 8) = d at hx hd
    generalize p.S + BitVec.ofNat 64 (small L).inst = c at hx ⊢
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  ·
    exact ar 2490368 147456 _ (by decide) (by decide) (by rw [List.length_replicate, LONG_WORDS_eq]; decide)
  ·
    have hl : (ConLecheX86.F2.Prove.Walk.Wn.numEntry (ConLecheX86.Hand.KeptTblEntry.softMark (small L) p.S)).1.wn.length = 262144 := List.length_replicate
    exact ar 278921216 2097152 _ (by decide) (by decide) (by rw [hl]; decide)
  ·
    have hl : (ConLecheX86.F2.Prove.Walk.Wn.numEntry (ConLecheX86.Hand.KeptTblEntry.softMark (small L) p.S)).1.wk.nodes.length = 16842752 := List.length_replicate
    exact ar 7114061824 134742016 _ (by decide) (by decide) (by rw [hl]; decide)
  ·
    have hl : ((ConLecheX86.F2.Prove.Walk.Wn.numEntry (ConLecheX86.Hand.KeptTblEntry.softMark (small L) p.S)).1.wk.tab.take (2 * ConLecheX86.Hand.Kept.WkTab.wkFront)).length = 32768 := by
      rw [List.length_take, show (ConLecheX86.F2.Prove.Walk.Wn.numEntry (ConLecheX86.Hand.KeptTblEntry.softMark (small L) p.S)).1.wk.tab.length = ConLecheX86.Hand.Kept.WkTab.wkWords from List.length_replicate]; decide
    exact ar 58265728 262144 _ (by decide) (by decide) (by rw [hl]; decide)
  ·
    have hl : ((ConLecheX86.F2.Prove.Walk.Wn.numEntry (ConLecheX86.Hand.KeptTblEntry.softMark (small L) p.S)).1.wk.tab.drop (2 * ConLecheX86.Hand.Kept.WkTab.wkFront)).length = 16777216 := by
      rw [List.length_drop, show (ConLecheX86.F2.Prove.Walk.Wn.numEntry (ConLecheX86.Hand.KeptTblEntry.softMark (small L) p.S)).1.wk.tab.length = ConLecheX86.Hand.Kept.WkTab.wkWords from List.length_replicate]; decide
    exact ar 7248805888 134217728 _ (by decide) (by decide) (by rw [hl]; decide)

open ConLecheX86.F2.Prove.Kept.SecondX (X2Held X2HeldIs X2Rel X2Img X2Cells X1Cells x2Lg)

def X2Fixed (S b : BitVec 64) : SepProp :=
  ((S + 3892#64) ↦₃₂ 0#32) ∗ ((S + 3876#64) ↦₃₂ BitVec.ofNat 32 1) ∗ ((S + 3880#64) ↦₆₄ b) ∗ (b ↦₆₄* List.replicate (2 ^ x2Lg) 0#64)

def X2Fits (b : BitVec 64) : SepProp := ⌜b.toNat + ConLecheX86.F2.Prove.Kept.SecondX.x2Bytes < 2 ^ 64⌝

theorem x2Held_empty (S b : BitVec 64) : X2Held S b ∅ = X2Fixed S b ∗ X2Fits b := by
  refine SepProp.Entails.antisymm (sepExists_elim fun t => pure_elim fun ht => ?_) ?_
  · obtain ⟨hr, rfl⟩ := ht
    have h1 : t.top = 1 := hr.top.trans (by simp)
    have hon : t.on = 0#32 := hr.on.trans (by simp)
    have hws : t.ws = List.replicate (2 ^ x2Lg) 0#64 := by
      refine List.eq_replicate_iff.mpr ⟨hr.len, fun w hw => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      have h2 := (hr.top_one h1).1 i (hr.len ▸ hi)
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at h2
    unfold X2Cells
    rw [h1, hon, hws]
    exact entails_trans (pure_intro hr.wrap) (Entails.of_eq (sepConj_comm _ _))
  · refine entails_trans (Entails.of_eq (sepConj_comm _ _)) (pure_elim fun hb => ?_)
    exact ConLecheX86.F2.Prove.Kept.SecondX.held_intro (X2Rel.empty hb) rfl

/-! ## The kept tables -/

/-- The kept tables' cells but the limb space's words (`n` of them), the explicit stack's stretch and the entries of the questions asked later. -/
def keptFixed (M : LMap) (S : BitVec 64) (k : KeptW) (n : Nat) : SepProp :=
  X1Cells S k.x ∗ X2Fixed S k.x.base2 ∗ PairCells S k.p ∗ LGCells S k.l ∗ LitCell S k.lr ∗ DCells S oRuleB oRuleM oRuleS k.rule ∗ DCells S oLeqvB oLeqvM oLeqvS k.leqv ∗
    ((S + 928#64) ↦₆₄ k.wb) ∗ ((S + 532#64) ↦₃₂ k.gen) ∗ (k.wb ↦₆₄* k.walk) ∗
    ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 464#64) ↦₃₂ k.irOne) ∗ ((S + 472#64) ↦₆₄ k.ilTop) ∗ ((S + 480#64) ↦₆₄ k.ilK) ∗
    (((S + 712#64) ↦₆₄ ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) ∗ ((S + 720#64) ↦₆₄ BitVec.ofNat 64 n)) ∗ ConLecheX86.Prove.Nat.Node.BoolCells S k.bt k.bf ∗
    k.lbvI.cells S ∗ T1MCells S k.t1m ∗ T2MCells S k.t2m ∗ ((S + 3840#64) ↦₆₄ k.irK48) ∗ tblFixed S k.mem

theorem keptCells_split (M : LMap) (S B : BitVec 64) (k : KeptW) (h2 : k.x.m2 = ∅) (h3 : k.x.off2 = false) :
    ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B k = keptFixed M S k k.lsp.length ∗ X2Fits k.x.base2 ∗ (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S ↦₆₄* k.lsp) ∗
      (memRegion k.mem.fr.xs.top (k.mem.fr.xs.lim.toNat - k.mem.fr.xs.top.toNat) ∗ (X86WP.Heap.pointsToWords32 (S + 58720320#64) k.mem.fr.later.ws)) := by
  unfold ConLecheX86.F2.Prove.View.WholeM.keptCellsW ConLecheX86.F2.Prove.View.irTailW ConLecheX86.Prove.Nat.Node.LimbCells keptFixed
  rw [tblAll_split, ConLecheX86.F2.Prove.Kept.SecondX.xCells_two, h2, h3, ConLecheX86.F2.Prove.Kept.SecondX.heldIs_false, x2Held_empty]
  ac_rfl

set_option maxHeartbeats 1000000 in
/-- **The kept tables' cells at the entry image.** -/
theorem keptFixed_out (L : Nat) (a : ConLecheX86.Check.CallArgs) (inl n : Nat) (lgx lgp lgs lg1 lg2 : Nat) (bt bf mk : BitVec 64) (lsp : List (BitVec 64))
    (hx : lgx ≤ (small L).xmapMaxLog) (hp : lgp ≤ (small L).pairMaxLog) (hs : lgs ≤ (small L).sideMaxLog) (h1 : lg1 ≤ (small L).t1mMaxLog) (h2 : lg2 ≤ (small L).t2mMaxLog)
    (hS : ConLecheX86.Prove.F9.ClCheck.Wof a = p.S)
    (hib : p.ib = p.S + BitVec.ofNat 64 (small L).inst) (hn : p.n = 8 * (2 ^ lgInstM (small L) inl + 2 ^ lgInstM (small L) inl)) :
    Supp (Kq p) (keptFixed (small L) p.S (keptEntry (small L) p.S lgx lgp lgs lg1 lg2 bt bf lsp (lZ (small L) a) (liZ (small L) a) (ConLecheX86.Hand.KeptTblEntry.tblEntry (small L) p.S inl) mk) n) := by
  unfold keptFixed
  dsimp only [keptEntry, lZ, liZ, ConLecheX86.F2.Prove.View.t1Entry, ConLecheX86.F2.Prove.View.sideEntry, ConLecheX86.F2.Prove.View.KeptW.lbvI]
  rw [hS]
  refine supp_sepConj ?_ (supp_sepConj ?_ (supp_sepConj ?_ (supp_sepConj ?_ (supp_sepConj ?_
    (supp_sepConj ?_ (supp_sepConj ?_ (supp_sepConj ?_ (supp_sepConj ?_ (supp_sepConj ?_ (supp_sepConj ?_
    (supp_sepConj ?_ (supp_sepConj ?_ (supp_sepConj ?_ (supp_sepConj ?_ (supp_sepConj ?_ (supp_sepConj ?_
    (supp_sepConj ?_ (supp_sepConj ?_ (supp_sepConj ?_ (supp_sepConj ?_ ?_))))))))))))))))))))
  · unfold X1Cells
    refine supp_sepConj (wd 552 _ (by decide)) <| supp_sepConj (wd 560 _ (by decide)) <| supp_sepConj (wd 568 _ (by decide)) <| supp_sepConj (wd 576 _ (by decide)) <|
      supp_sepConj (wd 584 _ (by decide)) <| supp_sepConj (wd 880 _ (by decide)) <| supp_sepConj (wd 888 _ (by decide)) <| supp_sepConj (wd 2152 _ (by decide)) <|
      supp_sepConj (ar (small L).xmap 268435456 _ (z_xmap L) (by decide) ?_) (ar (small L).xrec 536870912 _ (z_xrec L) (by decide) ?_)
    · simp only [List.length_replicate]
      have := pow_num (b := 25) (n := 33554432) hx (by decide)
      lia
    · simp only [List.length_replicate]
      have : (small L).cXrec = 16777216 := rfl
      lia
  · unfold X2Fixed
    exact supp_sepConj (wd32 3892 _ (by decide)) <| supp_sepConj (wd32 3876 _ (by decide)) <| supp_sepConj (wd 3880 _ (by decide)) <|
      ar (small L).x2 134217728 _ (z_x2 L) (by decide) (by rw [List.length_replicate]; decide)
  · unfold ConLecheX86.Prove.Kept.PairCells
    refine supp_sepConj (wd 600 _ (by decide)) <| supp_sepConj (wd 896 _ (by decide)) <|
      supp_sepConj (ar (small L).pair 134217728 _ (z_pair L) (by decide) ?_) (wd 592 _ (by decide))
    simp only [List.length_replicate]
    have := pow_num (b := 22) (n := 4194304) hp (by decide)
    lia
  · unfold ConLecheX86.Prove.Kept.LGCells ConLecheX86.Prove.Kept.LCells
    refine supp_sepConj (supp_sepConj (wd 664 _ (by decide)) <| supp_sepConj (wd 1480 _ (by decide)) <|
      supp_sepConj (ar (small L).lmemo 67108864 _ (z_lmemo L) (by decide) ?_) (wd 656 _ (by decide))) (wd32 528 _ (by decide))
    simp only [List.length_replicate]
    have := pow_num (b := 21) (n := 2097152) (lgLocal_le a.b.size) (by decide)
    lia
  · exact wd 704 _ (by decide)
  · unfold ConLecheX86.Prove.Kept.DCells
    refine supp_sepConj (wd 904 _ (by decide)) <| supp_sepConj (wd 608 _ (by decide)) <| supp_sepConj (wd 616 _ (by decide)) <|
      supp_sepConj (ar (small L).rulet 16777216 _ (z_rulet L) (by decide) ?_)
        (ar 56098816 524288 _ (by decide) (by decide) (by rw [List.length_replicate, ConLecheX86.Prove.Kept.SPARE_WORDS_eq]; decide))
    simp only [List.length_replicate]
    have := pow_num (b := 20) (n := 1048576) hs (by decide)
    lia
  · unfold ConLecheX86.Prove.Kept.DCells
    refine supp_sepConj (wd 912 _ (by decide)) <| supp_sepConj (wd 624 _ (by decide)) <| supp_sepConj (wd 632 _ (by decide)) <|
      supp_sepConj (ar (small L).leqv 16777216 _ (z_leqv L) (by decide) ?_) supp_emp
    simp only [List.length_replicate]
    have := pow_num (b := 20) (n := 1048576) hs (by decide)
    lia
  · exact wd 928 _ (by decide)
  · exact wd32 532 _ (by decide)
  · refine ar (small L).walk 16777216 _ (z_walk L) (by decide) ?_
    simp only [List.length_replicate] <;> decide
  · exact wd 448 _ (by decide)
  · exact wd 456 _ (by decide)
  · exact wd32 464 _ (by decide)
  · exact wd 472 _ (by decide)
  · exact wd 480 _ (by decide)
  · exact supp_sepConj (wd 712 _ (by decide)) (wd 720 _ (by decide))
  · unfold ConLecheX86.Prove.Nat.Node.BoolCells
    exact supp_sepConj (wd 728 _ (by decide)) (wd 736 _ (by decide))
  · unfold ConLecheX86.Prove.F5.Read.LbvImg.cells
    refine supp_sepConj (wd ConLecheX86.Prove.F5.Read.sLbvBase _ (by decide)) (ar (small L).lbv 67108864 _ (z_lbv L) (by decide) ?_)
    simp only [List.length_replicate] <;> decide
  · unfold ConLecheX86.Prove.Store.T1MCells ConLecheX86.Prove.Store.SideCells
    refine supp_sepConj (supp_sepConj (wd 1536 _ (by decide)) <| supp_sepConj (wd 1544 _ (by decide)) <| supp_sepConj (wd 1552 _ (by decide)) <|
      supp_sepConj (wd 1560 _ (by decide)) <| supp_sepConj (wd 1568 _ (by decide)) (ar (small L).t1m 536870912 _ (z_t1m L) (by decide) ?_))
      (ar32 ((small L).arena - ConLecheX86.F2.Prove.F0.LayoutMap.T1B_BYTES) 268435456 _ (z_t1b L) (by decide) (by rw [List.length_replicate]; decide))
    simp only [List.length_replicate]
    have := pow_num (b := 26) (n := 67108864) h1 (by decide)
    lia
  · unfold ConLecheX86.Prove.Store.T2MCells ConLecheX86.Prove.Store.SideCells
    refine supp_sepConj (wd 1496 _ (by decide)) <| supp_sepConj (wd 1504 _ (by decide)) <| supp_sepConj (wd 1512 _ (by decide)) <|
      supp_sepConj (wd 1520 _ (by decide)) <| supp_sepConj (wd 1528 _ (by decide)) (ar (small L).t2m 268435456 _ (z_t2m L) (by decide) ?_)
    simp only [List.length_replicate]
    have := pow_num (b := 25) (n := 33554432) h2 (by decide)
    lia
  · exact wd 3840 _ (by decide)
  · exact tblFixed_out L inl hib hn

end ConLecheX86.F2.Again
