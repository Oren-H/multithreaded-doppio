import ConLecheX86.F2.Again.SecondFront
import ConLecheX86.F2.Again.ROApart

/-!
# No cell of the front's view is written at 2560

The release proves which cells of its view may differ between its two tries (`F2/Again/OutSupp.lean`, `OutOuter.lean`,
`OutTbl.lean`, `ViewSplit.lean`); there the state block counts as one stretch. Here the same walk over the same cells, with the
state block less the eight bytes at 2560: no cell of the view lies there, or it is read-only. This is a hypothesis of
`rg_cl_fold`'s theorem (`LoFree`), and the reason why the worker may keep its number `lo` in that place.
The proofs are the release's, step by step; the predicate `Kq` and the list `blockParts` differ, and they hold at either of the
two maps (`Far`), where the release needs the small one alone.
-/

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Compose.FrPost.CellsHalfJ5 (lZ liZ)
open ConLecheX86.F2.Compose.FrPostM (g0OfM OFM)
open ConLecheX86.F2.Compose.PinsM.HsuppPE (supp_word64 supp_word32 supp_words64 supp_words32T supp_emp pow_mono lgLocal_le)
open ConLecheX86.F2.Compose.PinsM.HsuppPE (supp_word64 supp_word32 supp_words64 supp_words32T supp_emp)
open ConLecheX86.F2.Compose.PinsM.HsuppPO (supp_pure_sep)
open ConLecheX86.F2.Compose.PinsM.Hsx (supp_bytes supp_bytesRO supp_words32)
open ConLecheX86.F2.Compose.PinsM.Hsx (supp_bytes)
open ConLecheX86.F2.Model.Layout
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap small)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St DG)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St)
open ConLecheX86.F2.Prove.F9.IfaceWholeM (PureW VW)
open ConLecheX86.F2.Prove.Kept.MemoTable
open ConLecheX86.F2.Prove.Kept.SecondX (X2Held X2HeldIs X2Rel X2Img X2Cells X1Cells x2Lg)
open ConLecheX86.F2.Prove.View (KeptW)
open ConLecheX86.F2.Prove.View (wT)
open ConLecheX86.F2.Prove.View.EntryCellsM (keptEntry)
open ConLecheX86.F2.Walk.Support (Supp supp_sepConj supp_memRegion supp_pure)
open ConLecheX86.F2.Walk.Support (Supp supp_sepConj)
open ConLecheX86.Hand.Kept.FrSupp (lpu_cells_supp lx_cells_supp wsc_cells_supp llq_cells_supp pwm_cells_supp hmw_cells_supp ctx_cells_supp ask_cells_supp home_cells_supp)
open ConLecheX86.Hand.Prove.F0.MemoLayout (lgInstM)
open ConLecheX86.Isa.Loose
open ConLecheX86.Prove.F0.Layout (at')
open ConLecheX86.Prove.Kept (XCells PairCells LGCells DCells)
open ConLecheX86.Prove.Store
open ConLecheX86.Prove.Store (T1MCells T2MCells LitCell)
open ConLecheX86.Prove.View (oRuleB oRuleM oRuleS oLeqvB oLeqvM oLeqvS)
open ConLecheX86.F2.Again (Places)
open ConLecheX86.F2.Again (pinsFixed frFixed tblFixed X2Fixed keptFixed viewFixed pow_num)

namespace Doppio.Par.ViewCells

/-- A cell that is read-only, or does not lie in the eight bytes at 2560 of the state block. -/
abbrev Kq (p : Places) : BitVec 64 → HeapCell → Prop := fun x c => InRegion (p.S + 2560#64) 8 x → ∃ b, c = .ro b

/-- The state block, less the count words as in the release's list, and less the word at 2560. -/
def blockParts : List (Nat × Nat) := [(0, 152), (152, 8), (160, 56), (216, 8), (224, 56), (280, 8), (288, 56), (344, 8), (352, 2208), (2568, 1528)]

def inBlk (o n : Nat) : Bool := blockParts.any fun q => q.1 ≤ o && o + n ≤ q.1 + q.2

/-- Bytes of an area above the word at 2560. -/
def inZero (o n : Nat) : Bool := decide (2568 ≤ o) && decide (o + n < 2 ^ 63)

/-- **The map's areas lie above the state block's words**, and their sizes are sizes of memory. -/
class Far (M : LMap) : Prop where
  at_ : ∀ o ∈ [M.env, M.ib, M.pwm, M.ask, M.pair2, M.x2, M.xmap, M.xrec, M.pair, M.lmemo, M.rulet, M.leqv, M.walk, M.lbv, M.t1m, M.t2m, M.arena - ConLecheX86.F2.Prove.F0.LayoutMap.T1B_BYTES], 2568 ≤ o ∧ o < 2 ^ 60
  logs : M.LogsOK
  size : ∀ n ∈ [M.cEnv, M.cIb, M.cXrec], n < 2 ^ 50
  log : ∀ n ∈ [M.xmapMaxLog, M.pairMaxLog, M.sideMaxLog, M.t1mMaxLog, M.t2mMaxLog], n ≤ 40

theorem in_far {o : Nat} (h : 2568 ≤ o ∧ o < 2 ^ 60) : inZero o 1152921504606846976 = true := by
  unfold inZero; rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; lia

theorem z_env (M : LMap) [h : Far M] : inZero M.env 1152921504606846976 = true := in_far (h.at_ _ (by simp only [List.mem_cons, true_or, or_true]))

theorem z_ib (M : LMap) [h : Far M] : inZero M.ib 1152921504606846976 = true := in_far (h.at_ _ (by simp only [List.mem_cons, true_or, or_true]))

theorem z_pwm (M : LMap) [h : Far M] : inZero M.pwm 1152921504606846976 = true := in_far (h.at_ _ (by simp only [List.mem_cons, true_or, or_true]))

theorem z_ask (M : LMap) [h : Far M] : inZero M.ask 1152921504606846976 = true := in_far (h.at_ _ (by simp only [List.mem_cons, true_or, or_true]))

theorem z_pair2 (M : LMap) [h : Far M] : inZero M.pair2 1152921504606846976 = true := in_far (h.at_ _ (by simp only [List.mem_cons, true_or, or_true]))

theorem z_x2 (M : LMap) [h : Far M] : inZero M.x2 1152921504606846976 = true := in_far (h.at_ _ (by simp only [List.mem_cons, true_or, or_true]))

theorem z_xmap (M : LMap) [h : Far M] : inZero M.xmap 1152921504606846976 = true := in_far (h.at_ _ (by simp only [List.mem_cons, true_or, or_true]))

theorem z_xrec (M : LMap) [h : Far M] : inZero M.xrec 1152921504606846976 = true := in_far (h.at_ _ (by simp only [List.mem_cons, true_or, or_true]))

theorem z_pair (M : LMap) [h : Far M] : inZero M.pair 1152921504606846976 = true := in_far (h.at_ _ (by simp only [List.mem_cons, true_or, or_true]))

theorem z_lmemo (M : LMap) [h : Far M] : inZero M.lmemo 1152921504606846976 = true := in_far (h.at_ _ (by simp only [List.mem_cons, true_or, or_true]))

theorem z_rulet (M : LMap) [h : Far M] : inZero M.rulet 1152921504606846976 = true := in_far (h.at_ _ (by simp only [List.mem_cons, true_or, or_true]))

theorem z_leqv (M : LMap) [h : Far M] : inZero M.leqv 1152921504606846976 = true := in_far (h.at_ _ (by simp only [List.mem_cons, true_or, or_true]))

theorem z_walk (M : LMap) [h : Far M] : inZero M.walk 1152921504606846976 = true := in_far (h.at_ _ (by simp only [List.mem_cons, true_or, or_true]))

theorem z_lbv (M : LMap) [h : Far M] : inZero M.lbv 1152921504606846976 = true := in_far (h.at_ _ (by simp only [List.mem_cons, true_or, or_true]))

theorem z_t1m (M : LMap) [h : Far M] : inZero M.t1m 1152921504606846976 = true := in_far (h.at_ _ (by simp only [List.mem_cons, true_or, or_true]))

theorem z_t2m (M : LMap) [h : Far M] : inZero M.t2m 1152921504606846976 = true := in_far (h.at_ _ (by simp only [List.mem_cons, true_or, or_true]))

theorem z_t1b (M : LMap) [h : Far M] : inZero (M.arena - ConLecheX86.F2.Prove.F0.LayoutMap.T1B_BYTES) 1152921504606846976 = true := in_far (h.at_ _ (by simp only [List.mem_cons, true_or, or_true]))

/-- The full map's areas. -/
instance : Far ConLecheX86.F2.Prove.F0.LayoutMap.full where
  at_ := by decide
  logs := ConLecheX86.F2.Prove.F0.LayoutMap.full_logsOK
  size := by decide
  log := by decide

/-- The small map's areas; their places do not depend on the region's size. -/
instance (L : Nat) : Far (small L) where
  at_ := (by decide : ∀ o ∈ [(small 0).env, (small 0).ib, (small 0).pwm, (small 0).ask, (small 0).pair2, (small 0).x2, (small 0).xmap, (small 0).xrec, (small 0).pair, (small 0).lmemo, (small 0).rulet, (small 0).leqv, (small 0).walk, (small 0).lbv, (small 0).t1m, (small 0).t2m, (small 0).arena - ConLecheX86.F2.Prove.F0.LayoutMap.T1B_BYTES], 2568 ≤ o ∧ o < 2 ^ 60)
  logs := ConLecheX86.F2.Prove.F0.LayoutMap.small_logsOK L
  size := (by decide : ∀ n ∈ [(small 0).cEnv, (small 0).cIb, (small 0).cXrec], n < 2 ^ 50)
  log := (by decide : ∀ n ∈ [(small 0).xmapMaxLog, (small 0).pairMaxLog, (small 0).sideMaxLog, (small 0).t1mMaxLog, (small 0).t2mMaxLog], n ≤ 40)

/-- The stretches whose places differ from call to call lie beside the word at 2560. -/
class Apart (p : Places) : Prop where
  out : ∀ q ∈ [(p.S + 8192#64, 4 * p.nh), (p.ib, p.n), (p.db, p.dl), (p.bb, p.bl), (p.ob, p.ol)], ∀ x, InRegion q.1 q.2 x → ¬ InRegion (p.S + 2560#64) 8 x

theorem two_apart {S x : BitVec 64} {o n : Nat} (hd : o + n ≤ 2560 ∨ 2568 ≤ o) (h : o + n < 2 ^ 63) (hx : (x - (S + BitVec.ofNat 64 o)).toNat < n) : ¬ InRegion (S + 2560#64) 8 x := by
  have e1 : (BitVec.ofNat 64 o).toNat = o := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by lia)
  unfold InRegion
  generalize BitVec.ofNat 64 o = u at *
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- A byte of the state block away from the word at 2560. -/
theorem blk_out {p : Places} {o n : Nat} (h : inBlk o n = true) : ∀ x b, (x - (p.S + BitVec.ofNat 64 o)).toNat < n → Kq p x (.rw b) := by
  intro x b hx hin
  obtain ⟨q, hq, h⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  have h1 : ∀ q ∈ blockParts, (q.1 + q.2 ≤ 2560 ∨ 2568 ≤ q.1) ∧ q.1 + q.2 < 2 ^ 63 := by decide
  obtain ⟨h2, h3⟩ := h1 q hq
  exact absurd hin (two_apart (by lia) (by lia) hx)

/-- A byte of an area above the word. -/
theorem zero_out {p : Places} {o n : Nat} (h : inZero o n = true) : ∀ x b, (x - (p.S + BitVec.ofNat 64 o)).toNat < n → Kq p x (.rw b) := by
  intro x b hx hin
  unfold inZero at h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  exact absurd hin (two_apart (Or.inr h.1) h.2 hx)

theorem far_out {p : Places} {o n N : Nat} (h : inZero o N = true) (hn : n ≤ N) : ∀ x b, (x - (p.S + BitVec.ofNat 64 o)).toNat < n → Kq p x (.rw b) :=
  fun x b hx => zero_out h x b (Nat.lt_of_lt_of_le hx hn)

/-- A byte of one of the five stretches behind the block and the areas. -/
theorem part_out {p : Places} [hA : Apart p] {b : BitVec 64} {n : Nat} (h : (b, n) ∈ [(p.S + 8192#64, 4 * p.nh), (p.ib, p.n), (p.db, p.dl), (p.bb, p.bl), (p.ob, p.ol)]) :
    ∀ x c, (x - b).toNat < n → Kq p x (.rw c) :=
  fun x _ hx hin => absurd hin (hA.out _ h x hx)

variable {p : Places} [Apart p]

theorem wd (o : Nat) (v : BitVec 64) (h : inBlk o 8 = true) : Supp (Kq p) ((p.S + BitVec.ofNat 64 o) ↦₆₄ v) := supp_word64 _ v (blk_out h)

theorem wd32 (o : Nat) (v : BitVec 32) (h : inBlk o 4 = true) : Supp (Kq p) ((p.S + BitVec.ofNat 64 o) ↦₃₂ v) := supp_word32 _ v (blk_out h)

/-- Words in an area above the word. -/
theorem ar (o n : Nat) (ws : List (BitVec 64)) (h : inZero o n = true) (hn : n < 2 ^ 63) (hl : 8 * ws.length ≤ n) : Supp (Kq p) ((p.S + BitVec.ofNat 64 o) ↦₆₄* ws) :=
  supp_words64 ws _ (by lia) fun x b hx => zero_out h x b (by lia)

theorem ar32 (o n : Nat) (ws : List (BitVec 32)) (h : inZero o n = true) (hn : n < 2 ^ 63) (hl : 4 * ws.length ≤ n) :
    Supp (Kq p) (X86WP.Heap.pointsToWords32 (p.S + BitVec.ofNat 64 o) ws) :=
  supp_words32T ws _ (by lia) fun x b hx => zero_out h x b (by lia)

theorem arReg (o n : Nat) (h : inZero o n = true) : Supp (Kq p) (memRegion (p.S + BitVec.ofNat 64 o) n) := supp_memRegion _ _ (zero_out h)

/-- Words in one of the five stretches. -/
theorem pt64 {b : BitVec 64} {n : Nat} (h : (b, n) ∈ [(p.S + 8192#64, 4 * p.nh), (p.ib, p.n), (p.db, p.dl), (p.bb, p.bl), (p.ob, p.ol)]) (ws : List (BitVec 64))
    (hn : n ≤ 2 ^ 64) (hl : 8 * ws.length ≤ n) : Supp (Kq p) (b ↦₆₄* ws) :=
  supp_words64 ws _ (by lia) fun x c hx => part_out h x c (by lia)

theorem pt32 {b : BitVec 64} {n : Nat} (h : (b, n) ∈ [(p.S + 8192#64, 4 * p.nh), (p.ib, p.n), (p.db, p.dl), (p.bb, p.bl), (p.ob, p.ol)]) (ws : List (BitVec 32))
    (hn : n ≤ 2 ^ 64) (hl : 4 * ws.length ≤ n) : Supp (Kq p) (X86WP.Heap.pointsToWords32 b ws) :=
  supp_words32T ws _ (by lia) fun x c hx => part_out h x c (by lia)

/-- **ENV's cells at the entry image.** -/
theorem env_out (M : LMap) [Far M] : Supp (Kq p) (ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR p.S (ConLecheX86.F2.Compose.FrPost.FrameM.envEntryM M p.S)) := by
  unfold ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR
  dsimp only [ConLecheX86.F2.Compose.FrPost.FrameM.envEntryM]
  refine supp_sepConj (wd 1248 _ (by decide)) <| supp_sepConj (wd 1264 _ (by decide)) <| supp_sepConj (wd 536 _ (by decide)) <| supp_sepConj (wd 544 _ (by decide)) <|
    supp_sepConj (wd 1392 _ (by decide)) <| supp_sepConj (wd 1400 _ (by decide)) <| supp_sepConj (wd 1448 _ (by decide)) <|
    supp_sepConj (ar M.env 1152921504606846976 _ (z_env M) (by decide) ?_) <| supp_sepConj (ar W_OVL 16777216 _ (by decide) (by decide) ?_) <|
    supp_sepConj (ar W_OVLMAP 16777216 _ (by decide) (by decide) ?_) (ar W_OVLREC 201326592 _ (by decide) (by decide) ?_)
  · simp only [List.length_replicate]
    have := (inferInstance : Far M).size M.cEnv (by simp only [List.mem_cons, true_or, or_true])
    lia
  · simp only [List.length_replicate]
    have : C_OVL = 1048576 := rfl
    lia
  · simp only [List.length_replicate]
    have : C_OVLMAP_LOG = 21 := rfl
    rw [this]; decide
  · simp only [List.length_replicate]
    have : C_OVLREC = 201326592 := rfl
    lia

/-- **The knot's words.** -/
theorem knot_out (lim : BitVec 64) (φ : Nat) (e : Bool) : Supp (Kq p) (ConLecheX86.Prove.F7.KnotWords p.S lim φ e) := by
  unfold ConLecheX86.Prove.F7.KnotWords ConLecheX86.Prove.F7.LimitCell ConLecheX86.Prove.F7.FuelCell ConLecheX86.Prove.F7.TowerCell
  exact supp_sepConj (wd 56 _ (by decide)) (supp_sepConj (wd 64 _ (by decide)) (wd 1240 _ (by decide)))

/-- **The capped map's words.** -/
theorem cap_out (g : ConLecheX86.Compose.OuterCap.CapG) : Supp (Kq p) (ConLecheX86.F2.Compose.OuterCap.capWords p.S g) := by
  unfold ConLecheX86.F2.Compose.OuterCap.capWords
  exact supp_sepConj (wd _ _ (by decide)) <| supp_sepConj (wd _ _ (by decide)) <| supp_sepConj (wd _ _ (by decide)) <| supp_sepConj (wd _ _ (by decide)) <|
    supp_sepConj (wd _ _ (by decide)) <| supp_sepConj (wd _ _ (by decide)) <| supp_sepConj (wd _ _ (by decide)) <| supp_sepConj (wd _ _ (by decide)) <|
    supp_sepConj (wd _ _ (by decide)) <| supp_sepConj (wd _ _ (by decide)) <| supp_sepConj (wd _ _ (by decide)) (wd _ _ (by decide))

/-- **The room of the inductives' block.** -/
theorem ib_out [XHost] {L2 : ConLecheX86.Model.Lim2} (M : LMap) [Far M] (B : BitVec 64) (σ : St L2) :
    Supp (Kq p) (ConLecheX86.F2.Compose.OuterF11M.cells (L2 := L2) M p.S B σ (ConLecheX86.F2.Compose.FrPost.CellsM.ibEntryM M p.S)) := by
  rw [ConLecheX86.F2.Compose.OuterF11M.cells_eq]
  refine supp_pure_sep fun hp => ?_
  have hc := (inferInstance : Far M).size M.cIb (by simp only [List.mem_cons, true_or, or_true])
  have hIB : ∀ x b, (x - (p.S + BitVec.ofNat 64 M.ib)).toNat < M.cIb → Kq p x (.rw b) := fun x b hx => zero_out (z_ib M) x b (by lia)
  have hlim : (p.S + BitVec.ofNat 64 (M.ib + M.cIb)).toNat - (p.S + BitVec.ofNat 64 M.ib).toNat = M.cIb := hp.1.2.2.2
  unfold ConLecheX86.Prove.F11.IbRoom
  refine supp_sepConj (supp_sepConj (wd 936 _ (by decide)) (supp_sepConj (wd 944 _ (by decide)) (supp_sepConj (wd 952 _ (by decide)) (supp_memRegion _ _ fun x b hx => hIB x b ?_))))
    (supp_memRegion _ _ fun x b hx => ?_)
  · change (x - (p.S + BitVec.ofNat 64 M.ib)).toNat < (p.S + BitVec.ofNat 64 (M.ib + M.cIb)).toNat - (p.S + BitVec.ofNat 64 M.ib).toNat at hx
    lia
  · change (x - (p.S + BitVec.ofNat 64 M.ib)).toNat < (p.S + BitVec.ofNat 64 M.ib).toNat - (p.S + BitVec.ofNat 64 M.ib).toNat at hx
    lia

theorem supp_ro [XHost] {P : SepProp} (h : ConLecheX86.F2.Again.ROne P) : Supp (Kq p) P := fun g hg => ⟨fun x c hc _ => (h.ro g hg).1 x c hc, (h.ro g hg).2⟩

theorem cls_out [XHost] : Supp (Kq p) (ConLecheX86.Prove.F1.PsStr.clsAddr ↦ᵣ ConLecheX86.Prove.F1.PsStr.clsBytes) :=
  supp_ro (ConLecheX86.F2.Again.rOne_bytes _ _ (by rw [ConLecheX86.Prove.F1.PsStr.clsBytes_length]; decide))

theorem tab_out [XHost] : Supp (Kq p) ConLecheX86.Prove.PinsC16.PinTabs := by
  refine supp_ro ?_
  unfold ConLecheX86.Prove.PinsC16.PinTabs
  exact (ConLecheX86.F2.Again.rOne_bytes _ _ (by rw [ConLecheX86.Prove.Pins.Tabs.dumpLits_length]; decide)).sep <| (ConLecheX86.F2.Again.rOne_bytes _ _ (by rw [ConLecheX86.Prove.Pins.Tabs.opHoff_length]; decide)).sep <|
    (ConLecheX86.F2.Again.rOne_bytes _ _ (by rw [ConLecheX86.Prove.Pins.Tabs.opHlen_length]; decide)).sep <| (ConLecheX86.F2.Again.rOne_bytes _ _ (by rw [ConLecheX86.Prove.Pins.Tabs.opField_length]; decide)).sep <|
    (ConLecheX86.F2.Again.rOne_bytes _ _ (by rw [ConLecheX86.Prove.Pins.Tabs.opLits_length]; decide)).sep <| (ConLecheX86.F2.Again.rOne_bytes _ _ (by rw [ConLecheX86.Prove.Pins.Tabs.blobLits_length]; decide)).sep
    (ConLecheX86.F2.Again.rOne_bytes _ _ (by rw [ConLecheX86.Prove.Pins.Tabs.idnameCls_length]; decide))

/-- **The pins' cells at the entry image**; the read-only ones may lie anywhere. -/
theorem pins_out [XHost] {L2 : ConLecheX86.Model.Lim2} (σ : St L2) (pins sb : BitVec 64) (sbuf : List (BitVec 8)) (cap : Nat) (hsz : σ.pst.buf.size ≤ 2 ^ 64) :
    Supp (Kq p) (pinsFixed p.S σ (ConLecheX86.Compose.FrPost.C16.pinsEntry p.S pins sb sbuf cap)) := by
  have hPN : ∀ c len, c + len ≤ 8388608 → ∀ x b, (x - (p.S + 268435456#64 + BitVec.ofNat 64 c)).toNat < len → Kq p x (.rw b) := by
    intro c len h x b hx
    refine zero_out (p := p) (o := 268435456) (n := 8388608) (by decide) x b ?_
    show (x - (p.S + 268435456#64)).toNat < 8388608
    generalize p.S + 268435456#64 = c0 at hx ⊢
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  show Supp _ (ConLecheX86.Prove.Pins.PinWords p.S pins σ.pst ∗ (pins ↦ᵣ ConLecheX86.Prove.Pins.bitsOf σ.pst.buf) ∗ ((p.S + 268435456#64) ↦₆₄* List.replicate 2048 0) ∗
    ((p.S + 268435456#64 + 2097152#64) ↦ₛ List.replicate 4194304 0) ∗
    (((p.S + 840#64) ↦₆₄ (p.S + 268435456#64)) ∗ ConLecheX86.Prove.Pins.ScratchCells (p.S + 268435456#64) ⟨List.replicate 4096 0, List.replicate 131072 0⟩ ∗ ((p.S + 864#64) ↦₆₄* [0, 0]) ∗
      ((p.S + 1616#64) ↦₆₄ sb) ∗ ((p.S + 2176#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ (ConLecheX86.Prove.F1.PsStr.clsAddr ↦ᵣ ConLecheX86.Prove.F1.PsStr.clsBytes) ∗ ConLecheX86.Prove.PinsC16.PinTabs))
  refine supp_sepConj ?_ (supp_sepConj ?_ (supp_sepConj ?_ (supp_sepConj ?_ (supp_sepConj (wd 840 _ (by decide)) (supp_sepConj ?_ (supp_sepConj ?_
    (supp_sepConj (wd 1616 _ (by decide)) (supp_sepConj (wd 2176 _ (by decide)) (supp_sepConj cls_out tab_out)))))))))
  · unfold ConLecheX86.Prove.Pins.PinWords
    exact supp_sepConj (wd 1416 _ (by decide)) (supp_sepConj (wd 1424 _ (by decide)) (supp_sepConj (wd 848 _ (by decide)) (wd 856 _ (by decide))))
  · refine supp_bytesRO _ _ (by rw [ConLecheX86.Prove.Pins.bitsOf_length]; exact hsz) fun x b hx => ?_
    exact fun _ => ⟨b, rfl⟩
  · exact ar 268435456 8388608 _ (by decide) (by decide) (by simp only [List.length_replicate]; lia)
  · refine supp_bytes _ _ fun x b hx => hPN 2097152 4194304 (by decide) x b ?_
    simp only [List.length_replicate] at hx
    exact hx
  · unfold ConLecheX86.Prove.Pins.ScratchCells
    refine supp_sepConj ?_ ?_
    · refine supp_words32 _ _ (by simp only [List.length_replicate]; lia) fun x b hx => hPN 16384 16384 (by decide) x b ?_
      simp only [List.length_replicate] at hx
      lia
    · refine supp_words64 _ _ (by simp only [List.length_replicate]; lia) fun x b hx => hPN 32768 1048576 (by decide) x b ?_
      simp only [List.length_replicate] at hx
      lia
  · refine supp_words64 _ _ (by simp only [List.length_cons, List.length_nil]; lia) fun x b hx => blk_out (p := p) (o := 864) (n := 16) (by decide) x b ?_
    simp only [List.length_cons, List.length_nil] at hx
    lia

theorem decl_out (d : ConLecheX86.Prove.F1.Decl.DeclImg) (h1 : p.db = d.db) (h2 : p.dl = 8 * d.dw.length) (h3 : p.bb = d.bb) (h4 : p.bl = 8 * d.bw.length) (h5 : p.dl ≤ 2 ^ 64) (h6 : p.bl ≤ 2 ^ 64) :
    Supp (Kq p) (ConLecheX86.Prove.F1.Decl.DeclCells p.S d) := by
  unfold ConLecheX86.Prove.F1.Decl.DeclCells
  refine supp_sepConj (wd 1080 _ (by decide)) <| supp_sepConj (wd 1088 _ (by decide)) <| supp_sepConj (wd 1096 _ (by decide)) <| supp_sepConj (wd 1112 _ (by decide)) <|
    supp_sepConj (wd 1120 _ (by decide)) <| supp_sepConj (wd 1128 _ (by decide)) <| supp_sepConj ?_ ?_
  · rw [← h1]; exact pt64 (n := p.dl) (by simp) _ h5 (by lia)
  · rw [← h3]; exact pt64 (n := p.bl) (by simp) _ h6 (by lia)

theorem order_out (ob : BitVec 64) (os : List (BitVec 32)) (h1 : p.ob = ob) (h2 : p.ol = 4 * os.length) (h3 : p.ol ≤ 2 ^ 64) :
    Supp (Kq p) (ConLecheX86.Prove.F9.Decl.OrderCells p.S ob os) := by
  unfold ConLecheX86.Prove.F9.Decl.OrderCells
  refine supp_sepConj (wd 1192 _ (by decide)) (supp_sepConj (wd 1200 _ (by decide)) ?_)
  rw [← h1]; exact pt32 (n := p.ol) (by simp) _ h3 (by lia)

theorem hs_out (hs : List (BitVec 32)) (h : p.nh = hs.length) (h2 : 4 * hs.length ≤ 2 ^ 64) : Supp (Kq p) (ConLecheX86.Prove.Store.pointsToWords32 (p.S + 8192#64) hs) :=
  supp_words32 hs _ h2 fun x c hx => part_out (b := p.S + 8192#64) (n := 4 * p.nh) (by simp) x c (by lia)

/-- **The tenants' cells at the entry image.** -/
theorem frFixed_out (M : LMap) [Far M] (xb xl : BitVec 64) :
    Supp (Kq p) (frFixed p.S (frEntry (p.S + BitVec.ofNat 64 M.pwm) xb xl (p.S + BitVec.ofNat 64 M.ask) (p.S + BitVec.ofNat 64 M.pair2))) := by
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
  refine supp_sepConj (pwm_cells_supp p.S _ (by simp only [frEntry, ConLecheX86.Hand.Kept.FrPwm.entry, List.length_replicate]) (blk_out (by decide)) (blk_out (by decide)) (far_out (z_pwm M) (by decide))) ?_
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
    (by simp only [frEntry, ConLecheX86.Hand.Kept.FrAsk.entry, List.length_replicate]) (zero_out (by decide)) (zero_out (by decide)) (blk_out (by decide)) (far_out (z_ask M) (by decide))) ?_
  exact supp_sepConj (home_cells_supp p.S _ (by simp only [frEntry, ConLecheX86.Hand.Kept.FrHome.entry, List.length_replicate]) (blk_out (by decide)) (blk_out (by decide)) (far_out (z_pair2 M) (by decide)))
    (ConLecheX86.Hand.Kept.FrSupp.len_cell_supp p.S _ (blk_out (by decide)))

/-- **The memo field's cells at the entry image**, when the instantiation memo's used part is one of the stretches. -/
theorem tblFixed_out (M : LMap) [Far M] (inl : Nat) (hib : p.ib = p.S + BitVec.ofNat 64 M.inst) (hn : p.n = 8 * (2 ^ lgInstM M inl + 2 ^ lgInstM M inl)) :
    Supp (Kq p) (tblFixed p.S (ConLecheX86.Hand.KeptTblEntry.tblEntry M p.S inl)) := by
  have hlg : 2 ^ lgInstM M inl ≤ 2 ^ 21 := Nat.pow_le_pow_right (by decide) (ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM_le M inl)
  have hIN : ∀ x b, (x - (p.S + BitVec.ofNat 64 M.inst)).toNat < p.n → Kq p x (.rw b) := fun x b hx => part_out (b := p.ib) (n := p.n) (by simp) x b (by rw [hib]; exact hx)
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
    (supp_sepConj (wd 640 _ (by decide)) (frFixed_out M _ _))
  ·
    refine supp_words64 _ _ (by rw [List.length_replicate]; lia) fun x b hx => hIN x b ?_
    rw [List.length_replicate] at hx
    rw [hn]
    change (x - (p.S + BitVec.ofNat 64 M.inst)).toNat < 8 * 2 ^ lgInstM M inl at hx
    lia
  ·
    refine supp_words64 _ _ (by rw [List.length_replicate]; lia) fun x b hx => hIN x b ?_
    rw [List.length_replicate] at hx
    rw [hn]
    change (x - (p.S + BitVec.ofNat 64 M.inst + BitVec.ofNat 64 (2 ^ lgInstM M inl * 8))).toNat < 8 * 2 ^ lgInstM M inl at hx
    generalize 2 ^ lgInstM M inl = k at hx hlg ⊢
    have hd : (BitVec.ofNat 64 (k * 8)).toNat = k * 8 := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by lia)
    generalize BitVec.ofNat 64 (k * 8) = d at hx hd
    generalize p.S + BitVec.ofNat 64 M.inst = c at hx ⊢
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  ·
    exact ar 2490368 147456 _ (by decide) (by decide) (by rw [List.length_replicate, LONG_WORDS_eq]; decide)
  ·
    have hl : (ConLecheX86.F2.Prove.Walk.Wn.numEntry (ConLecheX86.Hand.KeptTblEntry.softMark M p.S)).1.wn.length = 262144 := List.length_replicate
    exact ar 278921216 2097152 _ (by decide) (by decide) (by rw [hl]; decide)
  ·
    have hl : (ConLecheX86.F2.Prove.Walk.Wn.numEntry (ConLecheX86.Hand.KeptTblEntry.softMark M p.S)).1.wk.nodes.length = 16842752 := List.length_replicate
    exact ar 7114061824 134742016 _ (by decide) (by decide) (by rw [hl]; decide)
  ·
    have hl : ((ConLecheX86.F2.Prove.Walk.Wn.numEntry (ConLecheX86.Hand.KeptTblEntry.softMark M p.S)).1.wk.tab.take (2 * ConLecheX86.Hand.Kept.WkTab.wkFront)).length = 32768 := by
      rw [List.length_take, show (ConLecheX86.F2.Prove.Walk.Wn.numEntry (ConLecheX86.Hand.KeptTblEntry.softMark M p.S)).1.wk.tab.length = ConLecheX86.Hand.Kept.WkTab.wkWords from List.length_replicate]; decide
    exact ar 58265728 262144 _ (by decide) (by decide) (by rw [hl]; decide)
  ·
    have hl : ((ConLecheX86.F2.Prove.Walk.Wn.numEntry (ConLecheX86.Hand.KeptTblEntry.softMark M p.S)).1.wk.tab.drop (2 * ConLecheX86.Hand.Kept.WkTab.wkFront)).length = 16777216 := by
      rw [List.length_drop, show (ConLecheX86.F2.Prove.Walk.Wn.numEntry (ConLecheX86.Hand.KeptTblEntry.softMark M p.S)).1.wk.tab.length = ConLecheX86.Hand.Kept.WkTab.wkWords from List.length_replicate]; decide
    exact ar 7248805888 134217728 _ (by decide) (by decide) (by rw [hl]; decide)

set_option maxHeartbeats 1000000 in
/-- **The kept tables' cells at the entry image.** -/
theorem keptFixed_out (M : LMap) [Far M] (a : ConLecheX86.Check.CallArgs) (inl n : Nat) (lgx lgp lgs lg1 lg2 : Nat) (bt bf mk : BitVec 64) (lsp : List (BitVec 64))
    (hx : lgx ≤ M.xmapMaxLog) (hp : lgp ≤ M.pairMaxLog) (hs : lgs ≤ M.sideMaxLog) (h1 : lg1 ≤ M.t1mMaxLog) (h2 : lg2 ≤ M.t2mMaxLog)
    (hS : ConLecheX86.Prove.F9.ClCheck.Wof a = p.S)
    (hib : p.ib = p.S + BitVec.ofNat 64 M.inst) (hn : p.n = 8 * (2 ^ lgInstM M inl + 2 ^ lgInstM M inl)) :
    Supp (Kq p) (keptFixed M p.S (keptEntry M p.S lgx lgp lgs lg1 lg2 bt bf lsp (lZ M a) (liZ M a) (ConLecheX86.Hand.KeptTblEntry.tblEntry M p.S inl) mk) n) := by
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
      supp_sepConj (ar M.xmap 1152921504606846976 _ (z_xmap M) (by decide) ?_) (ar M.xrec 1152921504606846976 _ (z_xrec M) (by decide) ?_)
    · simp only [List.length_replicate]
      have := pow_num (b := 40) (n := 1099511627776) (Nat.le_trans hx ((inferInstance : Far M).log M.xmapMaxLog (by simp only [List.mem_cons, true_or, or_true]))) (by decide)
      lia
    · simp only [List.length_replicate]
      have := (inferInstance : Far M).size M.cXrec (by simp only [List.mem_cons, true_or, or_true])
      lia
  · unfold X2Fixed
    exact supp_sepConj (wd32 3892 _ (by decide)) <| supp_sepConj (wd32 3876 _ (by decide)) <| supp_sepConj (wd 3880 _ (by decide)) <|
      ar M.x2 1152921504606846976 _ (z_x2 M) (by decide) (by rw [List.length_replicate]; decide)
  · unfold ConLecheX86.Prove.Kept.PairCells
    refine supp_sepConj (wd 600 _ (by decide)) <| supp_sepConj (wd 896 _ (by decide)) <|
      supp_sepConj (ar M.pair 1152921504606846976 _ (z_pair M) (by decide) ?_) (wd 592 _ (by decide))
    simp only [List.length_replicate]
    have := pow_num (b := 40) (n := 1099511627776) (Nat.le_trans hp ((inferInstance : Far M).log M.pairMaxLog (by simp only [List.mem_cons, true_or, or_true]))) (by decide)
    lia
  · unfold ConLecheX86.Prove.Kept.LGCells ConLecheX86.Prove.Kept.LCells
    refine supp_sepConj (supp_sepConj (wd 664 _ (by decide)) <| supp_sepConj (wd 1480 _ (by decide)) <|
      supp_sepConj (ar M.lmemo 1152921504606846976 _ (z_lmemo M) (by decide) ?_) (wd 656 _ (by decide))) (wd32 528 _ (by decide))
    simp only [List.length_replicate]
    have := pow_num (b := 21) (n := 2097152) (lgLocal_le a.b.size) (by decide)
    lia
  · exact wd 704 _ (by decide)
  · unfold ConLecheX86.Prove.Kept.DCells
    refine supp_sepConj (wd 904 _ (by decide)) <| supp_sepConj (wd 608 _ (by decide)) <| supp_sepConj (wd 616 _ (by decide)) <|
      supp_sepConj (ar M.rulet 1152921504606846976 _ (z_rulet M) (by decide) ?_)
        (ar 56098816 524288 _ (by decide) (by decide) (by rw [List.length_replicate, ConLecheX86.Prove.Kept.SPARE_WORDS_eq]; decide))
    simp only [List.length_replicate]
    have := pow_num (b := 40) (n := 1099511627776) (Nat.le_trans hs ((inferInstance : Far M).log M.sideMaxLog (by simp only [List.mem_cons, true_or, or_true]))) (by decide)
    lia
  · unfold ConLecheX86.Prove.Kept.DCells
    refine supp_sepConj (wd 912 _ (by decide)) <| supp_sepConj (wd 624 _ (by decide)) <| supp_sepConj (wd 632 _ (by decide)) <|
      supp_sepConj (ar M.leqv 1152921504606846976 _ (z_leqv M) (by decide) ?_) supp_emp
    simp only [List.length_replicate]
    have := pow_num (b := 40) (n := 1099511627776) (Nat.le_trans hs ((inferInstance : Far M).log M.sideMaxLog (by simp only [List.mem_cons, true_or, or_true]))) (by decide)
    lia
  · exact wd 928 _ (by decide)
  · exact wd32 532 _ (by decide)
  · refine ar M.walk 1152921504606846976 _ (z_walk M) (by decide) ?_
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
    refine supp_sepConj (wd ConLecheX86.Prove.F5.Read.sLbvBase _ (by decide)) (ar M.lbv 1152921504606846976 _ (z_lbv M) (by decide) ?_)
    simp only [List.length_replicate] <;> decide
  · unfold ConLecheX86.Prove.Store.T1MCells ConLecheX86.Prove.Store.SideCells
    refine supp_sepConj (supp_sepConj (wd 1536 _ (by decide)) <| supp_sepConj (wd 1544 _ (by decide)) <| supp_sepConj (wd 1552 _ (by decide)) <|
      supp_sepConj (wd 1560 _ (by decide)) <| supp_sepConj (wd 1568 _ (by decide)) (ar M.t1m 1152921504606846976 _ (z_t1m M) (by decide) ?_))
      (ar32 (M.arena - ConLecheX86.F2.Prove.F0.LayoutMap.T1B_BYTES) 1152921504606846976 _ (z_t1b M) (by decide) (by rw [List.length_replicate]; decide))
    simp only [List.length_replicate]
    have := pow_num (b := 40) (n := 1099511627776) (Nat.le_trans h1 ((inferInstance : Far M).log M.t1mMaxLog (by simp only [List.mem_cons, true_or, or_true]))) (by decide)
    lia
  · unfold ConLecheX86.Prove.Store.T2MCells ConLecheX86.Prove.Store.SideCells
    refine supp_sepConj (wd 1496 _ (by decide)) <| supp_sepConj (wd 1504 _ (by decide)) <| supp_sepConj (wd 1512 _ (by decide)) <|
      supp_sepConj (wd 1520 _ (by decide)) <| supp_sepConj (wd 1528 _ (by decide)) (ar M.t2m 1152921504606846976 _ (z_t2m M) (by decide) ?_)
    simp only [List.length_replicate]
    have := pow_num (b := 40) (n := 1099511627776) (Nat.le_trans h2 ((inferInstance : Far M).log M.t2mMaxLog (by simp only [List.mem_cons, true_or, or_true]))) (by decide)
    lia
  · exact wd 3840 _ (by decide)
  · exact tblFixed_out M inl hib hn

/-- **The rest lies beside the word at 2560**, at either map. -/
theorem viewFixed_out [XHost] {L2 : ConLecheX86.Model.Lim2} {p : Places} [Apart p] (M : LMap) [Far M] (B : BitVec 64) (inl : Nat) (σ : St L2) (st : ConLecheX86.Model.Store) (hs : List (BitVec 32)) (a : CallArgs) (n : Nat)
    (wi : ConLecheX86.Prove.F1.PgView.LImg) (cg : ConLecheX86.Compose.OuterCap.CapG) (hS : ConLecheX86.Prove.F9.ClCheck.Wof a = p.S) (hnh : p.nh = hs.length) (hh : 4 * hs.length ≤ 2 ^ 64)
    (hib : p.ib = p.S + BitVec.ofNat 64 M.inst)
    (hn : p.n = 8 * (2 ^ ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM M inl + 2 ^ ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM M inl)) (hsz : σ.pst.buf.size ≤ 2 ^ 64) :
    Supp (Kq p) (viewFixed (L2 := L2) M p.S B inl σ st hs a n wi cg) := by
  have hL : M.LogsOK := (inferInstance : Far M).logs
  unfold viewFixed
  refine supp_sepConj (wd 1256 _ (by decide)) <| supp_sepConj (env_out M) <| supp_sepConj (hs_out hs hnh hh) <| supp_sepConj ?_ <| supp_sepConj (knot_out _ _ _) <|
    supp_sepConj (pins_out σ a.pins wi.sbase [] _ hsz) <| supp_sepConj (ib_out M B σ) (cap_out cg)
  exact keptFixed_out M a inl n _ _ _ _ _ _ _ _ [] (ConLecheX86.F2.Prove.F0.LayoutMap.initAt_xLog_le hL st inl) (ConLecheX86.F2.Prove.F0.LayoutMap.initAt_pairLog_le hL st inl)
    (ConLecheX86.F2.Prove.F0.LayoutMap.initAt_sideLog_le hL st inl) (ConLecheX86.F2.Compose.PinsM.HsuppPE.lgT1M_le _ _) (ConLecheX86.F2.Compose.PinsM.HsuppPE.lgT2M_le _ _) hS hib hn

end Doppio.Par.ViewCells
