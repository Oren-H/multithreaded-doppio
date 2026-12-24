import ConLecheX86.F2.Prove.F9.ClEnvGeomM
import ConLecheX86.F2.Compose.PinsF2MHsuppSplit
import ConLecheX86.F2.Compose.PinsF2MAreas
import ConLecheX86.F2.Compose.PinsF2MHsx
import ConLecheX86.F2.Compose.FrPost.FrameM
import ConLecheX86.F2.Prove.View.EntryCellsM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F0.LayoutMapInit
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F0.LayoutJoinM
import ConLecheX86.F2.Compose.FrPost.CellsHalfJ5
import ConLecheX86.Hand.Kept.FrSupp

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Check.V2 (InBlock)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK)
open ConLecheX86.F2.Walk.Support (Supp supp_sepConj supp_memRegion toNat_eq_add_sub)
open ConLecheX86.F2.Compose.PinsM.Keep (RgKw)
open ConLecheX86.F2.Compose.PinsM.Hsx (supp_bytes)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap areas fixedAreas)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is)
open ConLecheX86.F2.Model.Layout

namespace ConLecheX86.F2.Compose.PinsM.HsuppPE

/-! ## 1. Support of words and word lists -/

/-- `emp` is supported. -/
theorem supp_emp {Q : BitVec 64 → HeapCell → Prop} : Supp Q emp := by
  rintro _ rfl
  exact ⟨fun x c hc => (by cases hc), fun x => rfl⟩

/-- A 64-bit word's support. -/
theorem supp_word64 {Q : BitVec 64 → HeapCell → Prop} (p v : BitVec 64)
    (hq : ∀ x b, (x - p).toNat < 8 → Q x (.rw b)) : Supp Q (p ↦₆₄ v) := by
  rw [pointsTo64_eq]
  exact supp_bytes p _ fun x b hx => hq x b (by simpa using hx)

/-- A 32-bit word's support. -/
theorem supp_word32 {Q : BitVec 64 → HeapCell → Prop} (p : BitVec 64) (v : BitVec 32)
    (hq : ∀ x b, (x - p).toNat < 4 → Q x (.rw b)) : Supp Q (p ↦₃₂ v) := by
  rw [pointsTo32_eq]
  exact supp_bytes p _ fun x b hx => hq x b (by simpa using hx)

/-- The step of `supp_words64`'s induction, over atoms. -/
theorem words64_step (x p : BitVec 64) (n : Nat) (_hn : 8 * (n + 1) ≤ 2 ^ 64)
    (hx : (x - (p + 8#64)).toNat < 8 * n) : (x - p).toNat < 8 * (n + 1) := by
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- **A list of 64-bit words' support**. -/
theorem supp_words64 {Q : BitVec 64 → HeapCell → Prop} :
    ∀ (vs : List (BitVec 64)) (p : BitVec 64), 8 * vs.length ≤ 2 ^ 64 →
      (∀ x b, (x - p).toNat < 8 * vs.length → Q x (.rw b)) → Supp Q (p ↦₆₄* vs)
  | [], _, _, _ => by
    show Supp Q emp
    exact supp_emp
  | v :: vs, p, hl, hq => by
    show Supp Q ((p ↦₆₄ v) ∗ ((p + 8#64) ↦₆₄* vs))
    refine supp_sepConj ?_ (supp_words64 vs (p + 8#64) (by simp at hl; lia) fun x b hx =>
      hq x b (words64_step x p vs.length (by simpa using hl) hx))
    exact supp_word64 p v fun x b hx => hq x b (by simp only [List.length_cons]; lia)

/-! ## 2. Words of the state block -/

/-- **A span of the state block, over plain atoms**: `[w + P + o, w + P + o + n)` with `o + n ≤ 4096`,
not meeting the words at `w + P + 1408` and `w + P + 520`, lies in the work block and apart from those words. -/
theorem sw_in (w P x : BitVec 64) (wlen o n : Nat)
    (hp : P.toNat < 2 ^ 21) (hB : P.toNat + 2097152 ≤ wlen) (hS : w.toNat + wlen ≤ 2 ^ 64)
    (hn : o + n ≤ 4096) (h520 : o + n ≤ 520 ∨ 528 ≤ o) (h1408 : o + n ≤ 1408 ∨ 1416 ≤ o)
    (hx : (x - (w + P + BitVec.ofNat 64 o)).toNat < n) :
    InBlock w wlen x.toNat ∧ 8 ≤ (x - (w + P + 1408#64)).toNat ∧ 8 ≤ (x - (w + P + 520#64)).toNat := by
  have hw := w.isLt
  have hwP : (w + P).toNat = w.toNat + P.toNat := by
    rw [BitVec.toNat_add]; lia
  have hlo : (w + P + BitVec.ofNat 64 o).toNat = w.toNat + P.toNat + o := by
    rw [BitVec.toNat_add, hwP, BitVec.toNat_ofNat]
    have ho64 : o < 2 ^ 64 := by lia
    rw [Nat.mod_eq_of_lt ho64]; lia
  have h1408' : (w + P + 1408#64).toNat = w.toNat + P.toNat + 1408 := by
    rw [BitVec.toNat_add, hwP]
    have : (1408#64 : BitVec 64).toNat = 1408 := rfl
    rw [this]; lia
  have h520' : (w + P + 520#64).toNat = w.toNat + P.toNat + 520 := by
    rw [BitVec.toNat_add, hwP]
    have : (520#64 : BitVec 64).toNat = 520 := rfl
    rw [this]; lia
  have hx2 := toNat_eq_add_sub x (w + P + BitVec.ofNat 64 o)
  rw [hlo] at hx2
  have hxv : x.toNat = w.toNat + P.toNat + o + (x - (w + P + BitVec.ofNat 64 o)).toNat := by
    rw [hx2]; exact Nat.mod_eq_of_lt (by lia)
  refine ⟨⟨P.toNat + o + (x - (w + P + BitVec.ofNat 64 o)).toNat, by lia, by lia⟩, ?_, ?_⟩
  · rw [BitVec.toNat_sub, h1408', hxv]; lia
  · rw [BitVec.toNat_sub, h520', hxv]; lia

/-- A span of the state block gives `RgKw` for its bytes. -/
theorem sw_rgKw [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hB : BootOK a)
    (hS : SliceOk a.work a.wlen) (o n : Nat) (hn : o + n ≤ 4096) (h520 : o + n ≤ 520 ∨ 528 ≤ o)
    (h1408 : o + n ≤ 1408 ∨ 1416 ≤ o) :
    ∀ x b, (x - (Wof a + BitVec.ofNat 64 o)).toNat < n → RgKw code ro k0 k1 a x (.rw b) := by
  intro x b hx
  have h := sw_in a.work (ConLecheX86.Prove.F9.ClCheck.padOf a.work) x a.wlen o n
    (ConLecheX86.Prove.F9.ClCheck.padOf_lt a.work) hB hS hn h520 h1408 hx
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- A 64-bit word of the state block is supported in `RgKw`. -/
theorem sw64 [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hB : BootOK a)
    (hS : SliceOk a.work a.wlen) (o : Nat) (hn : o + 8 ≤ 4096) (h520 : o + 8 ≤ 520 ∨ 528 ≤ o)
    (h1408 : o + 8 ≤ 1408 ∨ 1416 ≤ o) (v : BitVec 64) :
    Supp (RgKw code ro k0 k1 a) ((Wof a + BitVec.ofNat 64 o) ↦₆₄ v) :=
  supp_word64 _ v (sw_rgKw hB hS o 8 hn h520 h1408)

/-- A 32-bit word of the state block is supported in `RgKw`. -/
theorem sw32 [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hB : BootOK a)
    (hS : SliceOk a.work a.wlen) (o : Nat) (hn : o + 4 ≤ 4096) (h520 : o + 4 ≤ 520 ∨ 528 ≤ o)
    (h1408 : o + 4 ≤ 1408 ∨ 1416 ≤ o) (v : BitVec 32) :
    Supp (RgKw code ro k0 k1 a) ((Wof a + BitVec.ofNat 64 o) ↦₃₂ v) :=
  supp_word32 _ v (sw_rgKw hB hS o 4 hn h520 h1408)

/-! ## 3. Arrays at the map's fixed areas -/

/-- Every fixed area of the call's map starts above the state block. -/
theorem fixed_ge {a : CallArgs} (h : ElOK a) : ∀ p ∈ fixedAreas (mapOf a), 4096 ≤ p.1 := by
  rcases mapOf_is h with ⟨hf, -⟩ | ⟨hs, -, -⟩
  · rw [hf]; decide
  · rw [hs, ConLecheX86.F2.Prove.F0.LayoutMap.small_fixedAreas]; decide

/-- **A word list at a fixed area `(o, n)` of the call's map, `8 |ws| ≤ n`, is supported in `RgKw`**. -/
theorem area_words64 [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hok : ElOK a)
    (hB : BootOK a) (hS : SliceOk a.work a.wlen) (o n : Nat) (hmem : (o, n) ∈ fixedAreas (mapOf a))
    (ws : List (BitVec 64)) (hl : 8 * ws.length ≤ n) :
    Supp (RgKw code ro k0 k1 a) ((Wof a + BitVec.ofNat 64 o) ↦₆₄* ws) := by
  have hmemA : (o, n) ∈ areas (mapOf a) := List.mem_append_left _ hmem
  have ho : 4096 ≤ o := fixed_ge hok _ hmem
  have hM := (mapOf_is hok).ok
  have hin := hM.inside (o, n) hmemA
  have hle := hM.endB_le
  have hS' : a.work.toNat + a.wlen ≤ 2 ^ 64 := hS
  have hLof : ConLecheX86.Prove.F9.ClCheck.Lof a =
      a.wlen - (ConLecheX86.Prove.F9.ClCheck.padOf a.work).toNat := rfl
  simp only at hin
  refine supp_words64 ws _ (by lia) fun x b hx =>
    ConLecheX86.F2.Compose.PinsM.Areas.area_rgKw hok hB hS o n ho hmemA x b (by lia)

theorem spare_words64 [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hok : ElOK a) (hB : BootOK a) (hS : SliceOk a.work a.wlen) (ws : List (BitVec 64))
    (hl : 8 * ws.length ≤ 524288) : Supp (RgKw code ro k0 k1 a) ((Wof a + 56098816#64) ↦₆₄* ws) := by
  refine supp_words64 ws _ (by lia) fun x b hx =>
    ConLecheX86.F2.Compose.PinsM.Areas.range_rgKw hok hB hS 56098816 524288 (by decide)
      (Nat.le_trans (by decide) ((mapOf_is hok).ok.inside (276824064, 58720256)
        (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true]))) x b ?_
  show (x - (Wof a + 56098816#64)).toNat < 524288
  lia

/-- A list of 32-bit words in the first `4 * length` bytes of a fixed area of the call's map. -/
theorem supp_words32T {Q : BitVec 64 → HeapCell → Prop} :
    ∀ (vs : List (BitVec 32)) (p : BitVec 64), 4 * vs.length ≤ 2 ^ 64 →
      (∀ x b, (x - p).toNat < 4 * vs.length → Q x (.rw b)) → Supp Q (X86WP.Heap.pointsToWords32 p vs)
  | [], p, _, _ => by
    show Supp Q (p ↦ₛ [])
    exact ConLecheX86.F2.Compose.PinsM.Hsx.supp_bytes p [] (fun _ _ hx => absurd hx (Nat.not_lt_zero _))
  | v :: vs, p, hl, hq => by
    show Supp Q ((p ↦₃₂ v) ∗ X86WP.Heap.pointsToWords32 (p + 4#64) vs)
    refine supp_sepConj ?_ (supp_words32T vs (p + 4#64) (by simp at hl; lia) fun x b hx =>
      hq x b (ConLecheX86.F2.Compose.PinsM.Hsx.words32_step x p vs.length (by simpa using hl) hx))
    rw [pointsTo32_eq]
    exact ConLecheX86.F2.Compose.PinsM.Hsx.supp_bytes p _ fun x b hx =>
      hq x b (by simpa using ConLecheX86.F2.Compose.PinsM.Hsx.words32_head x p vs.length (by simpa using hx))

/-- The same for a fixed area of the call's map (the 32-bit form of `area_words64`). -/
theorem area_words32 [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hok : ElOK a)
    (hB : BootOK a) (hS : SliceOk a.work a.wlen) (o n : Nat) (hmem : (o, n) ∈ fixedAreas (mapOf a))
    (ws : List (BitVec 32)) (hl : 4 * ws.length ≤ n) :
    Supp (RgKw code ro k0 k1 a) (X86WP.Heap.pointsToWords32 (Wof a + BitVec.ofNat 64 o) ws) := by
  have hmemA : (o, n) ∈ areas (mapOf a) := List.mem_append_left _ hmem
  have ho : 4096 ≤ o := fixed_ge hok _ hmem
  have hM := (mapOf_is hok).ok
  have hin := hM.inside (o, n) hmemA
  have hle := hM.endB_le
  have hS' : a.work.toNat + a.wlen ≤ 2 ^ 64 := hS
  have hLof : ConLecheX86.Prove.F9.ClCheck.Lof a =
      a.wlen - (ConLecheX86.Prove.F9.ClCheck.padOf a.work).toNat := rfl
  simp only at hin
  refine supp_words32T ws _ (by lia) fun x b hx =>
    ConLecheX86.F2.Compose.PinsM.Areas.area_rgKw hok hB hS o n ho hmemA x b (by lia)

theorem mem_env (M : LMap) : (M.env, M.cEnv) ∈ fixedAreas M := by simp [fixedAreas]
theorem mem_ovl (M : LMap) : (W_OVL, 16 * C_OVL) ∈ fixedAreas M := by simp [fixedAreas]
theorem mem_ovlmap (M : LMap) : (W_OVLMAP, 8 * 2 ^ C_OVLMAP_LOG) ∈ fixedAreas M := by simp [fixedAreas]
theorem mem_ovlrec (M : LMap) : (W_OVLREC, C_OVLREC) ∈ fixedAreas M := by simp [fixedAreas]
theorem mem_xmap (M : LMap) : (M.xmap, 8 * 2 ^ M.xmapMaxLog) ∈ fixedAreas M := by simp [fixedAreas]
theorem mem_xrec (M : LMap) : (M.xrec, 2 ^ XR_SHIFT * M.cXrec) ∈ fixedAreas M := by simp [fixedAreas]
theorem mem_pair (M : LMap) : (M.pair, 32 * 2 ^ M.pairMaxLog) ∈ fixedAreas M := by simp [fixedAreas]
theorem mem_lmemo (M : LMap) : (M.lmemo, 32 * 2 ^ C_LOCAL_MAXLOG) ∈ fixedAreas M := by simp [fixedAreas]
theorem mem_rulet (M : LMap) : (M.rulet, 16 * 2 ^ M.sideMaxLog) ∈ fixedAreas M := by simp [fixedAreas]
theorem mem_leqv (M : LMap) : (M.leqv, 16 * 2 ^ M.sideMaxLog) ∈ fixedAreas M := by simp [fixedAreas]
theorem mem_walk (M : LMap) : (M.walk, C_WALK_KINDS * C_WALK_BYTES) ∈ fixedAreas M := by simp [fixedAreas]
theorem mem_limb (M : LMap) : (M.limb, M.cLimb) ∈ fixedAreas M := by simp [fixedAreas]
theorem mem_lbv (M : LMap) : (M.lbv, C_LBV_BYTES) ∈ fixedAreas M := by simp [fixedAreas]
theorem mem_t1m (M : LMap) : (M.t1m, XM_SLOT_BYTES * 2 ^ M.t1mMaxLog) ∈ fixedAreas M := by simp [fixedAreas]
theorem mem_t1b (M : LMap) : (M.arena - ConLecheX86.F2.Prove.F0.LayoutMap.T1B_BYTES, ConLecheX86.F2.Prove.F0.LayoutMap.T1B_BYTES) ∈ fixedAreas M := by simp [fixedAreas]
theorem mem_t2m (M : LMap) : (M.t2m, XM_SLOT_BYTES * 2 ^ M.t2mMaxLog) ∈ fixedAreas M := by simp [fixedAreas]

/-! ## 4. Part `h4`: ENV's cells without the top word -/

open ConLecheX86.F2.Compose.FrPost.FrameM (envEntryM)

/-- **ENV's cells at the entry image, at the call's map**. -/
theorem env_supp [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hok : ElOK a) (hB : BootOK a)
    (hS : SliceOk a.work a.wlen) :
    Supp (RgKw code ro k0 k1 a)
      (ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR (Wof a) (envEntryM (mapOf a) (Wof a))) := by
  unfold ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR
  dsimp only [envEntryM]
  refine supp_sepConj (sw64 hB hS 1248 (by lia) (by lia) (by lia) _) <|
    supp_sepConj (sw64 hB hS 1264 (by lia) (by lia) (by lia) _) <|
    supp_sepConj (sw64 hB hS 536 (by lia) (by lia) (by lia) _) <|
    supp_sepConj (sw64 hB hS 544 (by lia) (by lia) (by lia) _) <|
    supp_sepConj (sw64 hB hS 1392 (by lia) (by lia) (by lia) _) <|
    supp_sepConj (sw64 hB hS 1400 (by lia) (by lia) (by lia) _) <|
    supp_sepConj (sw64 hB hS 1448 (by lia) (by lia) (by lia) _) <|
    supp_sepConj (area_words64 hok hB hS _ _ (mem_env _) _ ?_) <|
    supp_sepConj (area_words64 hok hB hS _ _ (mem_ovl _) _ ?_) <|
    supp_sepConj (area_words64 hok hB hS _ _ (mem_ovlmap _) _ ?_) (area_words64 hok hB hS _ _ (mem_ovlrec _) _ ?_)
  all_goals simp only [List.length_replicate]
  all_goals lia

/-- ENV's cells at the entry image, at the map the call is read at. -/
theorem env_supp_at [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hok : ElOK a) (hB : BootOK a)
    (hS : SliceOk a.work a.wlen) :
    Supp (RgKw code ro k0 k1 a)
      (ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR (Wof a)
        (envEntryM (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M (Wof a))) := by
  rw [ConLecheX86.F2.Compose.ValueM.mapAtOf_M hok]
  exact env_supp hok hB hS

/-! ## 5. Part `h6`: the kept tables' cells -/

open ConLecheX86.F2.Prove.View.EntryCellsM (keptEntry)
open ConLecheX86.F2.Compose.FrPost.CellsHalfJ5 (lZ liZ)

theorem pow_mono {m k : Nat} (h : m ≤ k) : 2 ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h

/-- The call's map has the three MINLOG bounds. -/
theorem logsOK_mapOf {a : CallArgs} (h : ElOK a) : (mapOf a).LogsOK := by
  rcases mapOf_is h with ⟨hf, -⟩ | ⟨hs, -, -⟩
  · rw [hf]; exact ConLecheX86.F2.Prove.F0.LayoutMap.full_logsOK
  · rw [hs]; exact ConLecheX86.F2.Prove.F0.LayoutMap.small_logsOK _

theorem lgT1M_le (M : LMap) (inl : Nat) : ConLecheX86.F2.Prove.F0.LayoutM.lgT1M M inl ≤ M.t1mMaxLog := by
  unfold ConLecheX86.F2.Prove.F0.LayoutM.lgT1M ConLecheX86.Prove.F0.Layout.logOf
  exact Nat.min_le_right _ _

theorem lgT2M_le (M : LMap) (inl : Nat) : ConLecheX86.F2.Prove.F0.LayoutM.lgT2M M inl ≤ M.t2mMaxLog := by
  unfold ConLecheX86.F2.Prove.F0.LayoutM.lgT2M ConLecheX86.Prove.F0.Layout.logOf
  exact Nat.min_le_right _ _

theorem lgLocal_le (inl : Nat) : ConLecheX86.F2.Prove.F0.LayoutJoinM.lgLocal inl ≤ C_LOCAL_MAXLOG := by
  unfold ConLecheX86.F2.Prove.F0.LayoutJoinM.lgLocal ConLecheX86.Prove.F0.Layout.logOf
  exact Nat.min_le_right _ _

/-- **The kept memo field's cells at their entry image** lie in the call's region: the eight words of the
state block, both tables' words inside the map's INST area `(inst, 16 * 2 ^ sideMaxLog)`, the second right
after the first, the third table's inside its area `(2490368, 151552)`, the tags' bytes, the numbered walk's table and the free range's tenants' cells
inside the free range `(276824064, 58720256)` and the two tables' areas `(W_WSC, C_WSC_BYTES)`, `(W_LLQ, C_LLQ_BYTES)`, areas of the map. -/
theorem tbl_supp [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hok : ElOK a) (hB : BootOK a)
    (hS : SliceOk a.work a.wlen) (inl : Nat) :
    Supp (RgKw code ro k0 k1 a)
      (ConLecheX86.F2.Prove.Kept.MemoTable.tblAll (Wof a) (ConLecheX86.Hand.KeptTblEntry.tblEntry (mapOf a) (Wof a) inl)) := by
  have hfacts : 4096 ≤ (mapOf a).inst ∧ ConLecheX86.Model.Layout.C_SIDE_MINLOG ≤ (mapOf a).sideMaxLog ∧
      16 * 2 ^ (mapOf a).sideMaxLog ≤ 2 ^ 64 := by
    rcases mapOf_is hok with ⟨hf, -⟩ | ⟨hs, -, -⟩
    · rw [hf]; decide
    · rw [hs]; simp only [ConLecheX86.F2.Prove.F0.LayoutMap.small] <;> decide
  obtain ⟨hio, hmin, h64⟩ := hfacts
  have hpw4 : 4096 ≤ (mapOf a).pwm := by
    rcases mapOf_is hok with ⟨hf, -⟩ | ⟨hs, -, -⟩
    · rw [hf]; show 4096 ≤ ConLecheX86.Hand.Prove.F0.PwmLayout.W_PWM_FULL; decide
    · rw [hs]; show 4096 ≤ ConLecheX86.Hand.Prove.F0.PwmLayout.W_PWM_SM; decide
  have hIN := ConLecheX86.F2.Compose.PinsM.Areas.area_rgKw (code := code) (ro := ro) (k0 := k0) (k1 := k1)
    hok hB hS (mapOf a).inst (16 * 2 ^ (mapOf a).sideMaxLog) hio
    (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])
  have hFR := ConLecheX86.F2.Compose.PinsM.Areas.area_rgKw (code := code) (ro := ro) (k0 := k0) (k1 := k1)
    hok hB hS 276824064 58720256 (by decide)
    (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])
  have hWKA := ConLecheX86.F2.Compose.PinsM.Areas.area_rgKw (code := code) (ro := ro) (k0 := k0) (k1 := k1)
    hok hB hS ConLecheX86.Hand.Prove.F0.WkLayout.W_WKA ConLecheX86.Hand.Prove.F0.WkLayout.C_WKA_BYTES (by decide)
    (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])
  have hLOW := ConLecheX86.F2.Compose.PinsM.Areas.area_rgKw (code := code) (ro := ro) (k0 := k0) (k1 := k1)
    hok hB hS 2490368 151552 (by decide)
    (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])
  have hWSC := ConLecheX86.F2.Compose.PinsM.Areas.area_rgKw (code := code) (ro := ro) (k0 := k0) (k1 := k1)
    hok hB hS ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES (by decide)
    (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])
  have hLLQ := ConLecheX86.F2.Compose.PinsM.Areas.area_rgKw (code := code) (ro := ro) (k0 := k0) (k1 := k1)
    hok hB hS ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES (by decide)
    (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])
  have hPWM := ConLecheX86.F2.Compose.PinsM.Areas.area_rgKw (code := code) (ro := ro) (k0 := k0) (k1 := k1)
    hok hB hS (mapOf a).pwm ConLecheX86.Hand.Prove.F0.PwmLayout.C_PWM_BYTES hpw4
    (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])
  have hak4 : 4096 ≤ (mapOf a).ask := by
    rcases mapOf_is hok with ⟨hf, -⟩ | ⟨hs, -, -⟩
    · rw [hf]; show 4096 ≤ ConLecheX86.Hand.Prove.F0.AskLayout.W_ASK_FULL; decide
    · rw [hs]; show 4096 ≤ ConLecheX86.Hand.Prove.F0.AskLayout.W_ASK_SM; decide
  have hASK := ConLecheX86.F2.Compose.PinsM.Areas.area_rgKw (code := code) (ro := ro) (k0 := k0) (k1 := k1)
    hok hB hS (mapOf a).ask ConLecheX86.Hand.Prove.F0.AskLayout.C_ASK_BYTES hak4
    (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])
  have hho4 : 4096 ≤ (mapOf a).pair2 := by
    rcases mapOf_is hok with ⟨hf, -⟩ | ⟨hs, -, -⟩
    · rw [hf]; show 4096 ≤ ConLecheX86.Hand.Prove.F0.Pair2Layout.W_PAIR2_FULL; decide
    · rw [hs]; show 4096 ≤ ConLecheX86.Hand.Prove.F0.Pair2Layout.W_PAIR2_SM; decide
  have hHOM := ConLecheX86.F2.Compose.PinsM.Areas.area_rgKw (code := code) (ro := ro) (k0 := k0) (k1 := k1)
    hok hB hS (mapOf a).pair2 ConLecheX86.Hand.Prove.F0.Pair2Layout.C_PAIR2_BYTES hho4
    (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])
  have hxs4 : 4096 ≤ (mapOf a).xstk := by
    rcases mapOf_is hok with ⟨hf, -⟩ | ⟨hs, -, -⟩
    · rw [hf]; show 4096 ≤ ConLecheX86.F2.Model.Layout.W_XSTK; decide
    · rw [hs]; show 4096 ≤ ConLecheX86.F2.Model.Layout.W_XSTK_SM; decide
  have hXSA := ConLecheX86.F2.Compose.PinsM.Areas.area_rgKw (code := code) (ro := ro) (k0 := k0) (k1 := k1)
    hok hB hS (mapOf a).xstk (mapOf a).cXstk hxs4
    (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])
  have hxsz : (ConLecheX86.Prove.F0.Layout.at' (Wof a) ((mapOf a).xstk + (mapOf a).cXstk)).toNat -
      (ConLecheX86.Prove.F0.Layout.at' (Wof a) (mapOf a).xstk).toNat = (mapOf a).cXstk :=
    ConLecheX86.F2.Prove.F9.FrPreLCellsM.xstk_size (mapOf_is hok) (Wof a)
      (ConLecheX86.F2.Prove.F9.ClEnvGeomM.wEnd_of_call hB hok hS)
  have hXC := ConLecheX86.F2.Compose.PinsM.Areas.range_rgKw (code := code) (ro := ro) (k0 := k0) (k1 := k1)
    hok hB hS ConLecheX86.Hand.Prove.F0.CellsLayout.W_LVCNT ConLecheX86.Hand.Prove.F0.CellsLayout.C_LVCNT_BYTES (by decide)
    (Nat.le_trans (by decide) ((mapOf_is hok).ok.inside
      (ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES)
      (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])))
  have hXM := ConLecheX86.F2.Compose.PinsM.Areas.range_rgKw (code := code) (ro := ro) (k0 := k0) (k1 := k1)
    hok hB hS ConLecheX86.Hand.Prove.F0.CellsLayout.W_FMASK ConLecheX86.Hand.Prove.F0.CellsLayout.C_FMASK_BYTES (by decide)
    (Nat.le_trans (by decide) ((mapOf_is hok).ok.inside
      (ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES)
      (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])))
  have hPLC := ConLecheX86.F2.Compose.PinsM.Areas.range_rgKw (code := code) (ro := ro) (k0 := k0) (k1 := k1)
    hok hB hS 54525952 1572864 (by decide)
    (Nat.le_trans (by decide) ((mapOf_is hok).ok.inside (276824064, 58720256)
      (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])))
  have hRKT := ConLecheX86.F2.Compose.PinsM.Areas.range_rgKw (code := code) (ro := ro) (k0 := k0) (k1 := k1)
    hok hB hS 56623104 1048576 (by decide)
    (Nat.le_trans (by decide) ((mapOf_is hok).ok.inside (276824064, 58720256)
      (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])))
  have hHOT := ConLecheX86.F2.Compose.PinsM.Areas.range_rgKw (code := code) (ro := ro) (k0 := k0) (k1 := k1)
    hok hB hS ConLecheX86.Hand.Prove.F0.CellsLayout.W_HOT ConLecheX86.Hand.Prove.F0.CellsLayout.C_HOT_BYTES (by decide)
    (Nat.le_trans (by decide) ((mapOf_is hok).ok.inside (276824064, 58720256)
      (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])))
  have hWK1 := ConLecheX86.F2.Compose.PinsM.Areas.range_rgKw (code := code) (ro := ro) (k0 := k0) (k1 := k1)
    hok hB hS 58265728 262144 (by decide)
    (Nat.le_trans (by decide) ((mapOf_is hok).ok.inside (276824064, 58720256)
      (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])))
  have hLAT := ConLecheX86.F2.Compose.PinsM.Areas.range_rgKw (code := code) (ro := ro) (k0 := k0) (k1 := k1)
    hok hB hS ConLecheX86.Hand.Prove.F0.CellsLayout.W_LATER ConLecheX86.Hand.Prove.F0.CellsLayout.C_LATER_BYTES (by decide)
    (Nat.le_trans (by decide) ((mapOf_is hok).ok.inside (276824064, 58720256)
      (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])))
  have hlg : ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM (mapOf a) inl ≤ (mapOf a).sideMaxLog :=
    Nat.le_trans (ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM_le_side (mapOf a) inl)
      (ConLecheX86.Prove.F0.LayoutM.lgSideM_range (mapOf a).toLMap hmin inl).2
  have hp : 2 ^ ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM (mapOf a) inl ≤ 2 ^ (mapOf a).sideMaxLog :=
    pow_mono hlg
  have hsplit : ∀ x b d : BitVec 64, x - b = (x - (b + d)) + d := by
    intro x b d
    bv_omega
  unfold ConLecheX86.F2.Prove.Kept.MemoTable.tblAll ConLecheX86.F2.Prove.Kept.MemoTable.tblCells
    ConLecheX86.F2.Prove.Kept.MemoTable.tbl1Cells ConLecheX86.F2.Prove.Kept.MemoTable.tbl2Cells ConLecheX86.F2.Prove.Kept.MemoTable.tbl3Cells ConLecheX86.F2.Prove.Kept.MemoTable.tagCells ConLecheX86.Hand.Kept.WkTab.doorCells ConLecheX86.Hand.Kept.WkTab.doorReg ConLecheX86.F2.Prove.Kept.MemoTable.tblRest
    ConLecheX86.F2.Prove.Walk.Wn.NumCells
  dsimp only [ConLecheX86.Hand.KeptTblEntry.tblEntry]
  refine supp_sepConj (supp_sepConj
      (supp_sepConj (sw64 hB hS 920 (by omega) (by omega) (by omega) _) <|
        supp_sepConj (sw64 hB hS 3584 (by omega) (by omega) (by omega) _) <|
        supp_sepConj (sw64 hB hS 3592 (by omega) (by omega) (by omega) _) ?_)
      (supp_sepConj (supp_sepConj (sw64 hB hS 3600 (by omega) (by omega) (by omega) _) <|
        supp_sepConj (sw64 hB hS 3608 (by omega) (by omega) (by omega) _) ?_) <|
        supp_sepConj ?_ <|
        supp_sepConj (supp_sepConj (sw64 hB hS 3616 (by omega) (by omega) (by omega) _) <|
          supp_sepConj (sw64 hB hS 3624 (by omega) (by omega) (by omega) _) <|
          supp_sepConj (supp_memRegion _ _ fun x b hx => hFR x b ?_) (supp_memRegion _ _ fun x b hx => hFR x b ?_)) <|
        supp_sepConj (supp_sepConj (supp_sepConj (supp_memRegion _ _ (sw_rgKw hB hS 3920 12 (by omega) (by omega) (by omega))) <| supp_sepConj (supp_memRegion _ _ (sw_rgKw hB hS 3992 8 (by omega) (by omega) (by omega))) <| supp_sepConj (supp_memRegion _ _ (sw_rgKw hB hS 4008 12 (by omega) (by omega) (by omega))) (supp_memRegion _ _ (sw_rgKw hB hS 4024 8 (by omega) (by omega) (by omega)))) (supp_memRegion _ _ (sw_rgKw hB hS 4020 4 (by omega) (by omega) (by omega)))) <|
        supp_sepConj (sw32 hB hS 3640 (by omega) (by omega) (by omega) _) <|
        supp_sepConj (sw32 hB hS 3644 (by omega) (by omega) (by omega) _) <|
        supp_sepConj (sw64 hB hS 3648 (by omega) (by omega) (by omega) _) ?_))
    (supp_sepConj (sw64 hB hS 640 (by omega) (by omega) (by omega) _)
      (ConLecheX86.Hand.Kept.FrSupp.frCells_supp_entry (Wof a) _ _ _ _ _ hFR
        (sw_rgKw hB hS 3632 8 (by omega) (by omega) (by omega)) hWSC hLLQ
        (sw_rgKw hB hS 1576 8 (by omega) (by omega) (by omega))
        (sw_rgKw hB hS 1584 8 (by omega) (by omega) (by omega)) hPWM
        (sw_rgKw hB hS 680 8 (by omega) (by omega) (by omega))
        (sw_rgKw hB hS 688 8 (by omega) (by omega) (by omega))
        (fun x b hx => hXSA x b (by rw [hxsz] at hx; exact hx)) hXC hXM
        (fun o ho => by
          have ho' : 3744 ≤ o ∧ o ≤ 3848 := by simp only [ConLecheX86.Hand.Kept.HmW.offs, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
          exact sw_rgKw hB hS o 8 (by omega) (by omega) (by omega))
        (sw_rgKw hB hS 3672 8 (by omega) (by omega) (by omega))
        (sw_rgKw hB hS 3680 8 (by omega) (by omega) (by omega))
        (sw_rgKw hB hS 3656 8 (by omega) (by omega) (by omega))
        (sw_rgKw hB hS 3664 8 (by omega) (by omega) (by omega))
        (sw_rgKw hB hS 3712 8 (by omega) (by omega) (by omega)) (sw_rgKw hB hS 4000 8 (by omega) (by omega) (by omega)) (sw_rgKw hB hS 3976 8 (by omega) (by omega) (by omega)) hPLC
        (fun x b hx => hLOW x b (by
          rw [hsplit x (Wof a + BitVec.ofNat 64 2490368) 147456#64, BitVec.toNat_add,
            show Wof a + BitVec.ofNat 64 2490368 + 147456#64 = Wof a + 2637824#64 by rw [BitVec.add_assoc]; rfl]
          simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
          omega))
        (sw_rgKw hB hS 3688 8 (by omega) (by omega) (by omega)) hASK hRKT hHOT
        (sw_rgKw hB hS 3856 8 (by omega) (by omega) (by omega)) (sw_rgKw hB hS 3864 8 (by omega) (by omega) (by omega)) hHOM hLAT
        (sw_rgKw hB hS 3888 4 (by omega) (by omega) (by omega))))
  ·
    refine supp_words64 _ _ (by rw [List.length_replicate]; omega) fun x b hx => hIN x b ?_
    rw [List.length_replicate] at hx
    change (x - (Wof a + BitVec.ofNat 64 (mapOf a).inst)).toNat <
      8 * 2 ^ ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM (mapOf a) inl at hx
    omega
  ·
    refine supp_words64 _ _ (by rw [List.length_replicate]; omega) fun x b hx => hIN x b ?_
    rw [List.length_replicate] at hx
    change (x - (Wof a + BitVec.ofNat 64 (mapOf a).inst +
        BitVec.ofNat 64 (2 ^ ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM (mapOf a) inl * 8))).toNat <
      8 * 2 ^ ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM (mapOf a) inl at hx
    have hd : (BitVec.ofNat 64 (2 ^ ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM (mapOf a) inl * 8)).toNat =
        2 ^ ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM (mapOf a) inl * 8 := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hsplit x (Wof a + BitVec.ofNat 64 (mapOf a).inst)
      (BitVec.ofNat 64 (2 ^ ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM (mapOf a) inl * 8)),
      BitVec.toNat_add, hd, Nat.mod_eq_of_lt (by omega)]
    omega
  ·
    refine supp_words64 _ _ (by rw [List.length_replicate, ConLecheX86.F2.Prove.Kept.MemoTable.LONG_WORDS_eq]; omega)
      fun x b hx => hLOW x b ?_
    rw [List.length_replicate, ConLecheX86.F2.Prove.Kept.MemoTable.LONG_WORDS_eq] at hx
    change (x - (Wof a + BitVec.ofNat 64 2490368)).toNat < 8 * 18432 at hx
    omega
  ·
    rw [hsplit x (Wof a + BitVec.ofNat 64 276824064) 4096#64, BitVec.toNat_add,
      show Wof a + BitVec.ofNat 64 276824064 + 4096#64 = Wof a + 276828160#64 by rw [BitVec.add_assoc]; rfl]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  ·
    rw [hsplit x (Wof a + BitVec.ofNat 64 276824064) 528384#64, BitVec.toNat_add,
      show Wof a + BitVec.ofNat 64 276824064 + 528384#64 = Wof a + 277352448#64 by rw [BitVec.add_assoc]; rfl]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  ·
    have hl : (ConLecheX86.F2.Prove.Walk.Wn.numEntry (ConLecheX86.Hand.KeptTblEntry.softMark (mapOf a) (Wof a))).1.wn.length = 262144 := List.length_replicate
    refine supp_sepConj (supp_words64 _ _ (by rw [hl]; omega) fun x b hx => hFR x b ?_) ?_
    · rw [hl] at hx
      rw [hsplit x (Wof a + BitVec.ofNat 64 276824064) 2097152#64, BitVec.toNat_add,
        show Wof a + BitVec.ofNat 64 276824064 + 2097152#64 = Wof a + ConLecheX86.F2.Prove.Walk.Wn.oWn by rw [BitVec.add_assoc]; rfl]
      simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
    ·
      have ht : (ConLecheX86.F2.Prove.Walk.Wn.numEntry (ConLecheX86.Hand.KeptTblEntry.softMark (mapOf a) (Wof a))).1.wk.tab.length = ConLecheX86.Hand.Kept.WkTab.wkWords := List.length_replicate
      have h1 : 8 * ((ConLecheX86.F2.Prove.Walk.Wn.numEntry (ConLecheX86.Hand.KeptTblEntry.softMark (mapOf a) (Wof a))).1.wk.tab.take (2 * ConLecheX86.Hand.Kept.WkTab.wkFront)).length = 262144 := by rw [List.length_take, ht]; decide
      have hw : 8 * ((ConLecheX86.F2.Prove.Walk.Wn.numEntry (ConLecheX86.Hand.KeptTblEntry.softMark (mapOf a) (Wof a))).1.wk.tab.drop (2 * ConLecheX86.Hand.Kept.WkTab.wkFront)).length = 134217728 := by rw [List.length_drop, ht]; decide
      have hn : 8 * (ConLecheX86.F2.Prove.Walk.Wn.numEntry (ConLecheX86.Hand.KeptTblEntry.softMark (mapOf a) (Wof a))).1.wk.nodes.length = 134742016 := by rw [show (ConLecheX86.F2.Prove.Walk.Wn.numEntry (ConLecheX86.Hand.KeptTblEntry.softMark (mapOf a) (Wof a))).1.wk.nodes.length = ConLecheX86.Hand.Kept.WkTab.wkNodes from List.length_replicate]; decide
      rw [ConLecheX86.Hand.Prove.F0.WkLayout.wka_num] at hWKA
      unfold ConLecheX86.Hand.Kept.WkTab.WkCells ConLecheX86.Hand.Kept.WkTab.wkHints
      refine supp_sepConj (supp_sepConj (sw32 hB hS 3896 (by omega) (by omega) (by omega) _) <|
        supp_sepConj (sw32 hB hS 3900 (by omega) (by omega) (by omega) _) <|
        supp_sepConj (sw64 hB hS 96 (by omega) (by omega) (by omega) _) <|
        supp_sepConj (sw64 hB hS 3936 (by omega) (by omega) (by omega) _) <|
        supp_sepConj (sw64 hB hS 3944 (by omega) (by omega) (by omega) _) <|
        supp_sepConj (sw32 hB hS 3912 (by omega) (by omega) (by omega) _) <|
        supp_sepConj (sw32 hB hS 3904 (by omega) (by omega) (by omega) _) <|
        supp_sepConj (sw32 hB hS 3908 (by omega) (by omega) (by omega) _) (supp_words64 _ _ (by rw [hn]; decide) fun x b hx => hWKA x b ?_)) <|
        supp_sepConj (supp_words64 _ _ (by rw [h1]; decide) fun x b hx => hWK1 x b (by rw [h1] at hx; exact hx)) (supp_words64 _ _ (by rw [hw]; decide) fun x b hx => hWKA x b ?_)
      · rw [hn] at hx
        rw [hsplit x (Wof a + BitVec.ofNat 64 ConLecheX86.Hand.Prove.F0.WkLayout.W_WKA) 518144#64, BitVec.toNat_add,
          show Wof a + BitVec.ofNat 64 ConLecheX86.Hand.Prove.F0.WkLayout.W_WKA + 518144#64 = Wof a + ConLecheX86.Hand.Kept.WkTab.oNd by rw [BitVec.add_assoc]; rfl]
        simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
        omega
      · rw [hw] at hx
        rw [hsplit x (Wof a + BitVec.ofNat 64 ConLecheX86.Hand.Prove.F0.WkLayout.W_WKA) 135262208#64, BitVec.toNat_add,
          show Wof a + BitVec.ofNat 64 ConLecheX86.Hand.Prove.F0.WkLayout.W_WKA + 135262208#64 = Wof a + ConLecheX86.Hand.Kept.WkTab.oWk by rw [BitVec.add_assoc]; rfl]
        simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
        omega

/-- **The kept tables' cells at the entry image, at the call's map**, for logs within the map's largest ones
and limb words of the map's count. -/
theorem kept_supp [XHost] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hok : ElOK a) (hB : BootOK a)
    (hS : SliceOk a.work a.wlen) (B : BitVec 64) (inl : Nat) (lgx lgp lgs lg1 lg2 : Nat) (bt bf : BitVec 64)
    (lsp : List (BitVec 64))
    (hx : lgx ≤ (mapOf a).xmapMaxLog) (hp : lgp ≤ (mapOf a).pairMaxLog) (hs : lgs ≤ (mapOf a).sideMaxLog)
    (h1 : lg1 ≤ (mapOf a).t1mMaxLog) (h2 : lg2 ≤ (mapOf a).t2mMaxLog)
    (hlsp : lsp.length = (mapOf a).cLimb / 8) (mk : BitVec 64) :
    Supp (RgKw code ro k0 k1 a)
      (ConLecheX86.F2.Prove.View.WholeM.keptCellsW (mapOf a) (Wof a) B
        (keptEntry (mapOf a) (Wof a) lgx lgp lgs lg1 lg2 bt bf lsp (lZ (mapOf a) a) (liZ (mapOf a) a)
          (ConLecheX86.Hand.KeptTblEntry.tblEntry (mapOf a) (Wof a) inl) mk)) := by
  unfold ConLecheX86.F2.Prove.View.WholeM.keptCellsW
  dsimp only [keptEntry, lZ, liZ, ConLecheX86.F2.Prove.View.t1Entry, ConLecheX86.F2.Prove.View.sideEntry, ConLecheX86.F2.Prove.View.KeptW.lbvI,
    ConLecheX86.F2.Prove.View.irTailW]
  refine supp_sepConj ?_ (supp_sepConj ?_ (supp_sepConj ?_ (supp_sepConj ?_ (supp_sepConj ?_
    (supp_sepConj ?_ (supp_sepConj ?_ (supp_sepConj ?_ (supp_sepConj ?_ (supp_sepConj ?_ (supp_sepConj ?_
    (supp_sepConj ?_ (supp_sepConj ?_ (supp_sepConj ?_ (supp_sepConj ?_ (supp_sepConj ?_ (supp_sepConj ?_
    (supp_sepConj ?_ (supp_sepConj ?_ ?_))))))))))))))))))
  ·
    unfold ConLecheX86.Prove.Kept.XCells
    refine supp_sepConj (sw64 hB hS 552 (by lia) (by lia) (by lia) _) <|
      supp_sepConj (sw64 hB hS 560 (by lia) (by lia) (by lia) _) <|
      supp_sepConj (sw64 hB hS 568 (by lia) (by lia) (by lia) _) <|
      supp_sepConj (sw64 hB hS 576 (by lia) (by lia) (by lia) _) <|
      supp_sepConj (sw64 hB hS 584 (by lia) (by lia) (by lia) _) <|
      supp_sepConj (sw64 hB hS 880 (by lia) (by lia) (by lia) _) <|
      supp_sepConj (sw64 hB hS 888 (by lia) (by lia) (by lia) _) <|
      supp_sepConj (sw64 hB hS 2152 (by lia) (by lia) (by lia) _) <|
      supp_sepConj (area_words64 hok hB hS _ _ (mem_xmap _) _ ?_) (supp_sepConj (area_words64 hok hB hS _ _ (mem_xrec _) _ ?_)
        (ConLecheX86.Hand.Kept.FrSupp.x2Held_supp _ _ _ _ (sw_rgKw hB hS 3872 24 (by lia) (by lia) (by lia))
          (ConLecheX86.F2.Compose.PinsM.Areas.area_rgKw (code := code) (ro := ro) (k0 := k0) (k1 := k1) hok hB hS (mapOf a).x2
            ConLecheX86.Hand.Prove.F0.X2Layout.C_X2_BYTES (by
              rcases mapOf_is hok with ⟨hf, -⟩ | ⟨hs, -, -⟩
              · rw [hf]; show 4096 ≤ ConLecheX86.Hand.Prove.F0.X2Layout.W_X2_FULL; decide
              · rw [hs]; show 4096 ≤ ConLecheX86.Hand.Prove.F0.X2Layout.W_X2_SM; decide)
            (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true]))))
    · simp only [List.length_replicate]
      have := pow_mono hx
      lia
    · simp only [List.length_replicate, XR_SHIFT]
      lia
  ·
    unfold ConLecheX86.Prove.Kept.PairCells
    refine supp_sepConj (sw64 hB hS 600 (by lia) (by lia) (by lia) _) <|
      supp_sepConj (sw64 hB hS 896 (by lia) (by lia) (by lia) _) <|
      supp_sepConj (area_words64 hok hB hS _ _ (mem_pair _) _ ?_) (sw64 hB hS 592 (by lia) (by lia) (by lia) _)
    simp only [List.length_replicate]
    have := pow_mono hp
    lia
  ·
    unfold ConLecheX86.Prove.Kept.LGCells ConLecheX86.Prove.Kept.LCells
    refine supp_sepConj (supp_sepConj (sw64 hB hS 664 (by lia) (by lia) (by lia) _) <|
      supp_sepConj (sw64 hB hS 1480 (by lia) (by lia) (by lia) _) <|
      supp_sepConj (area_words64 hok hB hS _ _ (mem_lmemo _) _ ?_) (sw64 hB hS 656 (by lia) (by lia) (by lia) _))
      (sw32 hB hS 528 (by lia) (by lia) (by lia) _)
    simp only [List.length_replicate]
    have := pow_mono (lgLocal_le a.b.size)
    lia
  ·
    exact sw64 hB hS 704 (by lia) (by lia) (by lia) _
  ·
    unfold ConLecheX86.Prove.Kept.DCells
    refine supp_sepConj (sw64 hB hS 904 (by lia) (by lia) (by lia) _) <|
      supp_sepConj (sw64 hB hS 608 (by lia) (by lia) (by lia) _) <|
      supp_sepConj (sw64 hB hS 616 (by lia) (by lia) (by lia) _) <|
      supp_sepConj (area_words64 hok hB hS _ _ (mem_rulet _) _ ?_)
        (spare_words64 hok hB hS _ (by rw [List.length_replicate, ConLecheX86.Prove.Kept.SPARE_WORDS_eq]; decide))
    simp only [List.length_replicate]
    have := pow_mono hs
    lia
  ·
    unfold ConLecheX86.Prove.Kept.DCells
    refine supp_sepConj (sw64 hB hS 912 (by lia) (by lia) (by lia) _) <|
      supp_sepConj (sw64 hB hS 624 (by lia) (by lia) (by lia) _) <|
      supp_sepConj (sw64 hB hS 632 (by lia) (by lia) (by lia) _) <|
      supp_sepConj (area_words64 hok hB hS _ _ (mem_leqv _) _ ?_) (spare_words64 hok hB hS [] (by decide))
    simp only [List.length_replicate]
    have := pow_mono hs
    lia
  · exact sw64 hB hS 928 (by lia) (by lia) (by lia) _
  · exact sw32 hB hS 532 (by lia) (by lia) (by lia) _
  ·
    refine area_words64 hok hB hS _ _ (mem_walk _) _ ?_
    simp only [List.length_replicate] <;> decide
  · exact sw64 hB hS 448 (by lia) (by lia) (by lia) _
  · exact sw64 hB hS 456 (by lia) (by lia) (by lia) _
  · exact sw32 hB hS 464 (by lia) (by lia) (by lia) _
  · exact sw64 hB hS 472 (by lia) (by lia) (by lia) _
  · exact sw64 hB hS 480 (by lia) (by lia) (by lia) _
  ·
    unfold ConLecheX86.Prove.Nat.Node.LimbCells
    refine supp_sepConj (sw64 hB hS 712 (by lia) (by lia) (by lia) _) <|
      supp_sepConj (sw64 hB hS 720 (by lia) (by lia) (by lia) _) (area_words64 hok hB hS _ _ (mem_limb _) _ ?_)
    lia
  ·
    unfold ConLecheX86.Prove.Nat.Node.BoolCells
    exact supp_sepConj (sw64 hB hS 728 (by lia) (by lia) (by lia) _)
      (sw64 hB hS 736 (by lia) (by lia) (by lia) _)
  ·
    unfold ConLecheX86.Prove.F5.Read.LbvImg.cells
    refine supp_sepConj (sw64 hB hS ConLecheX86.Prove.F5.Read.sLbvBase (by decide) (by decide) (by decide) _)
      (area_words64 hok hB hS _ _ (mem_lbv _) _ ?_)
    simp only [List.length_replicate] <;> decide
  ·
    unfold ConLecheX86.Prove.Store.T1MCells ConLecheX86.Prove.Store.SideCells
    refine supp_sepConj (supp_sepConj (sw64 hB hS 1536 (by lia) (by lia) (by lia) _) <|
      supp_sepConj (sw64 hB hS 1544 (by lia) (by lia) (by lia) _) <|
      supp_sepConj (sw64 hB hS 1552 (by lia) (by lia) (by lia) _) <|
      supp_sepConj (sw64 hB hS 1560 (by lia) (by lia) (by lia) _) <|
      supp_sepConj (sw64 hB hS 1568 (by lia) (by lia) (by lia) _) (area_words64 hok hB hS _ _ (mem_t1m _) _ ?_))
      (area_words32 hok hB hS _ _ (mem_t1b _) _ (by rw [List.length_replicate]; decide))
    simp only [List.length_replicate, XM_SLOT_BYTES]
    have := pow_mono h1
    lia
  ·
    unfold ConLecheX86.Prove.Store.T2MCells ConLecheX86.Prove.Store.SideCells
    refine supp_sepConj (sw64 hB hS 1496 (by lia) (by lia) (by lia) _) <|
      supp_sepConj (sw64 hB hS 1504 (by lia) (by lia) (by lia) _) <|
      supp_sepConj (sw64 hB hS 1512 (by lia) (by lia) (by lia) _) <|
      supp_sepConj (sw64 hB hS 1520 (by lia) (by lia) (by lia) _) <|
      supp_sepConj (sw64 hB hS 1528 (by lia) (by lia) (by lia) _) (area_words64 hok hB hS _ _ (mem_t2m _) _ ?_)
    simp only [List.length_replicate, XM_SLOT_BYTES]
    have := pow_mono h2
    lia
  ·
    exact supp_sepConj (sw64 hB hS 3840 (by lia) (by lia) (by lia) _) (tbl_supp hok hB hS inl)

/-- The kept tables' cells at the entry image, at the map the call is read at and its entry logs. -/
theorem kept_supp_at [XHost] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hok : ElOK a) (hB : BootOK a)
    (hS : SliceOk a.work a.wlen) (B : BitVec 64) (st : ConLecheX86.Model.Store) (inl : Nat) (bt bf : BitVec 64)
    (lsp : List (BitVec 64)) (hlsp : lsp.length = (mapOf a).cLimb / 8) :
    Supp (RgKw code ro k0 k1 a)
      (ConLecheX86.F2.Prove.View.WholeM.keptCellsW (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M (Wof a) B
        (keptEntry (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M (Wof a)
          (ConLecheX86.F2.Prove.F0.LayoutMap.initAt (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M st inl).xLog
          (ConLecheX86.F2.Prove.F0.LayoutMap.initAt (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M st inl).pairLog
          (ConLecheX86.F2.Prove.F0.LayoutMap.initAt (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M st inl).sideLog
          (ConLecheX86.F2.Prove.F0.LayoutM.lgT1M (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M inl)
          (ConLecheX86.F2.Prove.F0.LayoutM.lgT2M (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M inl) bt bf lsp
          (lZ (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M a) (liZ (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M a)
          (ConLecheX86.Hand.KeptTblEntry.tblEntry (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M (Wof a) inl)
          (ConLecheX86.Hand.Prove.F0.X2Words.xmapWordM (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M inl))) := by
  rw [ConLecheX86.F2.Compose.ValueM.mapAtOf_M hok]
  have hL := logsOK_mapOf hok
  exact kept_supp hok hB hS B inl _ _ _ _ _ bt bf lsp
    (ConLecheX86.F2.Prove.F0.LayoutMap.initAt_xLog_le hL st inl)
    (ConLecheX86.F2.Prove.F0.LayoutMap.initAt_pairLog_le hL st inl)
    (ConLecheX86.F2.Prove.F0.LayoutMap.initAt_sideLog_le hL st inl) (lgT1M_le _ _) (lgT2M_le _ _) hlsp _

/-! ## 6. The two parts in `hsupp`'s binder form, and the fit into `supp_VW` -/

end ConLecheX86.F2.Compose.PinsM.HsuppPE
