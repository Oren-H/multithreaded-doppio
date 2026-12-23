import ConLecheX86.Hand.Prove.F0.CellsLayout
import ConLecheX86.Compose.Bridge.FrPreSplitM
import ConLecheX86.Compose.FrPost.FrameJ

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Layout ConLecheX86.Prove.Store
open ConLecheX86.Prove.F0.Layout (at' nb cellsAt zeroAreas cellsAt_append zeroAreas_append carve Fits any_any
  readCells)
open ConLecheX86.Prove.F0.LayoutM (lgAppM lgLamM lgPiM lgGenM)
open ConLecheX86.Prove.F0.LayoutMap
open ConLecheX86.Prove.F0.LayoutJoinM (memoWordsM genCell)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (zbytes Wof Lof)
open ConLecheX86.Prove.F9.ClCheck.ELM (ElOK Hole top B writesNoTopB mapOf mapOf_is)
open ConLecheX86.Compose.Bridge.FrPreSplit (inT bootA fitB zeroAreas_perm' cellsAt_cons' cellsAt_nil')
open ConLecheX86.Compose.Bridge.FrPreSplitM (loA loAS loAt fitL Cells3 take)
open ConLecheX86.Compose.FrPost.FrameJ (frWordOffsJ frWordsJ frZerosJ frAreasJ FrLayoutJ)

namespace ConLecheX86.Compose.Bridge.FrPreSplitJ

/-! ## The areas with T15 and LBV -/

def hiAJ (M : LMap) (inl : Nat) : List (Nat × Nat) :=
  [(M.xstk, M.cXstk), (M.limb, M.cLimb),
   (M.rulet, 16 * 2 ^ M.sideMaxLog), (M.leqv, 16 * 2 ^ M.sideMaxLog), (M.inst, 16 * 2 ^ M.sideMaxLog),
   (M.walk, C_WALK_KINDS * C_WALK_BYTES), (M.lmemo, 32 * 2 ^ C_LOCAL_MAXLOG), (M.lbv, C_LBV_BYTES),
   (M.pair, 32 * 2 ^ M.pairMaxLog),
   (M.decl, 32 * M.cDecl), (M.block, 8 * M.cBlock), (M.order, 4 * M.cDecl),
   (M.tail, M.cPbuf), (M.indbuf, M.cPbuf), (M.rulebuf, M.cPbuf), (M.listbuf, M.cPbuf), (M.strbuf, M.cStrbuf),
   (M.ord, M.cOrd), (M.ib, M.cIb), (M.nmap, 4 * M.cIdmap), (M.lmap, 4 * M.cIdmap), (M.emap, 4 * M.cIdmap),
   (M.xrec, 2 ^ XR_SHIFT * M.cXrec), (M.xmap, 8 * 2 ^ M.xmapMaxLog),
   (M.arena, 8 * M.arenaLimit), (M.tapp, 4 * 2 ^ lgAppM M inl), (M.tlam, 4 * 2 ^ lgLamM M inl),
   (M.tpi, 4 * 2 ^ lgPiM M inl), (M.tgen, 8 * 2 ^ lgGenM M inl),
   (M.hoistix, M.cHoistix), (M.env, M.cEnv)]

/-- `FrPreSplitM.hiAS` with T15 after XMAP and LBV after XREC (the small map's address order). -/
def hiASJ (M : LMap) (inl : Nat) : List (Nat × Nat) :=
  [(M.limb, M.cLimb), (M.pair, 32 * 2 ^ M.pairMaxLog), (M.xmap, 8 * 2 ^ M.xmapMaxLog),
   (M.lmemo, 32 * 2 ^ C_LOCAL_MAXLOG),
   (M.tlam, 4 * 2 ^ lgLamM M inl), (M.tpi, 4 * 2 ^ lgPiM M inl), (M.tgen, 8 * 2 ^ lgGenM M inl),
   (M.tapp, 4 * 2 ^ lgAppM M inl), (M.xrec, 2 ^ XR_SHIFT * M.cXrec), (M.lbv, C_LBV_BYTES),
   (M.arena, 8 * M.arenaLimit), (M.nmap, 4 * M.cIdmap), (M.lmap, 4 * M.cIdmap),
   (M.emap, 4 * M.cIdmap), (M.hoistix, M.cHoistix)]

/-- Hole's second run in the address order at L. -/
def hiAtJ (L : Nat) (M : LMap) (inl : Nat) : List (Nat × Nat) := if W_END ≤ L then hiAJ M inl else hiASJ M inl

/-- `FrPreSplitM.allAreas` with T15 and LBV, tagged `W_LOCAL` and `W_LBV`, after WALK. -/
def allAreasJ (M : LMap) (inl : Nat) : List (Nat × Nat × Nat) :=
  [(S_BIH, S_BIH, 4 * C_BIH),
   (2490368, 2490368, 147456), (W_BVAR, W_BVAR, 4 * 65536), (W_OVL, W_OVL, 16 * C_OVL), (W_OVLMAP, W_OVLMAP, 8 * 2 ^ C_OVLMAP_LOG), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES),
   (W_OVLREC, W_OVLREC, C_OVLREC), (W_PN, W_PN, C_PN),(276824064, 276824064, 58720256), (ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ, ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ, ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES), (W_STACK_LO, W_STACK_LO, M.stackHi - 8 - W_STACK_LO),
   (W_XSTK, M.xstk, M.cXstk), (W_LIMB, M.limb, M.cLimb),
   (W_RULET, M.rulet, 16 * 2 ^ M.sideMaxLog), (W_LEQV, M.leqv, 16 * 2 ^ M.sideMaxLog),
   (W_INST, M.inst, 16 * 2 ^ M.sideMaxLog), (W_WALK, M.walk, C_WALK_KINDS * C_WALK_BYTES),
   (W_LOCAL, M.lmemo, 32 * 2 ^ C_LOCAL_MAXLOG), (W_LBV, M.lbv, C_LBV_BYTES),
   (W_PAIR, M.pair, 32 * 2 ^ M.pairMaxLog),
   (W_DECL, M.decl, 32 * M.cDecl), (W_BLOCK, M.block, 8 * M.cBlock), (W_ORDER, M.order, 4 * M.cDecl),
   (W_TAIL, M.tail, M.cPbuf), (W_INDBUF, M.indbuf, M.cPbuf), (W_RULEBUF, M.rulebuf, M.cPbuf),
   (W_LISTBUF, M.listbuf, M.cPbuf), (W_STRBUF, M.strbuf, M.cStrbuf),
   (W_ORD, M.ord, M.cOrd), (W_IB, M.ib, M.cIb), (W_NMAP, M.nmap, 4 * M.cIdmap), (W_LMAP, M.lmap, 4 * M.cIdmap),
   (W_EMAP, M.emap, 4 * M.cIdmap),
   (W_XREC, M.xrec, 2 ^ XR_SHIFT * M.cXrec), (W_XMAP, M.xmap, 8 * 2 ^ M.xmapMaxLog),
   (W_ARENA, M.arena, 8 * M.arenaLimit), (W_TAPP, M.tapp, 4 * 2 ^ lgAppM M inl),
   (W_TLAM, M.tlam, 4 * 2 ^ lgLamM M inl), (W_TPI, M.tpi, 4 * 2 ^ lgPiM M inl),
   (W_TGEN, M.tgen, 8 * 2 ^ lgGenM M inl),
   (W_HOISTIX, M.hoistix, M.cHoistix), (W_ENV, M.env, M.cEnv)]

theorem allAreasJ_snd (M : LMap) (inl : Nat) :
    (allAreasJ M inl).map Prod.snd = bootA ++ loA M ++ hiAJ M inl := rfl

/-! ## The second run fits, in both maps -/

theorem fitHSJ (L inl : Nat) (hL : W_SMALL_MIN ≤ L) : Fits (small L).stackHi (hiASJ (small L) inl) L := by
  have hA : 2 ^ lgAppM (small L) inl ≤ 2 ^ 29 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have hB : 2 ^ lgLamM (small L) inl ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have hP : 2 ^ lgPiM (small L) inl ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have hG : 2 ^ lgGenM (small L) inl ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have hR := smTop_le_words hL
  have hE : (small L).endB ≤ L := (small_OK hL).endB_le
  simp only [hiASJ, Fits]
  generalize 2 ^ lgAppM (small L) inl = xA at hA ⊢
  generalize 2 ^ lgLamM (small L) inl = xB at hB ⊢
  generalize 2 ^ lgPiM (small L) inl = xP at hP ⊢
  generalize 2 ^ lgGenM (small L) inl = xG at hG ⊢
  simp only [small, smArenaLimit, smTopBytes, W_STACK_HI_SM, W_LIMB_SM, C_LIMB_SM, W_PAIR_SM, C_PAIR_MAXLOG_SM,
    W_XMAP_SM, C_XMAP_MAXLOG_SM, W_XREC_SM, C_XREC_SM, XR_SHIFT, W_TLAM_SM, W_TPI_SM, W_TGEN_SM, W_TAPP_SM, W_ARENA_SM,
    C_IDMAP_SM, C_HOISTIX_SM, EL_WORD_SHIFT, W_SMALL_MIN, W_LOCAL_SM, W_LBV_SM, C_LOCAL_MAXLOG,
    C_LBV_BYTES] at hL hR hE ⊢
  and_intros <;> omega

theorem fitHFJ (inl L : Nat) (hL : W_END ≤ L) : Fits full.stackHi (hiAJ full inl) L := by
  have hA : 2 ^ lgAppM full inl ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have hB : 2 ^ lgLamM full inl ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have hP : 2 ^ lgPiM full inl ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have hG : 2 ^ lgGenM full inl ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  obtain ⟨pA, hpA⟩ : ∃ p, p = 2 ^ lgAppM full inl := ⟨_, rfl⟩
  obtain ⟨pB, hpB⟩ : ∃ p, p = 2 ^ lgLamM full inl := ⟨_, rfl⟩
  obtain ⟨pP, hpP⟩ : ∃ p, p = 2 ^ lgPiM full inl := ⟨_, rfl⟩
  obtain ⟨pG, hpG⟩ : ∃ p, p = 2 ^ lgGenM full inl := ⟨_, rfl⟩
  rw [← hpA] at hA
  rw [← hpB] at hB
  rw [← hpP] at hP
  rw [← hpG] at hG
  simp only [hiAJ, Fits]
  rw [← hpA, ← hpB, ← hpP, ← hpG]
  simp only [full]
  simp only [ConLecheX86.Hand.Prove.F0.CellsLayout.W_WSC, ConLecheX86.Hand.Prove.F0.CellsLayout.C_WSC_BYTES, ConLecheX86.Hand.Prove.F0.CellsLayout.W_LLQ, ConLecheX86.Hand.Prove.F0.CellsLayout.C_LLQ_BYTES, W_STACK_HI, W_XSTK, W_LIMB, W_RULET, W_LEQV, W_INST, W_WALK, W_PAIR, W_DECL, W_BLOCK, W_ORDER, W_TAIL,
    W_INDBUF, W_RULEBUF, W_LISTBUF, W_STRBUF, W_ORD, W_IB, W_NMAP, W_LMAP, W_EMAP, W_XREC, W_XMAP, W_ARENA, W_TAPP,
    W_TLAM, W_TPI, W_TGEN, W_HOISTIX, W_ENV, W_END, C_XSTK, C_LIMB, C_SIDE_MAXLOG, C_WALK_KINDS, C_WALK_BYTES,
    C_PAIR_MAXLOG, C_DECL, C_BLOCK, C_PBUF, C_STRBUF, C_ORD, C_IB, C_IDMAP, C_XREC, XR_SHIFT, C_XMAP_MAXLOG,
    C_ARENA_WORDS, C_HOISTIX, C_ENV, W_LOCAL, W_LBV, C_LOCAL_MAXLOG, C_LBV_BYTES] at hL ⊢
  and_intros <;> (first | exact trivial | omega)

theorem fitHJ {M : LMap} {L : Nat} (hM : M.Is L) (inl : Nat) : Fits M.stackHi (hiAtJ L M inl) L := by
  rcases hM with ⟨rfl, hL⟩ | ⟨rfl, hL, hL'⟩
  · simp only [hiAtJ, hL, ↓reduceIte]; exact fitHFJ inl L hL
  · have hn : ¬ W_END ≤ L := Nat.not_le.mpr hL'
    simp only [hiAtJ, hn, ↓reduceIte]; exact fitHSJ L inl hL

def smallIdxJ : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 22, 23, 24, 25, 26, 27, 8, 12, 13, 14, 15, 10, 19, 20, 21, 40, 28, 9, 11, 18, 33, 16, 36, 37, 38, 35, 32, 17, 34, 29, 30, 31, 39]

set_option maxRecDepth 100000 in
theorem smallIdxJ_perm : smallIdxJ.Perm (List.range 41) := by decide

def atIdxJ (M : LMap) (inl i : Nat) : Nat × Nat := (loA M ++ hiAJ M inl).getD i (0, 0)

theorem perm_smallJ (M : LMap) (inl : Nat) : (loAS M ++ hiASJ M inl).Perm (loA M ++ hiAJ M inl) := by
  have e1 : loAS M ++ hiASJ M inl = smallIdxJ.map (atIdxJ M inl) := rfl
  have e2 : (List.range 41).map (atIdxJ M inl) = loA M ++ hiAJ M inl := rfl
  have h := List.Perm.map (atIdxJ M inl) smallIdxJ_perm
  rw [e2] at h
  rw [e1]
  exact h

variable [XHost]

theorem zeroAreas_atJ (W : BitVec 64) (L : Nat) (M : LMap) (inl : Nat) :
    zeroAreas W (loAt L M) ∗ zeroAreas W (hiAtJ L M inl) = zeroAreas W (loA M) ∗ zeroAreas W (hiAJ M inl) := by
  by_cases h : W_END ≤ L
  · simp only [loAt, hiAtJ, h, ↓reduceIte]
  · simp only [loAt, hiAtJ, h, ↓reduceIte]
    rw [← zeroAreas_append, ← zeroAreas_append]
    exact zeroAreas_perm' W (perm_smallJ M inl)

/-- The boot region and Hole's two runs, carved over the map with T15 and LBV. -/
theorem carve_holeJ {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64) (inl : Nat) :
    zbytes (W + 4096#64) 2093048 ∗
        (zbytes (W + 2097152#64) (M.stackHi - 8 - 2097152) ∗ zbytes (W + BitVec.ofNat 64 M.stackHi) (L - M.stackHi)) ⊢
      (zeroAreas W bootA ∗ (zeroAreas W (loA M) ∗ zeroAreas W (hiAJ M inl))) ∗ anyHeap := by
  have hR : zbytes (W + 4096#64) 2093048 ⊢ zeroAreas W bootA ∗ anyHeap := carve W 4096 bootA 2097144 fitB
  have h1 : zbytes (W + 2097152#64) (M.stackHi - 8 - 2097152) ⊢ zeroAreas W (loAt L M) ∗ anyHeap :=
    carve W 2097152 (loAt L M) (M.stackHi - 8) (fitL hM)
  have h2 : zbytes (W + BitVec.ofNat 64 M.stackHi) (L - M.stackHi) ⊢ zeroAreas W (hiAtJ L M inl) ∗ anyHeap :=
    carve W M.stackHi (hiAtJ L M inl) L (fitHJ hM inl)
  have hH := entails_trans (sepConj_mono h1 h2) (any_any _ _)
  rw [zeroAreas_atJ] at hH
  exact entails_trans (sepConj_mono hR hH) (any_any _ _)

/-! ## The carve of the whole left side -/

/-- Every single word of the left side: `FrPreSplitM.allW`'s, with `ELJ.ElOut`'s four memo words after the
capped words. -/
def allWJ (a : CallArgs) : List (Nat × BitVec 64) :=
  [(1216, top a), (2144, B a), (S_WBASE, Wof a), (S_IN_LEN, nb a.b.size), (S_WORK_LEN, nb (Lof a))] ++
    writesNoTopB (mapOf a) (Wof a) a.b.size (Lof a) ++ memoWordsM (mapOf a) (Wof a) a.b.size ++
    [(64, 4611686018427387904#64), (1408, a.inp), (1416, a.pins), (1424, BitVec.ofNat 64 a.pb.size)]

/-- The two u32 halves of the word at `S_OVL_GEN`: the generation cell at 1 and the high half at 0. -/
def GenH (W : BitVec 64) : SepProp :=
  genCell W (BitVec.ofNat 32 1) ∗ ((W + BitVec.ofNat 64 S_OVL_GEN + 4#64) ↦₃₂ (0#32 : BitVec 32))

omit [XHost] in
theorem cellsAt_allWJ (a : CallArgs) :
    cellsAt (Wof a) (allWJ a) =
      (((((Wof a + 1216#64) ↦₆₄ top a) ∗ ((Wof a + 2144#64) ↦₆₄ B a) ∗
        ((Wof a + BitVec.ofNat 64 S_WBASE) ↦₆₄ Wof a) ∗
        ((Wof a + BitVec.ofNat 64 S_IN_LEN) ↦₆₄ nb a.b.size) ∗ ((Wof a + BitVec.ofNat 64 S_WORK_LEN) ↦₆₄ nb (Lof a)) ∗
        emp) ∗
      cellsAt (Wof a) (writesNoTopB (mapOf a) (Wof a) a.b.size (Lof a))) ∗
      cellsAt (Wof a) (memoWordsM (mapOf a) (Wof a) a.b.size)) ∗
      (((Wof a + 64#64) ↦₆₄ 4611686018427387904#64) ∗ ((Wof a + 1408#64) ↦₆₄ a.inp) ∗
        ((Wof a + 1416#64) ↦₆₄ a.pins) ∗ ((Wof a + 1424#64) ↦₆₄ BitVec.ofNat 64 a.pb.size) ∗ emp) := by
  rw [allWJ, cellsAt_append, cellsAt_append, cellsAt_append]
  simp only [cellsAt_cons', cellsAt_nil']

omit [XHost] in
theorem zeroAreas_allAreasJ (W : BitVec 64) (M : LMap) (inl : Nat) :
    zeroAreas W ((allAreasJ M inl).map Prod.snd) =
      (zeroAreas W bootA ∗ zeroAreas W (loA M)) ∗ zeroAreas W (hiAJ M inl) := by
  rw [allAreasJ_snd, zeroAreas_append, zeroAreas_append]

omit [XHost] in
/-- The factors of `carve_allJ`, reassociated (variables only). -/
theorem carve_acJ (A Bw r1 r2 r3 WN MW G f1 f2 f3 f4 ZO GH zB zL zH AH R : SepProp) :
    A ∗ Bw ∗ ((r1 ∗ r2 ∗ r3) ∗ WN ∗ MW ∗ G ∗ (f1 ∗ f2 ∗ f3 ∗ f4 ∗ ZO ∗ GH)) ∗ ((zB ∗ (zL ∗ zH)) ∗ AH) ∗ R =
      (((((A ∗ Bw ∗ r1 ∗ r2 ∗ r3 ∗ emp) ∗ WN) ∗ MW) ∗ (f1 ∗ f2 ∗ f3 ∗ f4 ∗ emp)) ∗ ZO ∗ ((zB ∗ zL) ∗ zH)) ∗
        (G ∗ GH) ∗ AH ∗ R := by
  simp only [sepConj_emp]
  ac_rfl

theorem carve_allJ (a : CallArgs) (hok : ElOK a) (R : SepProp) :
    ((Wof a + 1216#64) ↦₆₄ top a) ∗ ((Wof a + 2144#64) ↦₆₄ B a) ∗ ConLecheX86.Prove.F9.ClCheck.ELJ.ElOut a ∗
        zbytes (Wof a + 4096#64) 2093048 ∗ Hole a ∗ R ⊢
      Cells3 (Wof a) (allWJ a) ConLecheX86.Prove.F9.ClCheck.ELJ.zeroOffsJ (allAreasJ (mapOf a) a.b.size) ∗
        GenH (Wof a) ∗ anyHeap ∗ R := by
  have hZ : zbytes (Wof a + 4096#64) 2093048 ∗ Hole a ⊢
      (zeroAreas (Wof a) bootA ∗ (zeroAreas (Wof a) (loA (mapOf a)) ∗ zeroAreas (Wof a) (hiAJ (mapOf a) a.b.size))) ∗
        anyHeap :=
    carve_holeJ (mapOf_is hok) (Wof a) a.b.size
  rw [← sepConj_assoc (zbytes (Wof a + 4096#64) 2093048) (Hole a) R]
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hZ)))) ?_
  unfold Cells3 GenH
  rw [cellsAt_allWJ a, zeroAreas_allAreasJ]
  exact Entails.of_eq (carve_acJ ((Wof a + 1216#64) ↦₆₄ top a) ((Wof a + 2144#64) ↦₆₄ B a)
    ((Wof a + BitVec.ofNat 64 S_WBASE) ↦₆₄ Wof a)
    ((Wof a + BitVec.ofNat 64 S_IN_LEN) ↦₆₄ nb a.b.size) ((Wof a + BitVec.ofNat 64 S_WORK_LEN) ↦₆₄ nb (Lof a))
    (cellsAt (Wof a) (writesNoTopB (mapOf a) (Wof a) a.b.size (Lof a)))
    (cellsAt (Wof a) (memoWordsM (mapOf a) (Wof a) a.b.size)) (genCell (Wof a) (BitVec.ofNat 32 1))
    ((Wof a + 64#64) ↦₆₄ 4611686018427387904#64)
    ((Wof a + 1408#64) ↦₆₄ a.inp) ((Wof a + 1416#64) ↦₆₄ a.pins) ((Wof a + 1424#64) ↦₆₄ BitVec.ofNat 64 a.pb.size)
    (cellsAt (Wof a) (ConLecheX86.Prove.F9.ClCheck.ELJ.zeroOffsJ.map (·, 0#64)))
    ((Wof a + BitVec.ofNat 64 S_OVL_GEN + 4#64) ↦₃₂ (0#32 : BitVec 32))
    (zeroAreas (Wof a) bootA) (zeroAreas (Wof a) (loA (mapOf a)))
    (zeroAreas (Wof a) (hiAJ (mapOf a) a.b.size)) anyHeap R)

/-! ## The frame's part of the carve -/

def frOffsJ : List Nat := frWordOffsJ ++ ConLecheX86.Compose.FrPost.frZeroOffs ++
  (ConLecheX86.Compose.FrPost.frAreaBases ++ [W_LOCAL, W_LBV])

omit [XHost] in
/-- The frame's words out of the left side's are `FrameJ.frWordsJ` (by `rfl`: the filters compute). -/
theorem allWJ_fr (a : CallArgs) :
    (allWJ a).filter (fun p => inT frOffsJ p.1) =
      frWordsJ (mapOf a) (Wof a) a.b.size (Lof a) := by
  rfl

omit [XHost] in
set_option maxRecDepth 100000 in
theorem zeroOffsJ_fr :
    ConLecheX86.Prove.F9.ClCheck.ELJ.zeroOffsJ.filter (inT frOffsJ) = frZerosJ := by
  decide

omit [XHost] in
/-- The frame's areas out of the carve's are `FrameJ.frAreasJ` (by `rfl`: the tags are constants). -/
theorem allAreasJ_fr (M : LMap) (inl : Nat) :
    ((allAreasJ M inl).filter (fun p => inT frOffsJ p.1)).map Prod.snd = frAreasJ M := by
  rfl

/-- What the frame leaves of the carve, for the next takers. -/
def RestJ (a : CallArgs) : SepProp :=
  Cells3 (Wof a) ((allWJ a).filter (fun p => !inT frOffsJ p.1))
    (ConLecheX86.Prove.F9.ClCheck.ELJ.zeroOffsJ.filter (fun o => !inT frOffsJ o))
    ((allAreasJ (mapOf a) a.b.size).filter (fun p => !inT frOffsJ p.1))

omit [XHost] in
theorem swap3 (F Rr G : SepProp) : (F ∗ Rr) ∗ G = (F ∗ G) ∗ Rr := by ac_rfl

/-- **The frame's part of the carve, beside the generation halves, IS `FrLayoutJ`** (the three filters are
`allWJ_fr`, `zeroOffsJ_fr`, `allAreasJ_fr`). -/
theorem frPart_eq (a : CallArgs) :
    Cells3 (Wof a) ((allWJ a).filter (fun p => inT frOffsJ p.1))
        (ConLecheX86.Prove.F9.ClCheck.ELJ.zeroOffsJ.filter (inT frOffsJ))
        ((allAreasJ (mapOf a) a.b.size).filter (fun p => inT frOffsJ p.1)) ∗ GenH (Wof a) =
      FrLayoutJ (mapOf a) (Wof a) a.b.size (Lof a) := by
  unfold Cells3 GenH FrLayoutJ
  rw [allWJ_fr a, zeroOffsJ_fr, allAreasJ_fr]
  simp only [sepConj_assoc]

/-- **The frame take**: the carve and the generation halves are `FrLayoutJ` at the call's map and `RestJ`. -/
theorem frame_takeJ (a : CallArgs) :
    Cells3 (Wof a) (allWJ a) ConLecheX86.Prove.F9.ClCheck.ELJ.zeroOffsJ (allAreasJ (mapOf a) a.b.size) ∗
        GenH (Wof a) =
      FrLayoutJ (mapOf a) (Wof a) a.b.size (Lof a) ∗ RestJ a := by
  rw [take (Wof a) (allWJ a) ConLecheX86.Prove.F9.ClCheck.ELJ.zeroOffsJ (allAreasJ (mapOf a) a.b.size) frOffsJ]
  refine (swap3 _ _ _).trans ?_
  exact congrArg (· ∗ RestJ a) (frPart_eq a)

/-- **The left side of `FrSideJ.fr_pre`, with the frame taken**: `FrLayoutJ` at the call's map, `RestJ` for the
next takers, the gaps, and `R`. -/
theorem frame_splitJ (a : CallArgs) (hok : ElOK a) (R : SepProp) :
    ((Wof a + 1216#64) ↦₆₄ top a) ∗ ((Wof a + 2144#64) ↦₆₄ B a) ∗ ConLecheX86.Prove.F9.ClCheck.ELJ.ElOut a ∗
        zbytes (Wof a + 4096#64) 2093048 ∗ Hole a ∗ R ⊢
      FrLayoutJ (mapOf a) (Wof a) a.b.size (Lof a) ∗ RestJ a ∗ anyHeap ∗ R := by
  refine entails_trans (carve_allJ a hok R) (Entails.of_eq ?_)
  exact (sepConj_assoc _ _ _).symm.trans
    ((congrArg (· ∗ (anyHeap ∗ R)) (frame_takeJ a)).trans (sepConj_assoc _ _ _))

end ConLecheX86.Compose.Bridge.FrPreSplitJ

/-! ## The axioms of what this file adds -/
