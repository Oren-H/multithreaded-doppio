import ConLecheX86.Compose.Bridge.FrPreSplit8J
import ConLecheX86.Compose.Bridge.FrPreSplit4M
import ConLecheX86.Compose.FrPost.FrameJ5
import ConLecheX86.Compose.Bridge.FrontTM

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Layout ConLecheX86.Prove.Store
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F0.Layout (bv0 cellsAt zeroAreas)
open ConLecheX86.Prove.F0.LayoutM (gen0M)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F9.ClCheck (zbytes Wof Lof)
open ConLecheX86.Prove.F9.ClCheck.ELM (ElOK Hole top B mapOf)
open ConLecheX86.Prove.F9.FrPreLCellsM (ownCells)
open ConLecheX86.Compose.Bridge.FrPreIdsM (idWords idBytes)
open ConLecheX86.Prove.F9.FrPreWords (Words)
open ConLecheX86.Compose.Bridge.FrPreSplit (inT)
open ConLecheX86.Compose.Bridge.FrPreSplit3H (T12 taken4Z)
open ConLecheX86.Compose.Bridge.FrPreSplitM (Cells3 take hPre declPre FixOwn)
open ConLecheX86.Compose.Bridge.FrPreSplit3M (biPre orderPre)
open ConLecheX86.Compose.Bridge.FrPreSplit4M (taken4W taken4A viPre taken4_eq vi_cells)
open ConLecheX86.Compose.Bridge.FrPreSplit8J (rest4WJ rest4ZJ rest4AJ fr_pre_split9J)
open ConLecheX86.Compose.FrPost.FrameJ5 (LimbLay FrLayoutJ5 frLayoutJ_split limbLay_eq capGJ CapLay)
open ConLecheX86.Prove.F10.BiInit (wholeT)

namespace ConLecheX86.Compose.Bridge.FrPreSplit12J

/-! ## Stage 4: the store tables' part -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rest4WJ_T12 (a : CallArgs) : (rest4WJ a).filter (fun p => inT T12 p.1) = taken4W a := by
  rfl

set_option maxRecDepth 100000 in
theorem rest4ZJ_T12 : rest4ZJ.filter (inT T12) = taken4Z := by
  decide

theorem rest4AJ_T12 (M : LMap) (inl : Nat) :
    (rest4AJ M inl).filter (fun p => inT T12 p.1) = taken4A M inl := by
  rfl

/-- The words left after stage 4. -/
def rest5WJ (a : CallArgs) : List (Nat × BitVec 64) := (rest4WJ a).filter (fun p => !inT T12 p.1)

/-- The zero words left after stage 4. -/
def rest5ZJ : List Nat := rest4ZJ.filter (fun o => !inT T12 o)

/-- The areas left after stage 4. -/
def rest5AJ (M : LMap) (inl : Nat) : List (Nat × Nat × Nat) := (rest4AJ M inl).filter (fun p => !inT T12 p.1)

/-- **The fourteen cap words' offsets and the INST area's tag** (`OuterCap.capCells`), stage 6's pick. -/
def capOffs6 : List Nat :=
  [S_SCR_BASE, S_SCR_MARK, S_TAPP_MARK, S_TLAM_MARK, S_TPI_MARK, S_TGEN_MARK, S_FLUSH_N, S_PROMO_TOP,
    S_PROMO_LIMIT, S_SMALL, S_ARENA_END, S_ENV_SCAN, S_INST_MASK, S_INST_BASE, W_INST]

set_option maxRecDepth 100000 in
theorem rest5ZJ_cap : rest5ZJ.filter (inT capOffs6) = [S_FLUSH_N] := by
  decide

set_option maxRecDepth 100000 in
theorem rest5AJ_cap (M : LMap) (inl : Nat) :
    (rest5AJ M inl).filter (fun p => inT capOffs6 p.1) = [(W_INST, M.inst, 16 * 2 ^ M.sideMaxLog)] := by
  rfl

/-- The words left after stage 6. -/
def rest6WJ (a : CallArgs) : List (Nat × BitVec 64) := (rest5WJ a).filter (fun p => !inT capOffs6 p.1)

/-- The zero words left after stage 6. -/
def rest6ZJ : List Nat := rest5ZJ.filter (fun o => !inT capOffs6 o)

/-- The areas left after stage 6. -/
def rest6AJ (M : LMap) (inl : Nat) : List (Nat × Nat × Nat) := (rest5AJ M inl).filter (fun p => !inT capOffs6 p.1)

variable [XHost]

/-- The thirteen written cap words in the joined list's order, at the entry's cap ghost. -/
def capWordsJ (M : LMap) (W : BitVec 64) (inl L : Nat) : List (Nat × BitVec 64) :=
  [(S_SCR_BASE, (capGJ M W inl L).scrBase), (S_SCR_MARK, (capGJ M W inl L).scrMark),
    (S_PROMO_TOP, (capGJ M W inl L).promoTop), (S_PROMO_LIMIT, (capGJ M W inl L).promoLimit),
    (S_TAPP_MARK, (capGJ M W inl L).tappMark), (S_TLAM_MARK, (capGJ M W inl L).tlamMark),
    (S_TPI_MARK, (capGJ M W inl L).tpiMark), (S_TGEN_MARK, (capGJ M W inl L).tgenMark),
    (S_INST_MASK, (capGJ M W inl L).instMask),
    (S_INST_BASE, (capGJ M W inl L).instBase), (S_ENV_SCAN, (capGJ M W inl L).envScan),
    (S_SMALL, (capGJ M W inl L).small), (S_ARENA_END, (capGJ M W inl L).arenaEnd)]

omit [XHost] in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem rest5WJ_cap (a : CallArgs) :
    (rest5WJ a).filter (fun p => inT capOffs6 p.1) = capWordsJ (mapOf a) (Wof a) a.b.size (Lof a) := by
  rfl

omit [XHost] in
/-- `LayoutCells.words64_zero` with the zero word written `0#64`, as `OuterCap.instCells` writes it. -/
theorem words64_zero' (p : BitVec 64) (n : Nat) :
    (p ↦₆₄* List.replicate n 0#64) = (p ↦ₛ List.replicate (8 * n) 0) :=
  ConLecheX86.Prove.F0.Layout.words64_zero p n

omit [XHost] in
/-- **Stage 6's pick as cells** gives the cap words' share of the frame: the thirteen written words, `S_FLUSH_N`,
and the INST area's first `2 * 2 ^ lgSideM M inl` zero words (the area is `16 * 2 ^ M.sideMaxLog` bytes, its tail
goes to `anyHeap`), with `InstOK` at the entry's ghost given (`instOK_capGJ`). -/
theorem capJ6 (M : LMap) (W : BitVec 64) (inl L : Nat)
    (hI : ConLecheX86.Compose.OuterCap.InstOK (capGJ M W inl L))
    (hle : ConLecheX86.Prove.F0.LayoutM.lgSideM M inl ≤ M.sideMaxLog) :
    Cells3 W (capWordsJ M W inl L) [S_FLUSH_N] [(W_INST, M.inst, 16 * 2 ^ M.sideMaxLog)] ⊢
      CapLay M W inl L ∗ anyHeap := by
  obtain ⟨d, hd⟩ : ∃ d, 16 * 2 ^ M.sideMaxLog = 8 * (2 * 2 ^ ConLecheX86.Prove.F0.LayoutM.lgSideM M inl) + d :=
    ⟨16 * 2 ^ M.sideMaxLog - 8 * (2 * 2 ^ ConLecheX86.Prove.F0.LayoutM.lgSideM M inl), by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hle; omega⟩
  simp only [Cells3, List.map_nil, List.map_cons, zeroAreas, sepConj_emp]
  rw [hd, ConLecheX86.Prove.F0.Layout.zbytes_add, ← words64_zero']
  refine entails_trans (Entails.of_eq ?_) (sepConj_mono_right (entails_anyHeap
    ((ConLecheX86.Prove.F0.Layout.at' W M.inst + BitVec.ofNat 64 (8 * (2 * 2 ^ ConLecheX86.Prove.F0.LayoutM.lgSideM M inl))) ↦ₛ
      List.replicate d 0)))
  unfold CapLay ConLecheX86.Compose.OuterCap.capCells ConLecheX86.Compose.OuterCap.instCells
  rw [pure_sepConj_of_true hI]
  simp only [capWordsJ, capGJ, cellsAt, sepConj_emp]
  ac_rfl

omit [XHost] in
/-- The side tables' log is at most the map's largest (`logOf` takes the minimum with it). -/
theorem lgSideM_le (M : LMap) (inl : Nat) : ConLecheX86.Prove.F0.LayoutM.lgSideM M inl ≤ M.sideMaxLog := by
  unfold ConLecheX86.Prove.F0.LayoutM.lgSideM ConLecheX86.Prove.F0.Layout.logOf
  exact Nat.min_le_right _ _

omit [XHost] in
/-- **The INST area's facts at the entry's ghost** (`OuterCap.InstOK`): the base `W + M.inst` is 8-aligned and does
not wrap, `2 * 2 ^ lgSideM M inl` is a positive multiple of 8 (`lgSideM ≥ C_SIDE_MINLOG = 10`, as both maps'
`sideMaxLog` is at least that), and the text's byte count from the entry's `S_INST_MASK` is the area's. -/
theorem instOK_capGJ (M : LMap) (L' : Nat) (hM : M.Is L') (W : BitVec 64) (inl L : Nat)
    (hal : W.toNat % 8 = 0) (hW : W.toNat + M.endB ≤ 2 ^ 64) :
    ConLecheX86.Compose.OuterCap.InstOK (capGJ M W inl L) := by
  have hfit : M.inst + 16 * 2 ^ M.sideMaxLog ≤ M.endB ∧ M.inst % 8 = 0 ∧ C_SIDE_MINLOG ≤ M.sideMaxLog ∧
      M.sideMaxLog ≤ 24 := by
    rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
    · exact ⟨by decide, by decide, by decide, by decide⟩
    · refine ⟨?_, (by decide : W_INST_SM % 8 = 0), (by decide : C_SIDE_MINLOG ≤ C_SIDE_MAXLOG_SM),
        (by decide : C_SIDE_MAXLOG_SM ≤ 24)⟩
      have h : W_INST_SM + 16 * 2 ^ C_SIDE_MAXLOG_SM ≤ W_ARENA_SM := by decide
      exact Nat.le_trans h (Nat.le_add_right _ _)
  obtain ⟨hf1, hf2, hf3, hf4⟩ := hfit
  have hr : C_SIDE_MINLOG ≤ ConLecheX86.Prove.F0.LayoutM.lgSideM M inl ∧
      ConLecheX86.Prove.F0.LayoutM.lgSideM M inl ≤ M.sideMaxLog := by
    unfold ConLecheX86.Prove.F0.LayoutM.lgSideM
    exact ConLecheX86.Prove.F0.Layout.logOf_range _ _ _ (by decide) hf3
  have hr1 : C_SIDE_MINLOG ≤ ConLecheX86.Prove.F0.LayoutM.lgSideM M inl := hr.1
  have hr2 : ConLecheX86.Prove.F0.LayoutM.lgSideM M inl ≤ M.sideMaxLog := hr.2
  generalize hk : ConLecheX86.Prove.F0.LayoutM.lgSideM M inl = k at hr1 hr2
  have hk10 : 10 ≤ k := hr1
  have hp : 2 ^ k ≤ 2 ^ M.sideMaxLog := Nat.pow_le_pow_right (by decide) hr2
  have hp24 : 2 ^ M.sideMaxLog ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) hf4
  have hpk : 2 ^ k ≤ 2 ^ 24 := Nat.le_trans hp hp24
  have hp1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hS1 : 1 ≤ 2 ^ M.sideMaxLog := Nat.one_le_two_pow
  have hwl := W.isLt
  have hbase : (ConLecheX86.Prove.F0.Layout.at' W M.inst).toNat = W.toNat + M.inst := by
    rw [ConLecheX86.Prove.F0.Layout.at', BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : M.inst < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have e4 : 2 ^ (j + 2) = 2 ^ j * 2 * 2 := by rw [Nat.pow_succ, Nat.pow_succ]
  simp only [ConLecheX86.Compose.OuterCap.InstOK, capGJ, hk]
  refine ⟨by rw [hbase]; omega, ⟨2 ^ j, Nat.one_le_two_pow, by omega⟩, by rw [hbase]; omega, ?_⟩
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, EL_LG_SIDE, Nat.reducePow, ConLecheX86.Prove.F0.Layout.nb] at hpk ⊢
  omega

/-- **Stage 6**: stage 5's rest gives the cap words' share (with `anyHeap`) and what is left, at a call whose
INST facts hold (`instOK_capGJ`). -/
theorem rest5_cap (a : CallArgs) (hI : ConLecheX86.Compose.OuterCap.InstOK (capGJ (mapOf a) (Wof a) a.b.size (Lof a)))
    (hle : ConLecheX86.Prove.F0.LayoutM.lgSideM (mapOf a) a.b.size ≤ (mapOf a).sideMaxLog) :
    Cells3 (Wof a) (rest5WJ a) rest5ZJ (rest5AJ (mapOf a) a.b.size) ⊢
      (CapLay (mapOf a) (Wof a) a.b.size (Lof a) ∗ anyHeap) ∗
        Cells3 (Wof a) (rest6WJ a) rest6ZJ (rest6AJ (mapOf a) a.b.size) := by
  rw [take (Wof a) (rest5WJ a) rest5ZJ (rest5AJ (mapOf a) a.b.size) capOffs6, rest5WJ_cap, rest5ZJ_cap,
    rest5AJ_cap]
  · exact sepConj_mono_left (capJ6 (mapOf a) (Wof a) a.b.size (Lof a) hI hle)
  all_goals rfl

/-! ## The front's view at the entry, over the map -/

/-- **The front's view image at the entry**: the store tables' (the empty bvar table and T_GEN at the map's place
and log) and the limb space's `frontNL M` zero words. -/
def viOfLM (M : LMap) (W : BitVec 64) (inl : Nat) : (ConLecheX86.Compose.Bridge.FrontTM.frontT M).V.Img :=
  (((⟨bv0 W, gen0M M W inl⟩ : StoreTImg) : wholeT.V.Img),
    List.replicate (ConLecheX86.Compose.Bridge.FrontTM.frontNL M) 0)

/-- The front's view's cells over the map: the store tables' and the limb cells (`Bridge.limbT`), at any image. -/
theorem frontTM_cells (M : LMap) (W : BitVec 64) (i : (ConLecheX86.Compose.Bridge.FrontTM.frontT M).V.Img) :
    (ConLecheX86.Compose.Bridge.FrontTM.frontT M).V.cells W i =
      wholeT.V.cells W i.1 ∗ ConLecheX86.Compose.Bridge.LimbAt W (ConLecheX86.Prove.View.WholeM.limbW M W) i.2 :=
  rfl

/-- **`viPre ∗ LimbLay` IS the front's view's cells at `viOfLM`**, over a map whose limb area is a whole number
of words. -/
theorem vi_cellsLM (M : LMap) (W : BitVec 64) (inl : Nat) (h8 : M.cLimb % 8 = 0) :
    viPre M W inl ∗ LimbLay M W =
      (ConLecheX86.Compose.Bridge.FrontTM.frontT M).V.cells W (viOfLM M W inl) := by
  rw [frontTM_cells, limbLay_eq M W h8, vi_cells]
  rfl

/-! ## The split -/

/-- **`FrPreSplit8J.fr_pre_split9J` with stages 4 and 5**: the frame is the limb share and the stage-5 frame, and
the rest gives the store tables' part `viPre (mapOf a) ..` and what is left. -/
theorem fr_pre_split12J (a : CallArgs) (hok : ElOK a) (R : SepProp) :
    ((Wof a + 1216#64) ↦₆₄ top a) ∗ ((Wof a + 2144#64) ↦₆₄ B a) ∗ ConLecheX86.Prove.F9.ClCheck.ELJ.ElOut a ∗
        zbytes (Wof a + 4096#64) 2093048 ∗ Hole a ∗ R ⊢
      (LimbLay (mapOf a) (Wof a) ∗ FrLayoutJ5 (mapOf a) (Wof a) a.b.size (Lof a)) ∗
        (ownCells (mapOf a) (Wof a) ∗ hPre (mapOf a) (Wof a) ∗ (idWords (mapOf a) (Wof a) ∗ idBytes (mapOf a) (Wof a)) ∗
          declPre (mapOf a) (Wof a) ∗ Words (Wof a) 0#64 a.pins (BitVec.ofNat 64 a.pb.size) 0#64 0#64 ∗ FixOwn a ∗
          biPre (mapOf a) (Wof a) a.b.size ∗ orderPre (mapOf a) (Wof a) ∗
          (((Wof a + 2160#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).cHoistix) ∗
            ((Wof a + 2168#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).cPbuf) ∗
            ((Wof a + 2176#64) ↦₆₄ BitVec.ofNat 64 (mapOf a).cStrbuf) ∗
            zbytes (ConLecheX86.Prove.F9.ClCheck.ELM.lo a) ((mapOf a).stackHi - 8 - W_STACK_LO)) ∗
          (viPre (mapOf a) (Wof a) a.b.size ∗ Cells3 (Wof a) (rest5WJ a) rest5ZJ (rest5AJ (mapOf a) a.b.size))) ∗
        anyHeap ∗ R := by
  have h := fr_pre_split9J a hok R
  have e : Cells3 (Wof a) (rest4WJ a) rest4ZJ (rest4AJ (mapOf a) a.b.size) =
      viPre (mapOf a) (Wof a) a.b.size ∗ Cells3 (Wof a) (rest5WJ a) rest5ZJ (rest5AJ (mapOf a) a.b.size) := by
    rw [take (Wof a) (rest4WJ a) rest4ZJ (rest4AJ (mapOf a) a.b.size) T12, rest4WJ_T12, rest4ZJ_T12,
      rest4AJ_T12, taken4_eq]
    all_goals rfl
  rw [e, frLayoutJ_split] at h
  exact h

end ConLecheX86.Compose.Bridge.FrPreSplit12J

/-! ## The axioms of what this file adds -/
