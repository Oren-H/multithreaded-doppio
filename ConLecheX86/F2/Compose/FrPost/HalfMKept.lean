import ConLecheX86.F2.Compose.FrPost.Frame5M
import ConLecheX86.F2.Compose.FrPost.SideShare
import ConLecheX86.F2.Compose.FrPost.HalfZeroM
import ConLecheX86.F2.Prove.View.EntryCellsM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F0.LayoutMapInit
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.Prove.F0.LayoutFactsM
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Compose.FrPost.HalfM
import ConLecheX86.F2.Prove.Kept.SecondUse

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas at')
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F0.LayoutM (lgXM lgPairM lgT1M lgT2M)
open ConLecheX86.Prove.F0.LayoutM (lgSideM)
open ConLecheX86.Compose.Bridge.FrPreSplitM (Cells3)
open ConLecheX86.F2.Prove.View.EntryCellsM (keptWords keptAreas keptEntry keptCells_entry)
open ConLecheX86.F2.Compose.FrPost (SideLay sideWordsT sideZerosT sideAreasT sideAreasT_words)

namespace ConLecheX86.F2.Compose.FrPostM

variable [XHost]

/-! ## Part 1: the frame's layout share, cut into the four parts' inputs -/

def frAreas5K (M : LMap) : List (Nat × Nat × Nat) :=
  [(W_OVL, W_OVL, 16 * C_OVL), (W_OVLMAP, W_OVLMAP, 8 * 2 ^ C_OVLMAP_LOG),
   (W_OVLREC, W_OVLREC, C_OVLREC), (W_PN, W_PN, C_PN),
   (W_RULET, M.rulet, 16 * 2 ^ M.sideMaxLog), (W_LEQV, M.leqv, 16 * 2 ^ M.sideMaxLog),
   (W_WALK, M.walk, C_WALK_KINDS * C_WALK_BYTES),
   (W_PAIR, M.pair, 32 * 2 ^ M.pairMaxLog),
   (W_IB, M.ib, M.cIb), (W_XREC, M.xrec, 2 ^ XR_SHIFT * M.cXrec),
   (W_XMAP, M.xmap, 8 * 2 ^ M.xmapMaxLog), (W_ENV, M.env, M.cEnv)]

def FrLayout5K (M : LMap) (W : BitVec 64) (inl : Nat) : SepProp :=
  Cells3 W (frWords5 M W inl) frZeroWords (frAreas5K M) ∗ SideLay M W inl

def FrF5K (M : LMap) (a : ConLecheX86.Check.CallArgs) : SepProp :=
  FrLayout5K M (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size ∗ ConLecheX86.Compose.FrPost.FrRO a ∗ anyHeap

omit [XHost] in
def keptGroupM (M : LMap) (W : BitVec 64) (inl : Nat) : SepProp :=
  cellsAt W (keptWords M W inl) ∗ cellsAt W (ConLecheX86.Compose.FrPost.keptZeroOffs'.map (·, 0#64)) ∗
    zeroAreas W (keptAreas M) ∗ cellsAt W [(S_T2M_COUNT, 0#64), (S_T1M_COUNT, 0#64), (S_IR_K48, 0#64)] ∗
    zeroAreas W (sideAreasT M inl)

omit [XHost] in
set_option maxRecDepth 100000 in
theorem frLayout5_split (M : LMap) (W : BitVec 64) (inl : Nat) :
    FrLayout5K M W inl =
      ((cellsAt W [(S_OVLREC_TOP, at' W W_OVLREC), (S_OVLREC_BASE, at' W W_OVLREC), (S_OVL_BASE, at' W W_OVL),
          (S_OVLMAP_BASE, at' W W_OVLMAP), (S_ENV_BASE, at' W M.env), (S_ENV_LIMIT, at' W (M.env + M.cEnv)),
          (S_ENV_TOP, at' W (M.env + EL_ENV_FIRST))] ∗ cellsAt W [(S_OVL_N, 0#64)] ∗
        zeroAreas W [(W_OVL, 16 * C_OVL), (W_OVLMAP, 8 * 2 ^ C_OVLMAP_LOG), (W_OVLREC, C_OVLREC),
          (M.env, M.cEnv)]) ∗
      keptGroupM M W inl ∗
      (cellsAt W [(S_IB_BASE, at' W M.ib), (S_IB_TOP, at' W M.ib), (S_IB_LIMIT, at' W (M.ib + M.cIb))] ∗
        zeroAreas W [(M.ib, M.cIb)]) ∗
      (cellsAt W [(S_PN_BASE, at' W W_PN)] ∗ cellsAt W [(S_PN_SLOT, 0#64), (S_PN_SLOT + 8, 0#64)] ∗
        zeroAreas W [(W_PN, C_PN)]) ∗
      cellsAt W [(S_EAGER, 0#64)]) := by
  rw [FrLayout5K, SideLay, keptGroupM, Cells3, frZeroWords_eq,
    show ConLecheX86.Compose.FrPost.keptZeroOffs' =
      [S_IR_TOP, S_IR_K, S_IR_ONE, S_ILIFT_TOP, S_ILIFT_K, S_XMAP_COUNT] from rfl]
  simp only [frWords5, frAreas5K, keptWords, keptAreas, sideWordsT, sideZerosT, sideAreasT,
    ConLecheX86.F2.Prove.F0.LayoutJoinM.sideWords, cellsAt, zeroAreas, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, sepConj_emp, ConLecheX86.Prove.F0.Layout.nb]
  ac_rfl

def keptExtraX (M : LMap) (S : BitVec 64) (l : ConLecheX86.Prove.Kept.LImg) (li : ConLecheX86.Prove.F5.Read.LbvImg) : SepProp :=
  ConLecheX86.Compose.FrPostM.keptEntryExtraM M.toLMap S l li ∗ ConLecheX86.F2.Prove.Kept.SecondX.X2Held S (at' S M.x2) ∅ ∗
    ((S + 56098816#64) ↦₆₄* List.replicate ConLecheX86.Prove.Kept.SPARE_WORDS 0#64)

omit [XHost] in
theorem keptExtraX_of {M : LMap} {L : Nat} (hM : M.Is L) {S : BitVec 64} (hW : S.toNat + M.endB ≤ 2 ^ 64) (l : ConLecheX86.Prove.Kept.LImg)
    (li : ConLecheX86.Prove.F5.Read.LbvImg) :
    ConLecheX86.Compose.FrPostM.keptEntryExtraM M.toLMap S l li ∗ (ConLecheX86.F2.Prove.Kept.SecondX.X2Cells S (ConLecheX86.F2.Prove.Kept.SecondX.x2Entry (at' S M.x2)) ∗
      ((S + 56098816#64) ↦₆₄* List.replicate ConLecheX86.Prove.Kept.SPARE_WORDS 0#64)) ⊢ keptExtraX M S l li := by
  refine sepConj_mono_right (sepConj_mono_left (ConLecheX86.F2.Prove.Kept.SecondX.held_entry ?_))
  have h : M.x2 + ConLecheX86.F2.Prove.Kept.SecondX.x2Bytes < M.endB := hM.x2_lt_endB
  rw [ConLecheX86.Prove.F0.Layout.at'_toNat S M.x2 (by lia)]
  lia

omit [XHost] in
theorem kept_clamps {M : LMap} {L : Nat} (hM : M.Is L) (inl : Nat) :
    lgXM M inl ≤ M.xmapMaxLog ∧ lgPairM M inl ≤ M.pairMaxLog ∧ lgSideM M.toLMap inl ≤ M.sideMaxLog :=
  have h : M.LogsOK := by
    rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
    · exact ConLecheX86.F2.Prove.F0.LayoutMap.full_logsOK
    · exact ConLecheX86.F2.Prove.F0.LayoutMap.small_logsOK L
  ⟨(ConLecheX86.F2.Prove.F0.LayoutM.lgXM_range M h.xmap inl).2,
    (ConLecheX86.F2.Prove.F0.LayoutM.lgPairM_range M h.pair inl).2,
    (ConLecheX86.Prove.F0.LayoutM.lgSideM_range M.toLMap h.side inl).2⟩

omit [XHost] in
theorem kept_entry_cells {M : LMap} {L : Nat} (hM : M.Is L) (S B : BitVec 64) (inl : Nat)
    (bt bf : BitVec 64) (lsp : List (BitVec 64))
    (l : ConLecheX86.Prove.Kept.LImg) (hgen : l.gen = 1)
    (li : ConLecheX86.Prove.F5.Read.LbvImg) (mi : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) :
    keptGroupM M S inl ∗ ConLecheX86.Prove.Store.LitCell S 0#64 ∗
      ConLecheX86.Prove.Nat.Node.BoolCells S bt bf ∗
      ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) lsp ∗
      keptExtraX M S l li ∗ ConLecheX86.F2.Prove.Kept.MemoTable.tblAll S mi ⊢
      ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B
        (keptEntry M S (lgXM M inl) (lgPairM M inl) (lgSideM M.toLMap inl) (lgT1M M inl) (lgT2M M inl)
          bt bf lsp l li mi (ConLecheX86.Hand.Prove.F0.X2Words.xmapWordM M inl)) ∗ anyHeap := by
  obtain ⟨hx, hp, hs⟩ := kept_clamps hM inl
  have h := keptCells_entry M (W := S) (S := S) rfl inl bt bf B lsp l hgen li mi hx hp hs
  rw [ConLecheX86.F2.Compose.FrPost.kept_zero_split] at h
  rw [keptGroupM, sideAreasT_words]
  simp only [keptExtraX, ConLecheX86.Compose.FrPostM.keptEntryExtraM]
  exact entails_trans (Entails.of_eq (by ac_rfl)) h

end ConLecheX86.F2.Compose.FrPostM

/-! ## The axioms of what this file adds -/
