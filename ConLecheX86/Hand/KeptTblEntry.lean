import ConLecheX86.Hand.Kept.ImView
import ConLecheX86.F2.Prove.F0.LayoutJoinM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.Hand.Prove.F0.MemoLayout

open Kraken.X64

open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F0.Layout (at' nb)
open ConLecheX86.F2.Prove.Kept.MemoTable (TblImg TblGeom)
open ConLecheX86.Hand.Prove.F0.MemoLayout (lgInstM S_IM_MASK S_IM_MASK2 S_IM_IDX S_IM_IDX2 S_IM_BASE2)

namespace ConLecheX86.Hand.KeptTblEntry

def softMark (M : LMap) (W : BitVec 64) : BitVec 64 := ConLecheX86.F2.Prove.F0.LayoutJoinM.markOf M W

/-- **The kept memo tables' image at the entry** over the map `M`, the state block `W` and input length `inl`: the
first table at the INST area's base, the second right after it, both of `2 ^ lgInstM` zero words, the slot word
zero, the masks and the second base as the entry layout writes them, and the free range's tenants at their
entry image. -/
def tblEntry (M : LMap) (W : BitVec 64) (inl : Nat) : TblImg where
  base := at' W M.inst
  slot := 0#64
  mask := nb (2 ^ lgInstM M inl * 8 - 32)
  ws := List.replicate (2 ^ lgInstM M inl) 0#64
  zmask := nb ((2 ^ lgInstM M inl - 1) * 2 ^ ConLecheX86.F2.Model.Layout.EL_LG_SIDE)
  mask2 := nb (2 ^ lgInstM M inl * 8 - 64)
  base2 := at' W M.inst + nb (2 ^ lgInstM M inl * 8)
  ws2 := List.replicate (2 ^ lgInstM M inl) 0#64
  ws3 := List.replicate ConLecheX86.F2.Prove.Kept.MemoTable.LONG_WORDS 0
  fr := ConLecheX86.F2.Prove.Kept.MemoTable.frEntry (at' W M.pwm) (at' W M.xstk) (at' W (M.xstk + M.cXstk)) (at' W M.ask) (at' W M.pair2)
  num := ConLecheX86.F2.Prove.Walk.Wn.numEntry (softMark M W)

/-- **The tables' place at the entry**: at either map the layout chooses, an 8-aligned state block whose map does not
wrap gives `tblEntry` its place (`EntryNeed.geom`). The INST log is at least `C_SIDE_MINLOG` (10) and at most
`IM_LOG16` and at most the map's largest side log, so both tables fit the INST carve area (they may fill it). -/
theorem tblGeom_entry (M : LMap) (L' : Nat) (hM : M.Is L') (W : BitVec 64) (inl : Nat)
    (hal : W.toNat % 8 = 0) (hW : W.toNat + M.endB ≤ 2 ^ 64) : TblGeom (tblEntry M W inl) := by
  have hfit : M.inst + 16 * 2 ^ M.sideMaxLog ≤ M.endB ∧ M.inst % 8 = 0 ∧
      ConLecheX86.F2.Model.Layout.C_SIDE_MINLOG ≤ M.sideMaxLog := by
    rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
    · exact ⟨by decide, by decide, by decide⟩
    · refine ⟨?_, (by decide : ConLecheX86.F2.Model.Layout.W_INST_SM % 8 = 0),
        (by decide : ConLecheX86.F2.Model.Layout.C_SIDE_MINLOG ≤ ConLecheX86.F2.Model.Layout.C_SIDE_MAXLOG_SM)⟩
      have h : ConLecheX86.F2.Model.Layout.W_INST_SM + 16 * 2 ^ ConLecheX86.F2.Model.Layout.C_SIDE_MAXLOG_SM ≤
          ConLecheX86.F2.Model.Layout.W_ARENA_SM := by decide
      exact Nat.le_trans h (Nat.le_add_right _ _)
  obtain ⟨hf1, hf2, hf3⟩ := hfit
  have hr := ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM_range hf3 inl
  have hmax : lgInstM M inl ≤ M.sideMaxLog :=
    Nat.le_trans (ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM_le_side M inl)
      (ConLecheX86.Hand.Prove.F0.MemoLayout.lgSideM_range hf3 inl).2
  have hwl := W.isLt
  simp only [TblGeom, tblEntry, List.length_replicate]
  generalize lgInstM M inl = k at hr hmax ⊢
  obtain ⟨hk1, hk2⟩ := hr
  have hk10 : 10 ≤ k := hk1
  have hp : 2 ^ k ≤ 2 ^ M.sideMaxLog := Nat.pow_le_pow_right (by decide) hmax
  have hpk : 2 ^ k ≤ 2 ^ ConLecheX86.Hand.Prove.F0.MemoLayout.IM_LOG16 := Nat.pow_le_pow_right (by decide) hk2
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by lia⟩
  have e8 : 2 ^ (j + 3) = 2 ^ j * 2 * 2 * 2 := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
  have hj1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  rw [e8] at hp hpk ⊢
  simp only [at', nb, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, ConLecheX86.F2.Model.Layout.EL_LG_SIDE,
    ConLecheX86.F2.Prove.Kept.MemoTable.keptMemoW, ConLecheX86.F2.Prove.Kept.MemoTable.keptMemoW2,
    ConLecheX86.F2.Prove.Kept.MemoTable.instW, ConLecheX86.F2.Prove.Kept.MemoTable.inst2W,
    ConLecheX86.Hand.Prove.F0.MemoLayout.IM_LOG16, Nat.reducePow]
    at hpk ⊢
  refine ⟨by lia, by lia, by lia, by lia, by lia, by lia, trivial, by lia,
    ⟨2 * 2 ^ j, by lia, by lia⟩, by lia⟩

end ConLecheX86.Hand.KeptTblEntry
