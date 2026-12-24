import ConLecheX86.Prove.Store.Acc
import ConLecheX86.Prove.Store.GenView
import ConLecheX86.M1.Layout
import ConLecheX86.M1.LinkIntern
import X86WP.Mech.Contract
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.F0.LayoutSpec
import ConLecheX86.Prove.F0.LayoutFacts
import ConLecheX86.Prove.F0.LayoutMap
import ConLecheX86.Prove.F0.LayoutSpecM

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout
open ConLecheX86.Prove.F0.LayoutMap

namespace ConLecheX86.Prove.F0.LayoutM

/-! ## The map's region bounds -/

theorem lgAppM_range (M : LMap) (hM : C_TAPP_MINLOG ≤ M.tappMaxLog) (inl : Nat) :
    C_TAPP_MINLOG ≤ lgAppM M inl ∧ lgAppM M inl ≤ M.tappMaxLog :=
  logOf_range _ _ _ (by decide) hM
theorem lgLamM_range (M : LMap) (hM : C_TLAM_MINLOG ≤ M.tlamMaxLog) (inl : Nat) :
    C_TLAM_MINLOG ≤ lgLamM M inl ∧ lgLamM M inl ≤ M.tlamMaxLog :=
  logOf_range _ _ _ (by decide) hM
theorem lgPiM_range (M : LMap) (hM : C_TPI_MINLOG ≤ M.tpiMaxLog) (inl : Nat) :
    C_TPI_MINLOG ≤ lgPiM M inl ∧ lgPiM M inl ≤ M.tpiMaxLog := by
  unfold lgPiM
  split
  · have h := logOf_range (C_TPI_KFP * xOf inl / 2 ^ C_KFP_SHIFT) M.tpiMaxLog M.tpiMaxLog (Nat.le_trans (by decide) hM) (Nat.le_refl _)
    exact ⟨Nat.le_trans hM h.1, h.2⟩
  · exact logOf_range _ _ _ (by decide) hM
theorem lgGenM_range (M : LMap) (hM : C_TGEN_MINLOG ≤ M.tgenMaxLog) (inl : Nat) :
    C_TGEN_MINLOG ≤ lgGenM M inl ∧ lgGenM M inl ≤ M.tgenMaxLog := by
  unfold lgGenM
  split
  · have h := logOf_range (C_TGEN_KFP * xOf inl / 2 ^ C_KFP_SHIFT) M.tgenMaxLog M.tgenMaxLog (Nat.le_trans (by decide) hM) (Nat.le_refl _)
    exact ⟨Nat.le_trans hM h.1, h.2⟩
  · exact logOf_range _ _ _ (by decide) hM
theorem lgSideM_range (M : LMap) (hM : C_SIDE_MINLOG ≤ M.sideMaxLog) (inl : Nat) :
    C_SIDE_MINLOG ≤ lgSideM M inl ∧ lgSideM M inl ≤ M.sideMaxLog :=
  logOf_range _ _ _ (by decide) hM

/-- The intern tables' largest logs, in both maps: at least their MINLOG rows and at most 31. -/
structure _root_.ConLecheX86.Prove.F0.LayoutMap.LMap.TabLogs (M : LMap) : Prop where
  app : C_TAPP_MINLOG ≤ M.tappMaxLog ∧ M.tappMaxLog ≤ C_TINT_MAXLOG
  lam : C_TLAM_MINLOG ≤ M.tlamMaxLog ∧ M.tlamMaxLog ≤ C_TINT_MAXLOG
  pi : C_TPI_MINLOG ≤ M.tpiMaxLog ∧ M.tpiMaxLog ≤ C_TINT_MAXLOG
  gen : C_TGEN_MINLOG ≤ M.tgenMaxLog ∧ M.tgenMaxLog ≤ C_TINT_MAXLOG

/-- The parse's room is a store capacity: `1 ≤ M.arenaLimit ≤ 2^32`. -/
theorem _root_.ConLecheX86.Prove.F0.LayoutMap.LMap.Is.limit_range {M : LMap} {L : Nat} (h : M.Is L) :
    1 ≤ M.arenaLimit ∧ M.arenaLimit ≤ 2 ^ 32 := by
  have hok := h.ok
  have h1 := hok.limit_le
  have h2 := hok.words_le
  rcases h with ⟨rfl, -⟩ | ⟨rfl, hL, -⟩
  · exact ⟨by decide, by decide⟩
  · refine ⟨?_, by simp only [C_ARENA_WORDS] at h1 h2; omega⟩
    show 1 ≤ smArenaLimit L
    simp only [smArenaLimit, smArenaWords, smTopBytes, W_SMALL_MIN, W_ARENA_SM, EL_WORD_SHIFT, C_IDMAP_SM,
      C_HOISTIX_SM, C_ARENA_WORDS] at hL ⊢
    omega

/-! The regions' ends, one lemma each (from `LMap.OK.inside`). -/

section
variable {M : LMap} {L : Nat} (h : M.OK L)
include h

theorem _root_.ConLecheX86.Prove.F0.LayoutMap.LMap.OK.tgen_le : M.tgen + 8 * 2 ^ M.tgenMaxLog ≤ M.endB :=
  h.inside (M.tgen, 8 * 2 ^ M.tgenMaxLog) (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])

end

/-- **T_GEN's area in the map the layout chose**: 8-aligned and inside `[0, endB)` (GenOK's geometry at the entry). -/
theorem _root_.ConLecheX86.Prove.F0.LayoutMap.LMap.Is.tgen_geom {M : LMap} {L : Nat} (h : M.Is L) :
    M.tgen % 8 = 0 ∧ M.tgen + 8 * 2 ^ M.tgenMaxLog ≤ M.endB := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · exact ⟨by decide, by decide⟩
  · have hG : W_TGEN_SM + 8 * 2 ^ C_TGEN_MAXLOG_SM ≤ W_ARENA_SM := by decide
    exact ⟨show W_TGEN_SM % 8 = 0 by decide,
      show W_TGEN_SM + 8 * 2 ^ C_TGEN_MAXLOG_SM ≤ W_ARENA_SM + 8 * smArenaWords L by omega⟩

variable [XHost]

end ConLecheX86.Prove.F0.LayoutM

/-! Axiom prints: bare in this commit; guarded from its build. -/
