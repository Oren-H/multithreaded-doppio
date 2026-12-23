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

/-! ## The table logs are in range (`lgApp_range` ..) -/

theorem lgAppM_range (M : LMap) (hM : C_TAPP_MINLOG ≤ M.tappMaxLog) (inl : Nat) :
    C_TAPP_MINLOG ≤ lgAppM M inl ∧ lgAppM M inl ≤ M.tappMaxLog :=
  logOf_range _ _ _ (by decide) hM
theorem lgLamM_range (M : LMap) (hM : C_TLAM_MINLOG ≤ M.tlamMaxLog) (inl : Nat) :
    C_TLAM_MINLOG ≤ lgLamM M inl ∧ lgLamM M inl ≤ M.tlamMaxLog :=
  logOf_range _ _ _ (by decide) hM
theorem lgPiM_range (M : LMap) (hM : C_TPI_MINLOG ≤ M.tpiMaxLog) (inl : Nat) :
    C_TPI_MINLOG ≤ lgPiM M inl ∧ lgPiM M inl ≤ M.tpiMaxLog :=
  logOf_range _ _ _ (by decide) hM
theorem lgGenM_range (M : LMap) (hM : C_TGEN_MINLOG ≤ M.tgenMaxLog) (inl : Nat) :
    C_TGEN_MINLOG ≤ lgGenM M inl ∧ lgGenM M inl ≤ M.tgenMaxLog :=
  logOf_range _ _ _ (by decide) hM
theorem lgPairM_range (M : LMap) (hM : C_PAIR_MINLOG ≤ M.pairMaxLog) (inl : Nat) :
    C_PAIR_MINLOG ≤ lgPairM M inl ∧ lgPairM M inl ≤ M.pairMaxLog :=
  logOf_range _ _ _ (by decide) hM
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

theorem _root_.ConLecheX86.Prove.F0.LayoutMap.LMap.OK.arena_le : M.arena + 8 * M.arenaLimit ≤ M.endB :=
  h.inside (M.arena, 8 * M.arenaLimit) (by simp only [areas, topAreas, List.mem_append, List.mem_cons, true_or, or_true])
theorem _root_.ConLecheX86.Prove.F0.LayoutMap.LMap.OK.tapp_le : M.tapp + 4 * 2 ^ M.tappMaxLog ≤ M.endB :=
  h.inside (M.tapp, 4 * 2 ^ M.tappMaxLog) (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])
theorem _root_.ConLecheX86.Prove.F0.LayoutMap.LMap.OK.tlam_le : M.tlam + 4 * 2 ^ M.tlamMaxLog ≤ M.endB :=
  h.inside (M.tlam, 4 * 2 ^ M.tlamMaxLog) (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])
theorem _root_.ConLecheX86.Prove.F0.LayoutMap.LMap.OK.tpi_le : M.tpi + 4 * 2 ^ M.tpiMaxLog ≤ M.endB :=
  h.inside (M.tpi, 4 * 2 ^ M.tpiMaxLog) (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])
theorem _root_.ConLecheX86.Prove.F0.LayoutMap.LMap.OK.tgen_le : M.tgen + 8 * 2 ^ M.tgenMaxLog ≤ M.endB :=
  h.inside (M.tgen, 8 * 2 ^ M.tgenMaxLog) (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])
theorem _root_.ConLecheX86.Prove.F0.LayoutMap.LMap.OK.stack_le : W_STACK_LO + (M.stackHi - W_STACK_LO) ≤ M.endB :=
  h.inside (W_STACK_LO, M.stackHi - W_STACK_LO) (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])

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

/-- The stack's top over the map, in both maps: 16-aligned, above the slack, below the map's end. -/
structure _root_.ConLecheX86.Prove.F0.LayoutMap.LMap.StackOK (M : LMap) : Prop where
  al : M.stackHi % 16 = 0
  slack : W_STACK_LO + C_STACK_SLACK < M.stackHi
  room : W_STACK_LO + 8 ≤ M.stackHi
  lt_small : M.stackHi < W_SMALL_MIN

omit [XHost] in
theorem _root_.ConLecheX86.Prove.F0.LayoutMap.LMap.Is.stackOK {M : LMap} {L : Nat} (h : M.Is L) : M.StackOK := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [small]; decide)

end ConLecheX86.Prove.F0.LayoutM

/-! Axiom prints: bare in this commit; guarded from its build. -/
