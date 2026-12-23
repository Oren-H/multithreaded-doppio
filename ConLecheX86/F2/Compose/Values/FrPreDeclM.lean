import ConLecheX86.Prove.F1.DeclView
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Compose.Values.FrPreDecl
import ConLecheX86.F2.Model.Layout
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F9.ClPartsELM

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.F2.Model.Layout (W_SMALL_MIN)
open ConLecheX86.Prove.F0.Layout (at' nb words64_zero)
open ConLecheX86.F2.Prove.F0.LayoutMap
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclsOK DeclAcc)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (zbytes Wof Lof padOf)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is)

namespace ConLecheX86.F2.Compose.Values.FrPreDeclM

def declImg0 (M : LMap) (W : BitVec 64) : DeclImg where
  db := at' W M.decl
  dw := List.replicate (4 * M.cDecl) 0
  n := 0
  cap := M.cDecl
  bb := at' W M.block
  bw := List.replicate M.cBlock 0
  top := 0
  bcap := M.cBlock

theorem declCells_init (M : LMap) (W : BitVec 64) :
    ((W + 1080#64) ↦₆₄ at' W M.decl) ∗ ((W + 1088#64) ↦₆₄ 0#64) ∗ ((W + 1096#64) ↦₆₄ nb M.cDecl) ∗
      ((W + 1112#64) ↦₆₄ at' W M.block) ∗ ((W + 1120#64) ↦₆₄ 0#64) ∗ ((W + 1128#64) ↦₆₄ nb M.cBlock) ∗
      zbytes (at' W M.decl) (32 * M.cDecl) ∗ zbytes (at' W M.block) (8 * M.cBlock) ⊢
    DeclCells W (declImg0 M W) := by
  have e1 : 8 * (4 * M.cDecl) = 32 * M.cDecl := by omega
  simp only [DeclCells, declImg0, zbytes, nb]
  rw [words64_zero, words64_zero, e1]
  exact Entails.of_eq rfl

theorem caps {M : LMap} {L : Nat} (hM : M.Is L) :
    0 < M.cDecl ∧ M.cDecl ≤ 268435456 ∧ 0 < M.cBlock ∧ M.cBlock ≤ 1073741824 := by
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · decide
  · simp only [small]; decide

theorem declsOK_init {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64) : DeclsOK #[] (declImg0 M W) where
  size := rfl
  dlen := List.length_replicate ..
  nle := Nat.zero_le _
  cap58 := by
    show M.cDecl < 2 ^ 58
    exact Nat.lt_of_le_of_lt (caps hM).2.1 (by decide)
  blen := List.length_replicate ..
  tle := Nat.zero_le _
  bcap32 := by
    show M.cBlock ≤ 2 ^ 32
    exact Nat.le_trans (caps hM).2.2.2 (by decide)
  recs := fun k hk => absurd hk (by simp)

theorem decl_in_end {M : LMap} {L : Nat} (hM : M.Is L) : M.decl + 8 * (4 * M.cDecl) ≤ M.endB := by
  have h : M.decl + 32 * M.cDecl ≤ M.endB := hM.ok.inside (M.decl, 32 * M.cDecl)
    (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])
  omega

theorem block_in_end {M : LMap} {L : Nat} (hM : M.Is L) : M.block + 8 * M.cBlock ≤ M.endB :=
  hM.ok.inside (M.block, 8 * M.cBlock)
    (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])

theorem state_in_end {M : LMap} {L : Nat} (hM : M.Is L) : 4096 ≤ M.endB := by
  have h := hM.small_le_endB
  have h0 : 4096 ≤ W_SMALL_MIN := by decide
  omega

theorem decl_lt_end {M : LMap} {L : Nat} (hM : M.Is L) : M.decl + 32 * M.cDecl < M.endB := by
  have hE := hM.small_le_endB
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · decide
  · have h : (small L).decl + 32 * (small L).cDecl < W_SMALL_MIN := by simp only [small]; decide
    omega

theorem block_lt_end {M : LMap} {L : Nat} (hM : M.Is L) : M.block + 8 * M.cBlock < M.endB := by
  have hE := hM.small_le_endB
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · decide
  · have h : (small L).block + 8 * (small L).cBlock < W_SMALL_MIN := by simp only [small]; decide
    omega

theorem declAcc_init [XHost] (a : CallArgs) (hw : WrOK a.work a.wlen) (hok : ElOK a) :
    DeclAcc (Wof a) (declImg0 (mapOf a) (Wof a)) := by
  have hM := mapOf_is hok
  have hle : (padOf a.work).toNat + (mapOf a).endB ≤ a.wlen := by
    have h1 := hM.ok.endB_le
    have h2 := hM.small_le_endB
    have h0 : 0 < W_SMALL_MIN := by decide
    simp only [Lof] at h1; omega
  have hd := decl_in_end hM
  have hb := block_in_end hM
  have hs := state_in_end hM
  unfold DeclAcc
  refine ⟨?_, ?_, ?_⟩
  · rw [ConLecheX86.Compose.Values.FrPreDecl.wof_eq]; exact hw.sub _ 4096 (by omega)
  · have h := hw.sub ((padOf a.work).toNat + (mapOf a).decl) (8 * (4 * (mapOf a).cDecl)) (by omega)
    rw [← ConLecheX86.Compose.Values.FrPreDecl.wof_add] at h
    simpa only [declImg0, List.length_replicate, at'] using h
  · have h := hw.sub ((padOf a.work).toNat + (mapOf a).block) (8 * (mapOf a).cBlock) (by omega)
    rw [← ConLecheX86.Compose.Values.FrPreDecl.wof_add] at h
    simpa only [declImg0, List.length_replicate, at'] using h

/-- An area `[c, c + n)` inside the `M.endB` bytes from `W` does not wrap, when `W`'s region does not. -/
theorem area_noWrap {M : LMap} (W : BitVec 64) (c n : Nat) (hn : 0 < n) (hc : c + n < M.endB)
    (hW : W.toNat + M.endB ≤ 2 ^ 64) : (W + BitVec.ofNat 64 c).toNat + n < 2 ^ 64 := by
  have hc' : c < 2 ^ 64 := by omega
  have hwc : W.toNat + c < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc', Nat.mod_eq_of_lt hwc]
  omega

theorem declImg0_db64 {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64) (hW : W.toNat + M.endB ≤ 2 ^ 64) :
    (declImg0 M W).db.toNat + 32 * (declImg0 M W).cap < 2 ^ 64 := by
  have hp := (caps hM).1
  have h := area_noWrap W M.decl (32 * M.cDecl) (by omega) (decl_lt_end hM) hW
  simpa only [declImg0, at'] using h

theorem declImg0_cap32 {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64) : (declImg0 M W).cap < 2 ^ 32 := by
  show M.cDecl < 2 ^ 32
  exact Nat.lt_of_le_of_lt (caps hM).2.1 (by decide)

theorem declImg0_bb64 {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64) (hW : W.toNat + M.endB ≤ 2 ^ 64) :
    (declImg0 M W).bb.toNat + 8 * (declImg0 M W).bcap < 2 ^ 64 := by
  have hp := (caps hM).2.2.1
  have h := area_noWrap W M.block (8 * M.cBlock) (by omega) (block_lt_end hM) hW
  simpa only [declImg0, at'] using h

end ConLecheX86.F2.Compose.Values.FrPreDeclM

/-! ## The axioms of what this file adds -/
