import ConLecheX86.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Model.Layout
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F0.LayoutFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (at' at'_toNat sub8_toNat)
open ConLecheX86.F2.Prove.F0.LayoutMap
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F0.LayoutM (lgAppM lgLamM lgPiM lgGenM)

namespace ConLecheX86.F2.Prove.F0.LayoutM

/-! ## The map's region bounds -/

/-- The intern tables' largest logs, in both maps. -/
theorem _root_.ConLecheX86.F2.Prove.F0.LayoutMap.LMap.Is.tabLogs {M : LMap} {L : Nat} (h : M.Is L) :
    M.toLMap.TabLogs := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [small]; decide)

/-- The parse's room is a store capacity: `1 ≤ M.arenaLimit ≤ 2^32`. -/
theorem _root_.ConLecheX86.F2.Prove.F0.LayoutMap.LMap.Is.limit_range {M : LMap} {L : Nat} (h : M.Is L) :
    1 ≤ M.arenaLimit ∧ M.arenaLimit ≤ 2 ^ 32 := by
  have hok := h.ok
  have h1 := hok.limit_le
  have h2 := hok.words_le
  rcases h with ⟨rfl, -⟩ | ⟨rfl, hL, -⟩
  · exact ⟨by decide, by decide⟩
  · refine ⟨?_, by simp only [C_ARENA_WORDS] at h1 h2; omega⟩
    show 1 ≤ smArenaLimit L
    have := (smTop_fits hL).2
    omega

theorem _root_.ConLecheX86.F2.Prove.F0.LayoutMap.LMap.Is.limit_range2 {M : LMap} {L : Nat} (h : M.Is L) :
    2 ≤ M.arenaLimit ∧ M.arenaLimit ≤ 2 ^ 32 := by
  have hok := h.ok
  have h1 := hok.limit_le
  have h2 := hok.words_le
  rcases h with ⟨rfl, -⟩ | ⟨rfl, hL, -⟩
  · exact ⟨by decide, by decide⟩
  · refine ⟨?_, by simp only [C_ARENA_WORDS] at h1 h2; omega⟩
    show 2 ≤ smArenaLimit L
    have := (smTop_fits hL).2
    omega

/-- XMAP's log over the map lies in `[C_XMAP_MINLOG, M.xmapMaxLog]`. -/
theorem lgXM_range (M : LMap) (hM : C_XMAP_MINLOG ≤ M.xmapMaxLog) (inl : Nat) :
    C_XMAP_MINLOG ≤ lgXM M inl ∧ lgXM M inl ≤ M.xmapMaxLog :=
  ConLecheX86.Prove.F0.Layout.logOf_range _ _ _ (by decide) hM

/-! The regions' ends, one lemma each (from `LMap.OK.inside`). -/

section
variable {M : LMap} {L : Nat} (h : M.OK L)
include h

theorem _root_.ConLecheX86.F2.Prove.F0.LayoutMap.LMap.OK.arena_le :
    M.arena + 2 ^ EL_UNIT_SHIFT * M.arenaLimit ≤ M.endB :=
  h.inside (M.arena, 2 ^ EL_UNIT_SHIFT * M.arenaLimit)
    (by simp only [areas, topAreas, List.mem_append, List.mem_cons, true_or, or_true])
theorem _root_.ConLecheX86.F2.Prove.F0.LayoutMap.LMap.OK.tapp_le : M.tapp + 4 * 2 ^ M.tappMaxLog ≤ M.endB :=
  h.inside (M.tapp, 4 * 2 ^ M.tappMaxLog) (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])
theorem _root_.ConLecheX86.F2.Prove.F0.LayoutMap.LMap.OK.tlam_le : M.tlam + 4 * 2 ^ M.tlamMaxLog ≤ M.endB :=
  h.inside (M.tlam, 4 * 2 ^ M.tlamMaxLog) (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])
theorem _root_.ConLecheX86.F2.Prove.F0.LayoutMap.LMap.OK.tpi_le : M.tpi + 4 * 2 ^ M.tpiMaxLog ≤ M.endB :=
  h.inside (M.tpi, 4 * 2 ^ M.tpiMaxLog) (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])
theorem _root_.ConLecheX86.F2.Prove.F0.LayoutMap.LMap.OK.tgen_le : M.tgen + 8 * 2 ^ M.tgenMaxLog ≤ M.endB :=
  h.inside (M.tgen, 8 * 2 ^ M.tgenMaxLog) (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])
theorem _root_.ConLecheX86.F2.Prove.F0.LayoutMap.LMap.OK.stack_le : W_STACK_LO + (M.stackHi - W_STACK_LO) ≤ M.endB :=
  h.inside (W_STACK_LO, M.stackHi - W_STACK_LO) (by simp only [areas, fixedAreas, List.mem_append, List.mem_cons, true_or, or_true])

end

/-- **T_GEN's area in the map the layout chose**: 8-aligned and inside `[0, endB)`. -/
theorem _root_.ConLecheX86.F2.Prove.F0.LayoutMap.LMap.Is.tgen_geom {M : LMap} {L : Nat} (h : M.Is L) :
    M.tgen % 8 = 0 ∧ M.tgen + 8 * 2 ^ M.tgenMaxLog ≤ M.endB := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · exact ⟨by decide, by decide⟩
  · have hG : W_TGEN_SM + 8 * 2 ^ C_TGEN_MAXLOG_SM ≤ W_ARENA_SM := by decide
    exact ⟨show W_TGEN_SM % 8 = 0 by decide,
      show W_TGEN_SM + 8 * 2 ^ C_TGEN_MAXLOG_SM ≤ W_ARENA_SM + 2 ^ EL_UNIT_SHIFT * smArenaWords L by omega⟩

/-- The empty T_APP image has no handle in any slot. -/
theorem tapp0_slot (base : BitVec 64) (lg i : Nat) :
    (ConLecheX86.F2.Prove.F0.TappLimit.tapp0 base lg).slot i = 0 := by
  simp only [HotImg.slot, ConLecheX86.F2.Prove.F0.TappLimit.tapp0, ConLecheX86.Prove.F0.Layout.getD_replicate']
  split <;> rfl

/-- The empty T_APP image has no occupied slot. -/
theorem tapp0_occ (base : BitVec 64) (lg : Nat) : (ConLecheX86.F2.Prove.F0.TappLimit.tapp0 base lg).occ = 0 := by
  unfold HotImg.occ
  rw [List.filter_eq_nil_iff.mpr (fun i _ => by rw [tapp0_slot]; decide)]
  rfl

/-- An empty T_APP image (limit `tappLimit lg`) stands for the empty store (second form). -/
theorem tapp0_ok (keyOf : Node → Option (BitVec 64)) (cap : Nat) (base : BitVec 64) (lg : Nat)
    (h3 : 3 ≤ lg) (h56 : lg ≤ 56) :
    HotOK keyOf (Store.empty2 cap) (ConLecheX86.F2.Prove.F0.TappLimit.tapp0 base lg) where
  lg_pos := show 1 ≤ lg by omega
  lg_le := h56
  len := by simp only [ConLecheX86.F2.Prove.F0.TappLimit.tapp0, HotImg.n, List.length_replicate]
  count := (tapp0_occ base lg).symm
  limit := Nat.zero_le _
  limit_lt := ConLecheX86.F2.Prove.F0.TappLimit.tappLimit_lt lg h3
  sound := fun i _ hs => absurd (tapp0_slot base lg i) hs
  complete := fun h _ _ hv _ => by rw [ConLecheX86.F2.Prove.F0.Layout.node?_empty] at hv; cases hv

/-- **The views of the empty store hold**, over the map (`empty_ok`; second form, `Store.empty2 M.arenaLimit`). -/
theorem empty_okM (M : LMap) (hT : M.toLMap.TabLogs) (hc : 2 ≤ M.arenaLimit ∧ M.arenaLimit ≤ 2 ^ 32)
    (W : BitVec 64) (inl : Nat) (hW : W.toNat + M.endB ≤ 2 ^ 64) (hal : W.toNat % 8 = 0)
    (hg : M.tgen % 8 = 0 ∧ M.tgen + 8 * 2 ^ M.tgenMaxLog ≤ M.endB) :
    StoreImgOK2 (Store.empty2 M.arenaLimit) (img0M M W inl) ∧ GenOKx (Store.empty2 M.arenaLimit) (gen0M M W inl) ∧
      PayloadOK2 (Store.empty2 M.arenaLimit) (img0M M W inl).us ∧
        BvarOK (Store.empty2 M.arenaLimit) (ConLecheX86.Prove.F0.Layout.bv0 W) := by
  have hA := ConLecheX86.Prove.F0.LayoutM.lgAppM_range M.toLMap hT.app.1 inl
  have hL := ConLecheX86.Prove.F0.LayoutM.lgLamM_range M.toLMap hT.lam.1 inl
  have hP := ConLecheX86.Prove.F0.LayoutM.lgPiM_range M.toLMap hT.pi.1 inl
  have hG := ConLecheX86.Prove.F0.LayoutM.lgGenM_range M.toLMap hT.gen.1 inl
  have hA' := hT.app.2
  have hL' := hT.lam.2
  have hP' := hT.pi.2
  have hG' := hT.gen.2
  have c1 : 2 ≤ ConLecheX86.Model.Layout.C_TAPP_MINLOG := by decide
  have c2 : 2 ≤ ConLecheX86.Model.Layout.C_TLAM_MINLOG := by decide
  have c3 : 2 ≤ ConLecheX86.Model.Layout.C_TPI_MINLOG := by decide
  have c4 : 2 ≤ ConLecheX86.Model.Layout.C_TGEN_MINLOG := by decide
  have c5 : ConLecheX86.Model.Layout.C_TINT_MAXLOG ≤ 56 := by decide
  have c6 : 3 ≤ ConLecheX86.Model.Layout.C_TGEN_MINLOG := by decide
  have c7 : 3 ≤ ConLecheX86.Model.Layout.C_TAPP_MINLOG := by decide
  have hgp : 2 ^ lgGenM M.toLMap inl ≤ 2 ^ M.tgenMaxLog := Nat.pow_le_pow_right (by decide) hG.2
  have hpos : 0 < 2 ^ M.tgenMaxLog := Nat.two_pow_pos _
  have hgb : (at' W M.tgen).toNat = W.toNat + M.tgen := at'_toNat W M.tgen (by omega)
  have hgal : (at' W M.tgen).toNat % 8 = 0 := by rw [hgb]; omega
  have hgw : (at' W M.tgen).toNat + 8 * 2 ^ lgGenM M.toLMap inl ≤ 2 ^ 64 := by rw [hgb]; omega
  refine ⟨⟨ConLecheX86.Link.empty2_WF2 hc.1 hc.2, ⟨?_, ?_, ?_, ?_,
    fun h ent he => by rw [ConLecheX86.F2.Prove.F0.Layout.nodes_empty] at he; cases he⟩, rfl, rfl, ?_, ?_, ?_,
    ⟨fun _ _ hv _ _ => absurd hv (by rw [ConLecheX86.F2.Prove.F0.Layout.node?_empty]; exact nofun),
      fun _ _ hv _ _ => absurd hv (by rw [ConLecheX86.F2.Prove.F0.Layout.node?_empty]; exact nofun)⟩⟩, ?_, ?_, ?_⟩
  · show (List.replicate M.arenaLimit (0 : BitVec 32)).length = M.arenaLimit
    exact List.length_replicate
  · show (List.replicate M.arenaLimit (0 : BitVec 32)).getD 0 0 = 0
    rw [ConLecheX86.Prove.F0.Layout.getD_replicate']
    split <;> rfl
  · show (List.replicate M.arenaLimit (0 : BitVec 32)).getD 1 0 = 0
    rw [ConLecheX86.Prove.F0.Layout.getD_replicate']
    split <;> rfl
  · intro h ent he
    rw [ConLecheX86.F2.Prove.F0.Layout.nodes_empty] at he
    cases he
  · exact ConLecheX86.Hand.Prove.Store.HotNear.HotOKx.of_hotOK
      (tapp0_ok _ _ _ _ (by omega) (by omega))
  · exact ConLecheX86.Hand.Prove.Store.HotNear.HotOKx.of_hotOK
      (ConLecheX86.F2.Prove.F0.Layout.hot0_ok keyLam _ _ _ (by omega) (by omega))
  · exact ConLecheX86.Hand.Prove.Store.HotNear.HotOKx.of_hotOK
      (ConLecheX86.F2.Prove.F0.Layout.hot0_ok keyPi _ _ _ (by omega) (by omega))
  · exact ConLecheX86.F2.Prove.F0.Layout.genE_ok _ _ _ (by omega) (by omega) (by omega) hgal hgw
  · refine ⟨fun h v hv _ => ?_, fun h v hv _ => ?_, fun h n hv _ => ?_, fun h v hv => ?_⟩ <;>
      (rw [ConLecheX86.F2.Prove.F0.Layout.node?_empty] at hv; cases hv)
  · refine ⟨?_, fun i _ hs => absurd (ConLecheX86.Prove.F0.Layout.bv0_slot W i) hs, fun h i hv => ?_⟩
    · show (List.replicate 65536 (0 : BitVec 32)).length = 65536
      exact List.length_replicate
    · rw [ConLecheX86.F2.Prove.F0.Layout.node?_empty] at hv; cases hv

variable [XHost]

/-- An area `[o, o + n)` below the map's end is writable (`wr_area`). -/
theorem wr_areaM {M : LMap} {W : BitVec 64} {L : Nat} (hW : WrOK W L) (hM : M.Is L) (o n : Nat)
    (h : o + n ≤ M.endB) : WrOK (at' W o) n :=
  hW.sub o n (Nat.le_trans h hM.ok.endB_le)

/-- A table of `k * 2^lg` bytes at `o`, `lg ≤ mx`, whose largest form lies below the map's end (`wr_tab`). -/
theorem wr_tabM {M : LMap} {W : BitVec 64} {L : Nat} (hW : WrOK W L) (hM : M.Is L) (o k lg mx : Nat)
    (hlg : lg ≤ mx) (h : o + k * 2 ^ mx ≤ M.endB) : WrOK (at' W o) (k * 2 ^ lg) := by
  have hp : 2 ^ lg ≤ 2 ^ mx := Nat.pow_le_pow_right (by decide) hlg
  have hk : k * 2 ^ lg ≤ k * 2 ^ mx := Nat.mul_le_mul_left k hp
  exact wr_areaM hW hM o _ (by omega)

set_option linter.unusedVariables false in
/-- **The access facts of the empty store**, over the map (`empty_acc`; second form `StoreAcc2`: the arena
`4 * M.arenaLimit` bytes = `2 ^ EL_UNIT_SHIFT * M.arenaLimit`, `LMap.OK.arena_le`). -/
theorem empty_accM (M : LMap) (W : BitVec 64) (inl L : Nat) (hW : WrOK W L) (hM : M.Is L)
    (hwrap : W.toNat + L ≤ 2 ^ 64) :
    StoreAcc2 (at' W M.arena) (at' W W_S) (img0M M W inl) ∧ WrOK (gen0M M W inl).base (8 * (gen0M M W inl).n) ∧
      BvarAcc (ConLecheX86.Prove.F0.Layout.bv0 W) := by
  have hok := hM.ok
  have hT := hM.tabLogs
  have hlo := hM.small_le_endB
  have hlen : (img0M M W inl).us.length = M.arenaLimit := List.length_replicate
  have eA := hok.arena_le
  have eU : 2 ^ EL_UNIT_SHIFT = 4 := by decide
  rw [eU] at eA
  have eTA := hok.tapp_le
  have eTL := hok.tlam_le
  have eTP := hok.tpi_le
  have eTG := hok.tgen_le
  have c0 : W_S + 4096 ≤ W_SMALL_MIN := by decide
  have c1 : W_BVAR + 4 * 65536 ≤ W_SMALL_MIN := by decide
  refine ⟨⟨wr_areaM hW hM W_S 4096 (Nat.le_trans c0 hlo), ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hlen]; exact wr_areaM hW hM _ _ eA
  · exact wr_tabM hW hM M.tapp 4 _ _ (ConLecheX86.Prove.F0.LayoutM.lgAppM_range M.toLMap hT.app.1 inl).2 eTA
  · exact wr_tabM hW hM M.tlam 4 _ _ (ConLecheX86.Prove.F0.LayoutM.lgLamM_range M.toLMap hT.lam.1 inl).2 eTL
  · exact wr_tabM hW hM M.tpi 4 _ _ (ConLecheX86.Prove.F0.LayoutM.lgPiM_range M.toLMap hT.pi.1 inl).2 eTP
  · exact wr_tabM hW hM M.tgen 8 _ _ (ConLecheX86.Prove.F0.LayoutM.lgGenM_range M.toLMap hT.gen.1 inl).2 eTG
  · exact wr_areaM hW hM W_BVAR (4 * 65536) (Nat.le_trans c1 hlo)

/-- The stack's top over the map, in both maps: 16-aligned, above the slack, below the map's end. -/
structure _root_.ConLecheX86.F2.Prove.F0.LayoutMap.LMap.StackOK (M : LMap) : Prop where
  al : M.stackHi % 16 = 0
  slack : W_STACK_LO + C_STACK_SLACK < M.stackHi
  room : W_STACK_LO + 8 ≤ M.stackHi
  lt_small : M.stackHi < W_SMALL_MIN

omit [XHost] in
theorem _root_.ConLecheX86.F2.Prove.F0.LayoutMap.LMap.Is.stackOK {M : LMap} {L : Nat} (h : M.Is L) :
    M.StackOK := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [small]; decide)

end ConLecheX86.F2.Prove.F0.LayoutM
