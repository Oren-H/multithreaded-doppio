import ConLecheX86.F2.Compose.FrPost.CellsM
import ConLecheX86.F2.Compose.FrPost.FrameM
import ConLecheX86.F2.Compose.OuterF11M
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (cellsAt zeroAreas at' words64_zero at'_add)
open ConLecheX86.Prove.Env (EnvImg)
open ConLecheX86.Prove.F11 (IbRoomOK)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full full_is)

namespace ConLecheX86.F2.Compose.FrPost.CellsM

/-- ENV's capacity is a whole number of words in both maps. -/
theorem cEnv_words {M : LMap} {L : Nat} (hM : M.Is L) : 8 * (M.cEnv / 8) = M.cEnv := by
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · have e : (full : LMap).cEnv = 8589934592 := rfl
    rw [e]
  · have e : (ConLecheX86.F2.Prove.F0.LayoutMap.small L).cEnv = 134217728 := rfl
    rw [e]

/-- F11's room in both maps: a non-empty, 8-aligned region at a non-zero offset, strictly below the map's end. -/
theorem ib_facts {M : LMap} {L : Nat} (hM : M.Is L) :
    M.ib % 8 = 0 ∧ M.cIb % 8 = 0 ∧ 0 < M.ib ∧ 0 < M.cIb ∧ M.ib + M.cIb < M.endB := by
  have hs := hM.small_le_endB
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · have e1 : (full : LMap).ib = 33285996544 := rfl
    have e2 : (full : LMap).cIb = 1073741824 := rfl
    have e3 : (full : LMap).endB = 283467841536 := rfl
    rw [e1, e2, e3]
    omega
  · have e1 : (ConLecheX86.F2.Prove.F0.LayoutMap.small L).ib = 1056964608 := rfl
    have e2 : (ConLecheX86.F2.Prove.F0.LayoutMap.small L).cIb = 16777216 := rfl
    have e4 : W_SMALL_MIN = 14159970304 := rfl
    rw [e4] at hs
    rw [e1, e2]
    omega

/-- F11's room is at most `2 ^ 30` bytes in both maps. -/
theorem cIb_le {M : LMap} {L : Nat} (hM : M.Is L) : M.cIb ≤ 2 ^ 30 := by
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · have e : (full : LMap).cIb = 1073741824 := rfl
    rw [e]
    decide
  · have e : (ConLecheX86.F2.Prove.F0.LayoutMap.small L).cIb = 16777216 := rfl
    rw [e]
    decide

/-- The two addresses of F11's room as numbers, when the region from `W` does not wrap. -/
theorem ib_toNat {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64) (hW : W.toNat + M.endB ≤ 2 ^ 64) :
    (at' W M.ib).toNat = W.toNat + M.ib ∧
      (at' W (M.ib + M.cIb)).toNat = W.toNat + M.ib + M.cIb := by
  obtain ⟨-, -, -, -, hlt⟩ := ib_facts hM
  constructor
  · rw [at', BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · rw [at', BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- **The room's invariant and size at the entry, over the map**. -/
theorem ib_entry_room {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64)
    (hW : W.toNat + M.endB ≤ 2 ^ 64) (hal : W.toNat % 8 = 0) :
    IbRoomOK (ibEntryM M W).rb (ibEntryM M W).rt (ibEntryM M W).rl ∧ 0 < (ibEntryM M W).rb.toNat ∧
      (ibEntryM M W).rl.toNat - (ibEntryM M W).rb.toNat = M.cIb := by
  obtain ⟨hib8, hcib8, hib0, hcib0, -⟩ := ib_facts hM
  obtain ⟨hb, hl⟩ := ib_toNat hM W hW
  refine ⟨⟨Nat.le_refl _, ?_, ?_, ?_⟩, ?_, ?_⟩
  · show (at' W M.ib).toNat ≤ (at' W (M.ib + M.cIb)).toNat
    rw [hb, hl]; omega
  · show (at' W M.ib).toNat % 8 = 0
    rw [hb]; omega
  · show (at' W (M.ib + M.cIb)).toNat % 8 = 0
    rw [hl]; omega
  · show 0 < (at' W M.ib).toNat
    rw [hb]; omega
  · show (at' W (M.ib + M.cIb)).toNat - (at' W M.ib).toNat = M.cIb
    rw [hb, hl]; omega

/-- **The memory of F11's part at the entry, over the map**. -/
theorem ib_entry_mem {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64)
    (hW : W.toNat + M.endB ≤ 2 ^ 64) (hal : W.toNat % 8 = 0) :
    (cellsAt W [(S_IB_BASE, at' W M.ib), (S_IB_TOP, at' W M.ib), (S_IB_LIMIT, at' W (M.ib + M.cIb))] ∗
      zeroAreas W [(M.ib, M.cIb)]) ⊢ ConLecheX86.Compose.OuterF11.IbMem W (ibEntryM M W) := by
  obtain ⟨-, -, hsize⟩ := ib_entry_room hM W hW hal
  have hz : zeroAreas W [(M.ib, M.cIb)] ⊢ memRegion (at' W M.ib) M.cIb := by
    have h := pointsToBytes_memRegion (at' W M.ib) (List.replicate M.cIb (0 : BitVec 8))
    rw [List.length_replicate] at h
    simp only [zeroAreas, sepConj_emp]
    exact h
  refine entails_trans (sepConj_mono_right hz) ?_
  simp only [ConLecheX86.Compose.OuterF11.IbMem, ConLecheX86.Prove.F11.IbRoom, ibEntryM, Nat.sub_self,
    memRegion_zero, sepConj_emp]
  simp only [ibEntryM] at hsize
  rw [hsize]
  simp only [cellsAt, sepConj_emp, S_IB_BASE, S_IB_TOP, S_IB_LIMIT]
  xent

/-- **F11's part of the view at the entry, over the map**. -/
theorem ib_entry_cells {L2 : ConLecheX86.Model.Lim2} [XHost] {M : LMap} {L : Nat} (hM : M.Is L) (W B : BitVec 64)
    (σ : ConLecheX86.F2.Prove.F9.IfaceWhole.St L2) (hW : W.toNat + M.endB ≤ 2 ^ 64) (hal : W.toNat % 8 = 0) :
    (cellsAt W [(S_IB_BASE, at' W M.ib), (S_IB_TOP, at' W M.ib), (S_IB_LIMIT, at' W (M.ib + M.cIb))] ∗
      zeroAreas W [(M.ib, M.cIb)]) ⊢ ConLecheX86.F2.Compose.OuterF11M.cells M W B σ (ibEntryM M W) := by
  obtain ⟨hok, hpos, hsize⟩ := ib_entry_room hM W hW hal
  have hmem := ib_entry_mem hM W hW hal
  have hpure : ConLecheX86.F2.Compose.OuterF11M.IbPure M (ibEntryM M W) ∧
      ConLecheX86.F2.Compose.OuterF11M.IbAt M W (ibEntryM M W) :=
    ⟨⟨hok, hpos, hok, hsize⟩, rfl⟩
  refine entails_trans hmem ?_
  simp only [ConLecheX86.F2.Compose.OuterF11M.cells]
  exact pure_intro hpure

/-- **ENV's cells at the entry, over the map**. -/
theorem env_entry_cells_of {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64) (e : EnvImg)
    (heb : e.eb = at' W M.env) (hews : e.ews = List.replicate (M.cEnv / 8) 0) (het : e.et = 1)
    (hob : e.ob = at' W W_OVL) (hows : e.ows = List.replicate (2 * C_OVL) 0) (hn : e.n = 0)
    (hmb : e.mb = at' W W_OVLMAP) (hmws : e.mws = List.replicate (2 ^ C_OVLMAP_LOG) 0)
    (hrb : e.rb = at' W W_OVLREC) (hrws : e.rws = List.replicate (C_OVLREC / 8) 0) (hrt : e.rt = 0) :
    (cellsAt W [(S_OVLREC_TOP, at' W W_OVLREC), (S_OVLREC_BASE, at' W W_OVLREC), (S_OVL_BASE, at' W W_OVL),
        (S_OVLMAP_BASE, at' W W_OVLMAP), (S_ENV_BASE, at' W M.env), (S_ENV_LIMIT, at' W (M.env + M.cEnv)),
        (S_ENV_TOP, at' W (M.env + EL_ENV_FIRST))] ∗ cellsAt W [(S_OVL_N, 0#64)] ∗
      zeroAreas W [(W_OVL, 16 * C_OVL), (W_OVLMAP, 8 * 2 ^ C_OVLMAP_LOG), (W_OVLREC, C_OVLREC),
        (M.env, M.cEnv)]) ⊢
      ((W + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
        ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR W e := by
  have hdiv : 8 * (M.cEnv / 8) = M.cEnv := cEnv_words hM
  have a1 : e.eb + BitVec.ofNat 64 (8 * e.et) = at' W (M.env + EL_ENV_FIRST) := by
    rw [heb, het]
    simp only [Nat.mul_one, at'_add, EL_ENV_FIRST]
  have a2 : e.eb + BitVec.ofNat 64 (8 * e.ews.length) = at' W (M.env + M.cEnv) := by
    rw [heb, hews, List.length_replicate, hdiv, at'_add]
  have a3 : e.rb + BitVec.ofNat 64 (8 * e.rt) = at' W W_OVLREC := by
    rw [hrb, hrt]
    simp only [Nat.mul_zero, BitVec.add_zero]
  have z1 : List.replicate (16 * C_OVL) (0 : BitVec 8) = List.replicate (8 * (2 * C_OVL)) 0 := by
    rw [← Nat.mul_assoc]
  have z2 : List.replicate (C_OVLREC) (0 : BitVec 8) = List.replicate (8 * (C_OVLREC / 8)) 0 := by
    simp only [C_OVLREC]
  have z3 : List.replicate (M.cEnv) (0 : BitVec 8) = List.replicate (8 * (M.cEnv / 8)) 0 := by
    rw [hdiv]
  rw [a1]
  simp only [ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR, a2, a3, cellsAt, zeroAreas, sepConj_emp, z1, z2, z3,
    ← words64_zero]
  simp only [heb, hews, hob, hows, hn, hmb, hmws, hrb, hrws, S_OVLREC_TOP, S_OVLREC_BASE, S_OVL_BASE,
    S_OVLMAP_BASE, S_ENV_BASE, S_ENV_LIMIT, S_ENV_TOP, S_OVL_N]
  xent

theorem env_entry_cells {M : LMap} {L : Nat} (hM : M.Is L) (W : BitVec 64) :
    (cellsAt W [(S_OVLREC_TOP, at' W W_OVLREC), (S_OVLREC_BASE, at' W W_OVLREC), (S_OVL_BASE, at' W W_OVL),
        (S_OVLMAP_BASE, at' W W_OVLMAP), (S_ENV_BASE, at' W M.env), (S_ENV_LIMIT, at' W (M.env + M.cEnv)),
        (S_ENV_TOP, at' W (M.env + EL_ENV_FIRST))] ∗ cellsAt W [(S_OVL_N, 0#64)] ∗
      zeroAreas W [(W_OVL, 16 * C_OVL), (W_OVLMAP, 8 * 2 ^ C_OVLMAP_LOG), (W_OVLREC, C_OVLREC),
        (M.env, M.cEnv)]) ⊢
      ((W + 1256#64) ↦₆₄ ((ConLecheX86.F2.Compose.FrPost.FrameM.envEntryM M W).eb +
          BitVec.ofNat 64 (8 * (ConLecheX86.F2.Compose.FrPost.FrameM.envEntryM M W).et))) ∗
        ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR W (ConLecheX86.F2.Compose.FrPost.FrameM.envEntryM M W) :=
  env_entry_cells_of hM W (ConLecheX86.F2.Compose.FrPost.FrameM.envEntryM M W)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end ConLecheX86.F2.Compose.FrPost.CellsM
