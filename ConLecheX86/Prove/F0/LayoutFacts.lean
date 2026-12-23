import ConLecheX86.Prove.F0.LayoutSpec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Model.Layout

namespace ConLecheX86.Prove.F0.Layout

/-! ## Helpers (pure) -/

/-- The text's clamped log lies in `[mn, mx]` when `1 ≤ mn ≤ mx`. -/
theorem logOf_range (y mn mx : Nat) (h1 : 1 ≤ mn) (h2 : mn ≤ mx) :
    mn ≤ logOf y mn mx ∧ logOf y mn mx ≤ mx := by
  refine ⟨?_, Nat.min_le_right _ _⟩
  unfold logOf
  refine Nat.le_min.mpr ⟨?_, h2⟩
  obtain ⟨k, rfl⟩ : ∃ k, mn = k + 1 := ⟨mn - 1, by omega⟩
  have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hm : 2 ^ (k + 1) ≤ max y (2 ^ (k + 1)) := Nat.le_max_right _ _
  have e : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  have hp : 2 ^ k ≤ max y (2 ^ (k + 1)) - 1 := by omega
  have hne : max y (2 ^ (k + 1)) - 1 ≠ 0 := by omega
  have := (Nat.le_log2 hne).mpr hp
  omega

/-- `getD` of a constant list. -/
theorem getD_replicate' {α : Type} (n i : Nat) (a d : α) :
    (List.replicate n a).getD i d = if i < n then a else d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- The empty store has no node. -/
theorem node?_empty (cap : Nat) (h : Handle) : (Store.empty cap).node? h = none := by
  have hn : (Store.empty cap).nodes = ∅ := rfl
  unfold Store.node?
  rw [hn, Std.HashMap.getElem?_empty]
  rfl

theorem nodes_empty (cap : Nat) (h : Handle) : (Store.empty cap).nodes[h]? = none := by
  have hn : (Store.empty cap).nodes = ∅ := rfl
  rw [hn, Std.HashMap.getElem?_empty]

/-- The load bound lies below the capacity once there are at least 4 slots. -/
theorem hotLimit_lt (lg : Nat) (h : 2 ≤ lg) : hotLimit lg < 2 ^ lg := by
  have h4 : 4 ≤ 2 ^ lg := Nat.pow_le_pow_right (n := 2) (by decide) h
  show 2 ^ lg - 2 ^ lg / 4 < 2 ^ lg
  generalize 2 ^ lg = n at *
  omega

theorem hot0_slot (base : BitVec 64) (lg i : Nat) : (hot0 base lg).slot i = 0 := by
  simp only [HotImg.slot, hot0, getD_replicate']
  split <;> rfl

theorem hot0_occ (base : BitVec 64) (lg : Nat) : (hot0 base lg).occ = 0 := by
  unfold HotImg.occ
  rw [List.filter_eq_nil_iff.mpr (fun i _ => by rw [hot0_slot]; decide)]
  rfl

/-- An empty hot table stands for the empty store. -/
theorem hot0_ok (keyOf : Node → Option (BitVec 64)) (cap : Nat) (base : BitVec 64) (lg : Nat)
    (h2 : 2 ≤ lg) (h56 : lg ≤ 56) : HotOK keyOf (Store.empty cap) (hot0 base lg) where
  lg_pos := show 1 ≤ lg by omega
  lg_le := h56
  len := by simp only [hot0, HotImg.n, List.length_replicate]
  count := (hot0_occ base lg).symm
  limit := Nat.zero_le _
  limit_lt := hotLimit_lt lg h2
  sound := fun i _ hs => absurd (hot0_slot base lg i) hs
  complete := fun h _ _ hv _ => by rw [node?_empty] at hv; cases hv

/-- The empty T_GEN image at `base` with `2^lg` slots. -/
theorem genE_slot (base : BitVec 64) (lg i : Nat) :
    GenImg.slot ⟨base, lg, 0, hotLimit lg, List.replicate (2 ^ lg) 0⟩ i = 0#64 := by
  simp only [GenImg.slot, getD_replicate']
  split <;> rfl

theorem genE_occ (base : BitVec 64) (lg : Nat) :
    GenImg.occ ⟨base, lg, 0, hotLimit lg, List.replicate (2 ^ lg) 0⟩ = 0 := by
  unfold GenImg.occ
  rw [List.filter_eq_nil_iff.mpr (fun i _ => by rw [genE_slot]; decide)]
  rfl

theorem genE_ok (cap : Nat) (base : BitVec 64) (lg : Nat) (h2 : 2 ≤ lg) (h56 : lg ≤ 56) (h3 : 3 ≤ lg)
    (hal : base.toNat % 8 = 0) (hw : base.toNat + 8 * 2 ^ lg ≤ 2 ^ 64) :
    GenOK (Store.empty cap) ⟨base, lg, 0, hotLimit lg, List.replicate (2 ^ lg) 0⟩ where
  lg_pos := show 1 ≤ lg by omega
  lg_le := h56
  len := by simp only [GenImg.n, List.length_replicate]
  count := (genE_occ base lg).symm
  limit := Nat.zero_le _
  limit_lt := hotLimit_lt lg h2
  sound := fun i _ hs => absurd (genE_slot base lg i) hs
  complete := fun h _ hv _ => by rw [node?_empty] at hv; cases hv
  lg_ge3 := h3
  al8 := hal
  nowrap := hw

/-- (No `simp` on `bv0`: core's `List.reduceReplicate` would spell out its 65,536 cells.) -/
theorem bv0_slot (W : BitVec 64) (i : Nat) : (bv0 W).slot i = 0 := by
  show ((List.replicate 65536 (0 : BitVec 32)).getD i 0).toNat = 0
  rw [getD_replicate']
  split <;> rfl

/-- The capacities are in range: `m ∈ [MINLOG, MAXLOG]` for every table. -/
theorem lgApp_range (inl : Nat) : C_TAPP_MINLOG ≤ lgApp inl ∧ lgApp inl ≤ C_TINT_MAXLOG :=
  logOf_range _ _ _ (by decide) (by decide)
theorem lgLam_range (inl : Nat) : C_TLAM_MINLOG ≤ lgLam inl ∧ lgLam inl ≤ C_TINT_MAXLOG :=
  logOf_range _ _ _ (by decide) (by decide)
theorem lgPi_range (inl : Nat) : C_TPI_MINLOG ≤ lgPi inl ∧ lgPi inl ≤ C_TINT_MAXLOG :=
  logOf_range _ _ _ (by decide) (by decide)
theorem lgGen_range (inl : Nat) : C_TGEN_MINLOG ≤ lgGen inl ∧ lgGen inl ≤ C_TINT_MAXLOG :=
  logOf_range _ _ _ (by decide) (by decide)
theorem lgX_range (inl : Nat) : C_XMAP_MINLOG ≤ lgX inl ∧ lgX inl ≤ C_XMAP_MAXLOG :=
  logOf_range _ _ _ (by decide) (by decide)

theorem empty_ok (W : BitVec 64) (inl : Nat) (hW : W.toNat + W_END ≤ 2 ^ 64) (hal : W.toNat % 8 = 0) :
    StoreImgOK (Store.empty C_ARENA_WORDS) (img0 W inl) ∧ GenOK (Store.empty C_ARENA_WORDS) (gen0 W inl) ∧
      PayloadOK (Store.empty C_ARENA_WORDS) (img0 W inl).ws ∧ BvarOK (Store.empty C_ARENA_WORDS) (bv0 W) := by
  have hA := lgApp_range inl
  have hL := lgLam_range inl
  have hP := lgPi_range inl
  have hG := lgGen_range inl
  have c1 : 2 ≤ C_TAPP_MINLOG := by decide
  have c2 : 2 ≤ C_TLAM_MINLOG := by decide
  have c3 : 2 ≤ C_TPI_MINLOG := by decide
  have c4 : 2 ≤ C_TGEN_MINLOG := by decide
  have c5 : C_TINT_MAXLOG ≤ 56 := by decide
  have c6 : 3 ≤ C_TGEN_MINLOG := by decide
  have eG : W_TGEN = 223338299392 := rfl
  have eE : W_END = 283467841536 := rfl
  have eM : C_TINT_MAXLOG = 31 := rfl
  have hgb : (at' W W_TGEN).toNat = W.toNat + W_TGEN := by
    rw [at', BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hgp : 2 ^ lgGen inl ≤ 2 ^ C_TINT_MAXLOG := Nat.pow_le_pow_right (by decide) hG.2
  have hgal : (at' W W_TGEN).toNat % 8 = 0 := by rw [hgb]; omega
  have hgw : (at' W W_TGEN).toNat + 8 * 2 ^ lgGen inl ≤ 2 ^ 64 := by
    rw [hgb]; rw [eM] at hgp; omega
  refine ⟨⟨ConLecheX86.Link.empty_WF (by decide) (by decide), ⟨?_, ?_⟩, rfl, rfl, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · show (List.replicate C_ARENA_WORDS (0 : BitVec 64)).length = C_ARENA_WORDS
    exact List.length_replicate
  · intro h ent he
    rw [nodes_empty] at he
    cases he
  · exact hot0_ok keyApp _ _ _ (by omega) (by omega)
  · exact hot0_ok keyLam _ _ _ (by omega) (by omega)
  · exact hot0_ok keyPi _ _ _ (by omega) (by omega)
  · exact genE_ok _ _ _ (by omega) (by omega) (by omega) hgal hgw
  · refine ⟨fun h v hv _ => ?_, fun h v hv _ => ?_, fun h n hv _ => ?_, fun h v hv => ?_⟩ <;>
      (rw [node?_empty] at hv; cases hv)
  · refine ⟨?_, fun i _ hs => absurd (bv0_slot W i) hs, fun h i hv => ?_⟩
    · show (List.replicate 65536 (0 : BitVec 32)).length = 65536
      exact List.length_replicate
    · rw [node?_empty] at hv; cases hv

variable [XHost]

/-- An area `[o, o + n)` below `W_END` is writable. -/
theorem wr_area {W : BitVec 64} {L : Nat} (hW : WrOK W L) (hL : W_END ≤ L) (o n : Nat)
    (h : o + n ≤ W_END) : WrOK (at' W o) n :=
  hW.sub o n (Nat.le_trans h hL)

/-- A table of `k * 2^lg` bytes at `o`, `lg ≤ mx`, whose largest form lies below `W_END`, is writable. -/
theorem wr_tab {W : BitVec 64} {L : Nat} (hW : WrOK W L) (hL : W_END ≤ L) (o k lg mx : Nat) (hlg : lg ≤ mx)
    (h : o + k * 2 ^ mx ≤ W_END) : WrOK (at' W o) (k * 2 ^ lg) := by
  have hp : 2 ^ lg ≤ 2 ^ mx := Nat.pow_le_pow_right (by decide) hlg
  have hk : k * 2 ^ lg ≤ k * 2 ^ mx := Nat.mul_le_mul_left k hp
  exact wr_area hW hL o _ (by omega)

omit [XHost] in
/-- `W' + c` as a number, when it does not wrap. -/
theorem at'_toNat (W : BitVec 64) (c : Nat) (h : W.toNat + c < 2 ^ 64) : (at' W c).toNat = W.toNat + c := by
  show (W + BitVec.ofNat 64 c).toNat = W.toNat + c
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega), Nat.mod_eq_of_lt h]

omit [XHost] in
/-- `x - 8` as a number, when `8 ≤ x`. -/
theorem sub8_toNat (x : BitVec 64) (h : 8 ≤ x.toNat) : (x - 8#64).toNat = x.toNat - 8 := by
  have := x.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

set_option linter.unusedVariables false in
/-- **The access facts of the empty store**, from the work region's:
every byte of the state block, the arena and the tables lies in `[W', W' + W_END) ⊆ [W', W' + L)`. -/
theorem empty_acc (W : BitVec 64) (inl L : Nat) (hW : WrOK W L) (hL : W_END ≤ L) (hwrap : W.toNat + L ≤ 2 ^ 64) :
    StoreAcc (at' W W_ARENA) (at' W W_S) (img0 W inl) ∧ WrOK (gen0 W inl).base (8 * (gen0 W inl).n) ∧
      BvarAcc (bv0 W) := by
  have hlen : (img0 W inl).ws.length = C_ARENA_WORDS := List.length_replicate
  refine ⟨⟨wr_area hW hL _ _ (by decide), ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hlen]; exact wr_area hW hL _ _ (by decide)
  · exact wr_tab hW hL W_TAPP 4 _ _ (lgApp_range inl).2 (by decide)
  · exact wr_tab hW hL W_TLAM 4 _ _ (lgLam_range inl).2 (by decide)
  · exact wr_tab hW hL W_TPI 4 _ _ (lgPi_range inl).2 (by decide)
  · exact wr_tab hW hL W_TGEN 8 _ _ (lgGen_range inl).2 (by decide)
  · exact wr_area hW hL W_BVAR _ (by decide)

end ConLecheX86.Prove.F0.Layout
