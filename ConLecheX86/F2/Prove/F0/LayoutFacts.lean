import ConLecheX86.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Store.Link2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (logOf logOf_range getD_replicate' hotLimit hotLimit_lt hot0 hot0_slot hot0_occ
  bv0 bv0_slot at' at'_toNat lgApp lgLam lgPi lgGen lgApp_range lgLam_range lgPi_range lgGen_range)

namespace ConLecheX86.F2.Prove.F0.Layout

/-- The empty store of the second form has no node. -/
theorem node?_empty (cap : Nat) (h : Handle) : (Store.empty2 cap).node? h = none := by
  have hn : (Store.empty2 cap).nodes = ∅ := rfl
  unfold Store.node?
  rw [hn, Std.HashMap.getElem?_empty]
  rfl

theorem nodes_empty (cap : Nat) (h : Handle) : (Store.empty2 cap).nodes[h]? = none := by
  have hn : (Store.empty2 cap).nodes = ∅ := rfl
  rw [hn, Std.HashMap.getElem?_empty]

/-- An empty hot table stands for the empty store (second form). -/
theorem hot0_ok (keyOf : Node → Option (BitVec 64)) (cap : Nat) (base : BitVec 64) (lg : Nat)
    (h2 : 2 ≤ lg) (h56 : lg ≤ 56) : HotOK keyOf (Store.empty2 cap) (hot0 base lg) where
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
    GenOKx (Store.empty2 cap) ⟨base, lg, 0, hotLimit lg, List.replicate (2 ^ lg) 0⟩ where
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

theorem lgX_range (inl : Nat) : C_XMAP_MINLOG ≤ lgX inl ∧ lgX inl ≤ C_XMAP_MAXLOG :=
  logOf_range _ _ _ (by decide) (by decide)

/-- **The views of the empty store hold** (second form; the front starts from `Store.empty2 C_ARENA_WORDS`):
`StoreImgOK2`, `GenOKx`, `PayloadOK2`, `BvarOK` (together `WholeOK2`). -/
theorem empty_ok (W : BitVec 64) (inl : Nat) (hW : W.toNat + W_END ≤ 2 ^ 64) (hal : W.toNat % 8 = 0) :
    StoreImgOK2 (Store.empty2 C_ARENA_WORDS) (img0 W inl) ∧ GenOKx (Store.empty2 C_ARENA_WORDS) (gen0 W inl) ∧
      PayloadOK2 (Store.empty2 C_ARENA_WORDS) (img0 W inl).us ∧
        BvarOK (Store.empty2 C_ARENA_WORDS) (bv0 W) := by
  have hA := lgApp_range inl
  have hL := lgLam_range inl
  have hP := lgPi_range inl
  have hG := lgGen_range inl
  have c1 : 2 ≤ ConLecheX86.Model.Layout.C_TAPP_MINLOG := by decide
  have c2 : 2 ≤ ConLecheX86.Model.Layout.C_TLAM_MINLOG := by decide
  have c3 : 2 ≤ ConLecheX86.Model.Layout.C_TPI_MINLOG := by decide
  have c4 : 2 ≤ ConLecheX86.Model.Layout.C_TGEN_MINLOG := by decide
  have c5 : ConLecheX86.Model.Layout.C_TINT_MAXLOG ≤ 56 := by decide
  have c6 : 3 ≤ ConLecheX86.Model.Layout.C_TGEN_MINLOG := by decide
  have cw1 : 2 ≤ C_ARENA_WORDS := by decide
  have cw2 : C_ARENA_WORDS ≤ 2 ^ 32 := by decide
  have cG : W_TGEN + 8 * 2 ^ ConLecheX86.Model.Layout.C_TINT_MAXLOG ≤ W_END := by decide
  have cG8 : W_TGEN % 8 = 0 := by decide
  have cGE : W_TGEN < W_END := by decide
  have hpos : 0 < 2 ^ ConLecheX86.Model.Layout.C_TINT_MAXLOG := Nat.two_pow_pos _
  have hgp : 2 ^ lgGen inl ≤ 2 ^ ConLecheX86.Model.Layout.C_TINT_MAXLOG := Nat.pow_le_pow_right (by decide) hG.2
  have hgb : (at' W W_TGEN).toNat = W.toNat + W_TGEN := at'_toNat W W_TGEN (by omega)
  have hgal : (at' W W_TGEN).toNat % 8 = 0 := by rw [hgb]; omega
  have hgw : (at' W W_TGEN).toNat + 8 * 2 ^ lgGen inl ≤ 2 ^ 64 := by rw [hgb]; omega
  refine ⟨⟨ConLecheX86.Link.empty2_WF2 cw1 cw2, ⟨?_, ?_, ?_, ?_,
    fun h ent he => by rw [nodes_empty] at he; cases he⟩, rfl, rfl, ?_, ?_, ?_,
    ⟨fun _ _ hv _ _ => absurd hv (by rw [node?_empty]; exact nofun),
      fun _ _ hv _ _ => absurd hv (by rw [node?_empty]; exact nofun)⟩⟩, ?_, ?_, ?_⟩
  · show (List.replicate C_ARENA_WORDS (0 : BitVec 32)).length = C_ARENA_WORDS
    exact List.length_replicate
  · show (List.replicate C_ARENA_WORDS (0 : BitVec 32)).getD 0 0 = 0
    rw [getD_replicate']
    split <;> rfl
  · show (List.replicate C_ARENA_WORDS (0 : BitVec 32)).getD 1 0 = 0
    rw [getD_replicate']
    split <;> rfl
  · intro h ent he
    rw [nodes_empty] at he
    cases he
  · exact ConLecheX86.Hand.Prove.Store.HotNear.HotOKx.of_hotOK
      (hot0_ok _ _ _ _ (by omega) (by omega))
  · exact ConLecheX86.Hand.Prove.Store.HotNear.HotOKx.of_hotOK
      (hot0_ok keyLam _ _ _ (by omega) (by omega))
  · exact ConLecheX86.Hand.Prove.Store.HotNear.HotOKx.of_hotOK
      (hot0_ok keyPi _ _ _ (by omega) (by omega))
  · exact genE_ok _ _ _ (by omega) (by omega) (by omega) hgal hgw
  · refine ⟨fun h v hv _ => ?_, fun h v hv _ => ?_, fun h n hv _ => ?_, fun h v hv => ?_⟩ <;>
      (rw [node?_empty] at hv; cases hv)
  · refine ⟨?_, fun i _ hs => absurd (bv0_slot W i) hs, fun h i hv => ?_⟩
    · show (List.replicate 65536 (0 : BitVec 32)).length = 65536
      exact List.length_replicate
    · rw [node?_empty] at hv; cases hv

variable [XHost]

theorem wr_area {W : BitVec 64} {L : Nat} (hW : WrOK W L) (hL : W_END ≤ L) (o n : Nat)
    (h : o + n ≤ W_END) : WrOK (at' W o) n :=
  hW.sub o n (Nat.le_trans h hL)

theorem wr_tab {W : BitVec 64} {L : Nat} (hW : WrOK W L) (hL : W_END ≤ L) (o k lg mx : Nat) (hlg : lg ≤ mx)
    (h : o + k * 2 ^ mx ≤ W_END) : WrOK (at' W o) (k * 2 ^ lg) := by
  have hp : 2 ^ lg ≤ 2 ^ mx := Nat.pow_le_pow_right (by decide) hlg
  have hk : k * 2 ^ lg ≤ k * 2 ^ mx := Nat.mul_le_mul_left k hp
  exact wr_area hW hL o _ (by omega)

set_option linter.unusedVariables false in
/-- **The access facts of the empty store** (second form: `StoreAcc2`, the arena `4 * C_ARENA_WORDS` bytes;
`GenAcc`, `BvarAcc` kept), from the work region's: every byte lies in `[W', W' + W_END) ⊆ [W', W' + L)`. -/
theorem empty_acc (W : BitVec 64) (inl L : Nat) (hW : WrOK W L) (hL : W_END ≤ L) (hwrap : W.toNat + L ≤ 2 ^ 64) :
    StoreAcc2 (at' W W_ARENA) (at' W W_S) (img0 W inl) ∧ WrOK (gen0 W inl).base (8 * (gen0 W inl).n) ∧
      BvarAcc (bv0 W) := by
  have hlen : (img0 W inl).us.length = C_ARENA_WORDS := List.length_replicate
  refine ⟨⟨wr_area hW hL _ _ (by decide), ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hlen]; exact wr_area hW hL _ _ (by decide)
  · exact wr_tab hW hL W_TAPP 4 _ _ (lgApp_range inl).2 (by decide)
  · exact wr_tab hW hL W_TLAM 4 _ _ (lgLam_range inl).2 (by decide)
  · exact wr_tab hW hL W_TPI 4 _ _ (lgPi_range inl).2 (by decide)
  · exact wr_tab hW hL W_TGEN 8 _ _ (lgGen_range inl).2 (by decide)
  · exact wr_area hW hL W_BVAR _ (by decide)

end ConLecheX86.F2.Prove.F0.Layout
