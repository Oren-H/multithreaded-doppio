import ConLecheX86.Prove.Store.TabsZero
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Store.Core2
import ConLecheX86.F2.Store.Views2

open Kraken.X64

open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.Store (TabsZeroOK2 StoreImg2 GenImg HotImg)
open ConLecheX86.Prove.F0.Layout (at' logOf logOf_range at'_toNat hot0)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F0.LayoutM (img0M gen0M)
open ConLecheX86.Prove.F0.LayoutM (lgAppM lgLamM lgPiM lgGenM)

namespace ConLecheX86.F2.Prove.F0.TabsZeroEntry

/-- **What `TabsZeroOK` asks of the map**: each table's offset 8-aligned, its whole area below `endB`, and its
log's floor at most its ceiling. -/
structure EntryMapZero (M : LMap) : Prop where
  al_app : M.tapp % 8 = 0
  al_lam : M.tlam % 8 = 0
  al_pi : M.tpi % 8 = 0
  al_gen : M.tgen % 8 = 0
  in_app : M.tapp + 4 * 2 ^ M.tappMaxLog ≤ M.endB
  in_lam : M.tlam + 4 * 2 ^ M.tlamMaxLog ≤ M.endB
  in_pi : M.tpi + 4 * 2 ^ M.tpiMaxLog ≤ M.endB
  in_gen : M.tgen + 8 * 2 ^ M.tgenMaxLog ≤ M.endB
  lg_app : C_TAPP_MINLOG ≤ M.tappMaxLog
  lg_lam : C_TLAM_MINLOG ≤ M.tlamMaxLog
  lg_pi : C_TPI_MINLOG ≤ M.tpiMaxLog
  lg_gen : C_TGEN_MINLOG ≤ M.tgenMaxLog

/-- One table: its base is 8-aligned and its `sz` bytes do not wrap, when its whole area `szMax ≥ sz` lies below
`endB`. -/
private theorem tab_geom (W : BitVec 64) (o sz szMax endB : Nat) (hs : sz ≤ szMax) (hpos : 0 < szMax)
    (hin : o + szMax ≤ endB) (hW : W.toNat + endB ≤ 2 ^ 64) (hal : W.toNat % 8 = 0) (ho : o % 8 = 0) :
    (at' W o).toNat % 8 = 0 ∧ (at' W o).toNat + sz ≤ 2 ^ 64 := by
  have hb : (at' W o).toNat = W.toNat + o := at'_toNat W o (by omega)
  rw [hb]
  omega

/-- **`TabsZeroOK` of the entry image**, over any map with `EntryMapZero`, any 8-aligned `W` whose map region
does not wrap, and any input length. -/
theorem tabsZeroOK_entry (M : LMap) (W : BitVec 64) (inl : Nat) (hM : EntryMapZero M)
    (hW : W.toNat + M.endB ≤ 2 ^ 64) (hal : W.toNat % 8 = 0) :
    TabsZeroOK2 (img0M M W inl) (gen0M M W inl) := by
  have rA := logOf_range (C_TAPP_KFP * ConLecheX86.Prove.F0.Layout.xOf inl / 2 ^ C_KFP_SHIFT) C_TAPP_MINLOG
    M.tappMaxLog (by decide) hM.lg_app
  have rL := logOf_range (C_TLAM_KFP * ConLecheX86.Prove.F0.Layout.xOf inl / 2 ^ C_KFP_SHIFT) C_TLAM_MINLOG
    M.tlamMaxLog (by decide) hM.lg_lam
  have rP := logOf_range (C_TPI_KFP * ConLecheX86.Prove.F0.Layout.xOf inl / 2 ^ C_KFP_SHIFT) C_TPI_MINLOG
    M.tpiMaxLog (by decide) hM.lg_pi
  have rG := logOf_range (C_TGEN_KFP * ConLecheX86.Prove.F0.Layout.xOf inl / 2 ^ C_KFP_SHIFT) C_TGEN_MINLOG
    M.tgenMaxLog (by decide) hM.lg_gen
  have eA : C_TAPP_MINLOG = 28 := rfl
  have eL : C_TLAM_MINLOG = 26 := rfl
  have eP : C_TPI_MINLOG = 24 := rfl
  have eG : C_TGEN_MINLOG = 23 := rfl
  have gA := tab_geom W M.tapp (4 * 2 ^ lgAppM M.toLMap inl) (4 * 2 ^ M.tappMaxLog) M.endB
    (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) rA.2)) (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
    hM.in_app hW hal hM.al_app
  have gL := tab_geom W M.tlam (4 * 2 ^ lgLamM M.toLMap inl) (4 * 2 ^ M.tlamMaxLog) M.endB
    (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) rL.2)) (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
    hM.in_lam hW hal hM.al_lam
  have gP := tab_geom W M.tpi (4 * 2 ^ lgPiM M.toLMap inl) (4 * 2 ^ M.tpiMaxLog) M.endB
    (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) rP.2)) (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
    hM.in_pi hW hal hM.al_pi
  have gG := tab_geom W M.tgen (8 * 2 ^ lgGenM M.toLMap inl) (8 * 2 ^ M.tgenMaxLog) M.endB
    (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide) rG.2)) (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
    hM.in_gen hW hal hM.al_gen
  exact
    { lg_app := show 4 ≤ lgAppM M.toLMap inl by have h : C_TAPP_MINLOG ≤ lgAppM M.toLMap inl := rA.1; omega
      lg_lam := show 4 ≤ lgLamM M.toLMap inl by have h : C_TLAM_MINLOG ≤ lgLamM M.toLMap inl := rL.1; omega
      lg_pi := show 4 ≤ lgPiM M.toLMap inl by have h : C_TPI_MINLOG ≤ lgPiM M.toLMap inl := rP.1; omega
      lg_gen := show 3 ≤ lgGenM M.toLMap inl by have h : C_TGEN_MINLOG ≤ lgGenM M.toLMap inl := rG.1; omega
      al_app := gA.1
      al_lam := gL.1
      al_pi := gP.1
      al_gen := gG.1
      wrap_app := gA.2
      wrap_lam := gL.2
      wrap_pi := gP.2
      wrap_gen := gG.2 }

/-- The full map has `EntryMapZero`. -/
theorem entryMapZero_full : EntryMapZero ConLecheX86.F2.Prove.F0.LayoutMap.full :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

/-- The small map has `EntryMapZero` at every `L`: its four tables lie below its arena, which starts its top part. -/
theorem entryMapZero_small (L : Nat) : EntryMapZero (ConLecheX86.F2.Prove.F0.LayoutMap.small L) := by
  have hA : W_TAPP_SM + 4 * 2 ^ C_TAPP_MAXLOG_SM ≤ W_ARENA_SM := by decide
  have hL : W_TLAM_SM + 4 * 2 ^ C_TLAM_MAXLOG_SM ≤ W_ARENA_SM := by decide
  have hP : W_TPI_SM + 4 * 2 ^ C_TPI_MAXLOG_SM ≤ W_ARENA_SM := by decide
  have hG : W_TGEN_SM + 8 * 2 ^ C_TGEN_MAXLOG_SM ≤ W_ARENA_SM := by decide
  exact
    { al_app := show W_TAPP_SM % 8 = 0 by decide
      al_lam := show W_TLAM_SM % 8 = 0 by decide
      al_pi := show W_TPI_SM % 8 = 0 by decide
      al_gen := show W_TGEN_SM % 8 = 0 by decide
      in_app := show W_TAPP_SM + 4 * 2 ^ C_TAPP_MAXLOG_SM ≤
          W_ARENA_SM + 2 ^ EL_UNIT_SHIFT * ConLecheX86.F2.Prove.F0.LayoutMap.smArenaWords L by omega
      in_lam := show W_TLAM_SM + 4 * 2 ^ C_TLAM_MAXLOG_SM ≤
          W_ARENA_SM + 2 ^ EL_UNIT_SHIFT * ConLecheX86.F2.Prove.F0.LayoutMap.smArenaWords L by omega
      in_pi := show W_TPI_SM + 4 * 2 ^ C_TPI_MAXLOG_SM ≤
          W_ARENA_SM + 2 ^ EL_UNIT_SHIFT * ConLecheX86.F2.Prove.F0.LayoutMap.smArenaWords L by omega
      in_gen := show W_TGEN_SM + 8 * 2 ^ C_TGEN_MAXLOG_SM ≤
          W_ARENA_SM + 2 ^ EL_UNIT_SHIFT * ConLecheX86.F2.Prove.F0.LayoutMap.smArenaWords L by omega
      lg_app := show C_TAPP_MINLOG ≤ C_TAPP_MAXLOG_SM by decide
      lg_lam := show C_TLAM_MINLOG ≤ C_TLAM_MAXLOG_SM by decide
      lg_pi := show C_TPI_MINLOG ≤ C_TPI_MAXLOG_SM by decide
      lg_gen := show C_TGEN_MINLOG ≤ C_TGEN_MAXLOG_SM by decide }

/-- The map the layout chooses at `L` has `EntryMapZero`. -/
theorem entryMapZero_ofL (L : Nat) : EntryMapZero (ConLecheX86.F2.Prove.F0.LayoutMap.ofL L) := by
  unfold ConLecheX86.F2.Prove.F0.LayoutMap.ofL
  split
  · exact entryMapZero_full
  · exact entryMapZero_small L

end ConLecheX86.F2.Prove.F0.TabsZeroEntry
