import ConLecheX86.F2.Compose.Bridge.FrPreVi
import ConLecheX86.F2.Prove.F10.BiInit.Whole
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Prove.F0.LayoutCapM
import ConLecheX86.F2.Prove.F0.LayoutFacts
import ConLecheX86.F2.Prove.F0.LayoutSpec
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F10.FrMainCode
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.ResetIds
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Model
open ConLecheX86.F2.Model.Layout (W_S W_END W_BVAR W_SMALL_MIN)
open ConLecheX86.Prove.F0.Layout (at' bv0)
open_if_ns ConLecheX86.F2.Prove.F0.LayoutMap
open ConLecheX86.Prove.F0.LayoutM (lgGenM lgGenM_range)
open ConLecheX86.F2.Prove.F0.LayoutM (img0M gen0M empty_okM empty_accM)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf mapOf_is mapOf_full)
open ConLecheX86.Compose.Values.PartFrAcc (work_wr)
open ConLecheX86.F2.Prove.F10.BiInit (wholeT)
open ConLecheX86.F2.Compose.Bridge.FrPreVi (wholeT_cells wholeT_acc)

namespace ConLecheX86.F2.Compose.Bridge.FrPreViM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost]

/-- **The table view's image at the entry** over the map: the empty bvar table at `W_BVAR` and the empty T_GEN
at the map's base and log. -/
def viOf (M : LMap) (W : BitVec 64) (inl : Nat) : wholeT.V.Img := (⟨bv0 W, gen0M M W inl⟩ : StoreTImg)

/-- The ghost's `vi` at a call over a map `M` given as a parameter: the work region and the input length of the call. -/
def xviM (M : LMap) (a : CallArgs) : wholeT.V.Img := viOf M (Wof a) a.b.size

/-- The ghost's `vi` at a call, at the call's own map `mapOf a`. -/
def xvi (a : CallArgs) : wholeT.V.Img := xviM (mapOf a) a

theorem viOf_bv (M : LMap) (W : BitVec 64) (inl : Nat) : StoreTImg.bv (viOf M W inl) = bv0 W := rfl
theorem viOf_gen (M : LMap) (W : BitVec 64) (inl : Nat) : StoreTImg.gen (viOf M W inl) = gen0M M W inl := rfl
theorem xviM_eq (M : LMap) (a : CallArgs) : xviM M a = viOf M (Wof a) a.b.size := rfl

/-- **The view holds of the empty store** over the map, at its image and `viOf M` (`empty_okM`). -/
theorem viOf_ok (M : LMap) (hT : M.toLMap.TabLogs) (hc : 2 ≤ M.arenaLimit ∧ M.arenaLimit ≤ 2 ^ 32)
    (W : BitVec 64) (inl : Nat) (hW : W.toNat + M.endB ≤ 2 ^ 64) (hal : W.toNat % 8 = 0)
    (hg : M.tgen % 8 = 0 ∧ M.tgen + 8 * 2 ^ M.tgenMaxLog ≤ M.endB) :
    wholeT.V.ok (Store.empty2 M.arenaLimit) (img0M M W inl) (viOf M W inl) := by
  obtain ⟨_, hg, hp, hb⟩ := empty_okM M hT hc W inl hW hal hg
  exact ⟨hb, hg, hp⟩

/-- **The access facts at the ghost's `vi`** over a map that is the call's (`M.Is L`), from `BootOK` and the
work region's `WrOK`, with no no-wrap premise. -/
theorem xviM_acc {M : LMap} {a : CallArgs} (hb : BootOK a) (hM : M.Is (Lof a)) (hw : WrOK a.work a.wlen)
    (S : BitVec 64) : wholeT.V.acc S (xviM M a) := by
  have hok := hM.ok
  have hT := hM.tabLogs
  have hend := hok.endB_le
  have eTG := hok.tgen_le
  have hL : W_SMALL_MIN ≤ Lof a := Nat.le_trans hM.small_le_endB hend
  rw [xviM_eq, wholeT_acc, viOf_bv, viOf_gen]
  refine ⟨?_, ?_⟩
  · have c1 : W_BVAR + 4 * 65536 ≤ W_SMALL_MIN := by decide
    show WrOK (Wof a + BitVec.ofNat 64 W_BVAR) (4 * 65536)
    exact work_wr hb hw (Nat.le_trans c1 hL)
  · have hlg := (lgGenM_range M.toLMap hT.gen.1 a.b.size).2
    have h2 : (2 : Nat) ^ lgGenM M.toLMap a.b.size ≤ 2 ^ M.tgenMaxLog :=
      Nat.pow_le_pow_right (by decide) hlg
    show WrOK (Wof a + BitVec.ofNat 64 M.tgen) (8 * 2 ^ lgGenM M.toLMap a.b.size)
    exact work_wr hb hw
      (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 h2) _) (Nat.le_trans eTG hend))

/-- **The access facts at the ghost's `vi`** at the call's own map, from `BootOK`, the capped `entry_layout`'s
`ElOK` (`W_SMALL_MIN ≤ L`) and the work region's `WrOK`, with no no-wrap premise. -/
theorem xvi_acc {a : CallArgs} (hb : BootOK a) (hel : ElOK a) (hw : WrOK a.work a.wlen) (S : BitVec 64) :
    wholeT.V.acc S (xvi a) :=
  xviM_acc hb (mapOf_is hel) hw S

end ConLecheX86.F2.Compose.Bridge.FrPreViM
