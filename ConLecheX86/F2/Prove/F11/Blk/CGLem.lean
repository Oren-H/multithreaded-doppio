import ConLecheX86.F2.Prove.F11.Blk.CGFacts
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.F2.Prove.F11.Blk.CGCode
import ConLecheX86.F2.Prove.F11.Blk.CGCuts
import ConLecheX86.F2.Prove.F11.Blk.CGModel
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Blk.CGLem

open Kraken.X64
/-! # `ib_ctor_groups`: word-list, stack and bit helpers for pass 2 and the entry -/

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 ibAllocC AllocArgs)
open_if_ns ConLecheX86.Prove.F11.G0
open_if_ns ConLecheX86.F2.Prove.F11.G0

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove.F11.Blk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk

variable {σ : Type} [IndCtx σ]

/-- Pass 2's BLOCK pointer at constructor 0 (`8 + SH_BLOCK + 32 k`). -/
theorem r10_eq (x : CGArgs σ) (hok : CGOK x) :
    x.hdr.getD 5 0#64 + BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 0 0#64)) * 4#64 * 8#64 + 8#64 =
      x.bb + BitVec.ofNat 64 (8 * x.recW 0) := by
  have hb5 : x.hdr.getD 5 0#64 = x.bb + BitVec.ofNat 64 (8 * x.o) := hok.blkA
  have hkv := k_val x
  rw [hb5]
  generalize BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 0 0#64)) = K at hkv
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hkv, ConLecheX86.F2.Prove.F11.Blk.CGArgs.recW]
  omega

/-- The member array and its pad as the `round8 (4 nC)` owned bytes of the post. -/
theorem codes_region (x : CGArgs σ) (hn : round8 (4 * x.nC) < 2 ^ 64) :
    (IbList x.top (cgCodes32 x x.nC) ∗ memRegion (x.top + BitVec.ofNat 64 (4 * x.nC)) (round8 (4 * x.nC) - 4 * x.nC)) ⊢
      memRegion x.top (round8 (4 * x.nC)) := by
  have hl : (cgCodes32 x x.nC).length = x.nC := by simp [cgCodes32]
  have hr : 4 * x.nC ≤ round8 (4 * x.nC) := by simp only [round8]; omega
  rw [show round8 (4 * x.nC) = 4 * x.nC + (round8 (4 * x.nC) - 4 * x.nC) by omega,
    memRegion_split _ _ _ (by omega), Nat.add_sub_cancel_left]
  refine sepConj_mono ?_ (entails_refl _)
  have h := ConLecheX86.Prove.F11.Blk.cg_words32_region x.top (cgCodes32 x x.nC) (by omega)
  rw [hl] at h
  exact h

end ConLecheX86.F2.Prove.F11.Blk
