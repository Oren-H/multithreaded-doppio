import ConLecheX86.Prove.F11.Leaf.StructDomsCode
import ConLecheX86.Prove.F11.Leaf.StructDomsModel
import ConLecheX86.Prove.F7.Whnf
import ConLecheX86.Prove.F7.KArm
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
  ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Leaf.StructDoms

open ConLecheX86.Prove.F11.Leaf
open ConLecheX86.Prove.F11.Leaf.StructDomsCode (code)
open ConLecheX86.Prove.F7.Whnf (FrameCells FrameS frame_rel t_of_s sub40_toNat area_split40 KRest KCells_eq
  live_facts ret_mem_b)

/-! ## Reading a node: the tag byte and the fvar's type (pure) -/

theorem getD_mem {hs : List Handle} {j : Nat} (hj : j < hs.length) : hs.getD j 0 ∈ hs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact List.getElem_mem hj

theorem getElem?_getD {hs : List Handle} {j : Nat} (hj : j < hs.length) : hs[j]? = some (hs.getD j 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

/-- A u32 entry of a W_IB list, zero-extended (`movl (%rbp,%r13,4), %edi`). -/
theorem u32s_getD_toNat {hs : List Handle} {j : Nat} (hj : j < hs.length) (h32 : hs.getD j 0 < 2 ^ 32) :
    (BitVec.setWidth 64 ((u32s hs).getD j 0#32)).toNat = hs.getD j 0 := by
  have e1 : (u32s hs).getD j 0#32 = BitVec.ofNat 32 (hs.getD j 0) := by
    simp only [u32s, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
      Option.getD_some]
  rw [e1, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32]
  exact Nat.mod_eq_of_lt (Nat.lt_trans h32 (by decide))

theorem zx64_32 (v : BitVec 32) : (BitVec.setWidth 64 v).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth]; have := v.isLt; omega

/-- `walkB`'s membership of the domains: entry `j` of `gs.map (fvarTy st)`. -/
theorem doms_getElem? {st : Store} {gs : List Handle} {j : Nat} (hj : j < gs.length) :
    (gs.map (fvarTy st))[j]? = some (fvarTy st (gs.getD j 0)) := by
  rw [List.getElem?_map, getElem?_getD hj]; rfl

section Proof

variable [XHost] (T : TierI)

end Proof

end ConLecheX86.Prove.F11.Leaf.StructDoms
