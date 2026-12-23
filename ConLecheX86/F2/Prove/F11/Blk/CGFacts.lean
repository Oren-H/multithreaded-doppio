import ConLecheX86.F2.Prove.F11.Blk.CGCuts
import ConLecheX86.F2.Prove.F11.Blk.CGCode
import ConLecheX86.F2.Prove.F11.Blk.CGModel
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Blk.CGFacts

open Kraken.X64
/-! # `ib_ctor_groups`: small facts the regions share (tags, codes, words) -/

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 (lo32 hi32 IbList)
open_if_ns ConLecheX86.Prove.F11.G0
open_if_ns ConLecheX86.F2.Prove.F11.G0

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove.F11.Blk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk

variable {σ : Type} [IndCtx σ]

/-- The member code through the head: `0` at one member, else the member the head names, `k` for none. -/
theorem code_eq (x : CGArgs σ) (j : Nat) :
    x.code j = if x.k = 1 then 0 else ((cgHeadOf x j).bind (cgMemberIdxP (IndCtx.store x.s) x.names x.lvls)).getD x.k := by
  simp only [ConLecheX86.F2.Prove.F11.Blk.CGArgs.code, cgCode, cgMemberP, cgHeadOf]
  split
  · rfl
  · cases cgStripP (IndCtx.store x.s) (x.nP + (x.ctors.getD j default).2) (x.ctors.getD j default).1.type <;> rfl

/-- The tag byte of a node as the machine reads it. -/
theorem tag8 {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : BitVec.setWidth 8 (us.getD h 0#32) = BitVec.ofNat 8 (tagOf (.e v)) := by
  have h1 : (us.getD h 0#32).toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v) := cgNode_tag har hv
  have h2 : ConLecheX86.Prove.Store.tagOf (.e v) < 256 := by
    cases v <;> simp [ConLecheX86.Prove.Store.tagOf]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  show (us.getD h 0#32).toNat % 256 = _ % 256
  omega

theorem code_of_head (x : CGArgs σ) {j : Nat} (hk1 : x.k ≠ 1) {h : Handle} (hh : cgHeadOf x j = some h) :
    x.code j = (cgMemberIdxP (IndCtx.store x.s) x.names x.lvls h).getD x.k := by
  rw [code_eq, if_neg hk1, hh]; rfl

theorem k_val (x : CGArgs σ) : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 0 0#64))).toNat = x.k := by
  rw [ConLecheX86.Prove.F11.Blk.lo32_nat0, ConLecheX86.F2.Prove.F11.Blk.CGArgs.k, ConLecheX86.Prove.F11.Blk.lo32_eq]

theorem names_getD (x : CGArgs σ) {i : Nat} (hi : i < x.nms.length) : x.names.getD i 0 = (x.nms.getD i 0#32).toNat := by
  simp only [ConLecheX86.F2.Prove.F11.Blk.CGArgs.names, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some, Option.getD_some]

theorem names_length (x : CGArgs σ) : x.names.length = x.nms.length := by simp [ConLecheX86.F2.Prove.F11.Blk.CGArgs.names]

end ConLecheX86.F2.Prove.F11.Blk
