import ConLecheX86.F2.Store.Views2
import ConLecheX86.Prove.F5.Spine
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.Prove.Store.HotLemmas

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

/-- Bring every `0 : BitVec n` (and every other numeral `OfNat.ofNat i : BitVec n`) to the stepper's form
`BitVec.ofNat n i` (`0#32`), in the goal and in every hypothesis; no error when nothing changes. -/
macro "units_norm" : tactic => `(tactic| try simp only [BitVec.ofNat_eq_ofNat] at *)

namespace ConLecheX86.Prove.Store

theorem live_facts2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) :
    fld (hdrAt img.us h) 0 8 = tagOf (.e v) ∧ FieldsOK2 img.us h (.e v) ∧ 2 ≤ h ∧
      h + (Node.e v).units ≤ img.us.length ∧ h < 2 ^ 32 := by
  have hn := ConLecheX86.Prove.F5.Spine.node_of_viewE hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  obtain ⟨hH, hF⟩ := hok.arena.node h ent hent
  have h1 := hok.wf2.span h ent hent
  have h2 := Node.units_pos ent.node
  have h3 := hok.wf2.top_le
  have h4 := hok.wf2.cap_le
  have h5 := hok.arena.len
  rw [hev] at hH hF h2 h1
  refine ⟨hH.tag, hF, h1.1, ?_, ?_⟩ <;> simp only [Handle] at h1 ⊢ <;> omega

/-- The units of a 12-byte node (app, lam, pi). -/
theorem units_small {v : NodeE} (h : (Node.e v).small = true) : (Node.e v).units = 3 := by
  simp only [Node.units, h, ite_true]

/-- The units of every other node: twice its words. -/
theorem units_big {v : NodeE} (h : (Node.e v).small = false) : (Node.e v).units = 2 * (Node.e v).words := by
  simp only [Node.units, h, Bool.false_eq_true, ite_false]

/-! ## A unit read, as the stepper leaves it -/

/-- `movzbl 0(%r15,%rbx,4)` widened to 32 bits: the header's tag field. -/
theorem tag32u (us : List (BitVec 32)) (j : Nat) :
    (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD j 0#32))).toNat = fld (hdrAt us j) 0 8 := by
  simp only [fld, hdrAt, BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one]
  show (us.getD j 0#32).toNat % 2 ^ 8 % 2 ^ 32 = (us.getD j 0#32).toNat % 2 ^ 64 % 2 ^ 8
  have := (us.getD j 0#32).isLt
  omega

theorem tagXu {us : List (BitVec 32)} {j c : Nat} (h : fld (hdrAt us j) 0 8 = c) (hc : c < 256 := by decide) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD j 0#32)) = BitVec.ofNat 32 c := by
  apply BitVec.eq_of_toNat_eq
  rw [tag32u, h, BitVec.toNat_ofNat]
  omega

/-- `movzwl 2(%r15,%rbx,4)`: the header's range field (bits 16..31 of unit `h`). -/
theorem rng32u (us : List (BitVec 32)) (j : Nat) :
    (BitVec.setWidth 32 (BitVec.setWidth 16 (us.getD j 0#32 >>> 16))).toNat = fld (hdrAt us j) 16 16 := by
  simp only [fld, hdrAt, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  show (us.getD j 0#32).toNat / 2 ^ 16 % 2 ^ 16 % 2 ^ 32 = (us.getD j 0#32).toNat % 2 ^ 64 / 2 ^ 16 % 2 ^ 16
  have := (us.getD j 0#32).isLt
  omega

/-- The same field zero-extended to 64 bits (`cmpq %rbp, %rax` after the `movzwl`). -/
theorem rng64u (us : List (BitVec 32)) (j : Nat) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (us.getD j 0#32 >>> 16)))).toNat =
      fld (hdrAt us j) 16 16 := by
  rw [BitVec.toNat_setWidth, rng32u]
  have : fld (hdrAt us j) 16 16 < 2 ^ 16 := by unfold fld; exact Nat.mod_lt _ (by decide)
  omega

/-- A child or a field half read as a unit (`movl c(%r15,%rbx,4), %edx`), zero-extended into the 64-bit register. -/
theorem unit_val {us : List (BitVec 32)} {j a : Nat} (hf : us.getD j 0 = BitVec.ofNat 32 a) (ha : a < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD j 0#32)).toNat = a := by
  rw [BitVec.toNat_setWidth, show (0#32 : BitVec 32) = 0 from rfl, hf, BitVec.toNat_ofNat]
  omega

/-- The same read seen as a Nat, without the widening (the callee's argument `edx`). -/
theorem unit_nat {us : List (BitVec 32)} {j a : Nat} (hf : us.getD j 0 = BitVec.ofNat 32 a) (ha : a < 2 ^ 32) :
    (us.getD j 0#32).toNat = a := by
  rw [show (0#32 : BitVec 32) = 0 from rfl, hf, BitVec.toNat_ofNat]
  omega

/-- The two units of a packed word: `u64At us j = pack a b` puts `a` in unit `j` and `b` in unit `j + 1`. -/
theorem u64At_pack {us : List (BitVec 32)} {j a b : Nat} (h : u64At us j = pack a b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) : us.getD j 0 = BitVec.ofNat 32 a ∧ us.getD (j + 1) 0 = BitVec.ofNat 32 b := by
  have hn := congrArg BitVec.toNat h
  rw [pack_toNat ha hb] at hn
  unfold u64At at hn
  rw [BitVec.toNat_append_eq_mul_add] at hn
  have h0 := (us.getD j 0).isLt
  have h1 := (us.getD (j + 1) 0).isLt
  constructor
  · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
  · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega

/-- A decodable child: a handle in `[2, |us|)`, below `2^32`, whose node ends inside the arena. -/
theorem kid_facts2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    (hd : (st.decodeE h).isSome) : 2 ≤ h ∧ h + 3 ≤ img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := live_of_decodeE hd
  obtain ⟨ent, hent, -⟩ := node?_eq_some hv
  have h1 := hok.wf2.span h ent hent
  have h2 := hok.wf2.top_le
  have h3 := hok.wf2.cap_le
  have h4 := hok.arena.len
  have h5 : 3 ≤ ent.node.units := by
    unfold Node.units; split
    · omega
    · have := two_le_words ent.node; omega
  simp only [Handle] at h1
  omega

end ConLecheX86.Prove.Store
