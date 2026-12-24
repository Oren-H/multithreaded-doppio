import ConLecheX86.Prove.F7.Pw164Base
import ConLecheX86.Prove.Env.Base
import X86WP.Heap.Store

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F7.PropPw

namespace ConLecheX86.Prove.F7.Pw164

open ConLecheX86.Prove.F7

variable [XHost] (W : KView)

set_option maxHeartbeats 2000000

/-! ## Small facts: the node's children, a name node, the table's bodies -/

omit [XHost] in
/-- A `proj` node's structure name is a NAME node of the store and its subject is live; both are below it. -/
theorem proj_kids {st : Store} (hwf : st.WF) {h S y : Handle} {i : Nat}
    (hv : st.viewE? h = some (.proj S i y)) : S < h ∧ y < h ∧ IsNameN st S := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)
  have hE' := hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE'
  obtain ⟨nm, ey, hnd, -, rfl⟩ := ConLecheX86.Link.opt2_eq_some.1 hE'
  obtain ⟨nh, eh, hv', hnl, hel, -, -⟩ := ConLecheX86.Link.decodeE_proj_inv hE
  rw [hv] at hv'
  cases hv'
  refine ⟨hnl, hel, ?_⟩
  rcases hvn : st.viewN? S with _ | nv
  · rw [Store.decodeN.eq_def, hvn] at hnd; simp at hnd
  · exact ⟨nv, ConLecheX86.Link.node?_of_viewN hvn⟩

omit [XHost] in
/-- A node's `fits` clause, from `Store.WF`. -/
theorem node_fits' {st : Store} (hwf : st.WF) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    (Node.e v).fits = true := by
  obtain ⟨ent, hent, hev⟩ := node?_eq_some (ConLecheX86.Prove.F5.Spine.node_of_viewE hv)
  have hf := hwf.fits h ent hent
  rw [hev] at hf
  exact hf

omit [XHost] in
/-- **The table holds exactly `numFields` bodies**, so `i < numFields` reads one (the model's `.decline` arm
is not reached): the decode makes them with `Array.ofFn`. -/
theorem bodies_at {ws : List (BitVec 64)} {p : Nat} {c : CInfoH} {i : Nat}
    (hlt : i < (tableAt ws p c).numFields) :
    (tableAt ws p c).bodies[i]? = some (u32At ws (p + 2) i) := by
  simp only [tableAt] at hlt ⊢
  have hs : i < (Array.ofFn (fun j : Fin (fld (ws.getD p 0) 32 32) => u32At ws (p + 2) j.val)).size := by
    simpa using hlt
  rw [Array.getElem?_eq_getElem hs]
  simp

omit [XHost] in
theorem bodies_size {ws : List (BitVec 64)} {p : Nat} {c : CInfoH} :
    (tableAt ws p c).bodies.size = (tableAt ws p c).numFields := by
  simp [tableAt]

omit [XHost] in
/-- One stack word peeled off the top of the area below `r`. -/
theorem peel8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e4 : r.toNat - 8 - lo.toNat = (r - 8#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e4]

/-! ## Reading a word of ENV -/

omit [XHost] in
theorem swFld (v : BitVec 64) (k n : Nat) : (v >>> k).setWidth n = BitVec.ofNat n (fld v k n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    _root_.ConLecheX86.Prove.Store.fld, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_mod]

omit [XHost] in
theorem rdFld {P F : SepProp} {a r : BitVec 64} {ws : List (BitVec 64)} {o j b c : Nat} {w : Width}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hr : r = a + BitVec.ofNat 64 (8 * o)) (hc : c = 8 * j + b)
    (hin : b + w.bytes ≤ 8) (hj : o + j < ws.length) :
    MemRd (Satisfies P) (r + BitVec.ofNat 64 c) w
      (BitVec.ofNat w.bits (fld (ws.getD (o + j) 0#64) (8 * b) w.bits)) := by
  have hm := MemRd.of_words64_word (j := o + j) (o := b) h hin hj
  rw [swFld] at hm
  have e : a + BitVec.ofNat 64 (8 * (o + j)) + BitVec.ofNat 64 b = r + BitVec.ofNat 64 c := by
    rw [hr, hc, Nat.mul_add, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
      BitVec.add_assoc]
  rwa [e] at hm

/-- The access check of such a load. -/
theorem rdokFld {a r : BitVec 64} {N o c n : Nat} (hw : WrOK a N) (hr : r = a + BitVec.ofNat 64 (8 * o))
    (hb : 8 * o + c + n ≤ N) (hN : N < 2 ^ 64) : RdOK (r + BitVec.ofNat 64 c) n := by
  refine RdOK.within_wr hw ?_
  have e : r + BitVec.ofNat 64 c - a = BitVec.ofNat 64 (8 * o + c) := by
    rw [hr, BitVec.ofNat_add]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
  lia

omit [XHost] in
theorem anyHere {X B : SepProp} : X ∗ B ⊢ X ∗ anyHeap := sepConj_mono_right (entails_anyHeap _)

omit [XHost] in
theorem anySkip {A B X : SepProp} (h : B ⊢ X ∗ anyHeap) : A ∗ B ⊢ X ∗ anyHeap := by
  refine SepProp.entails_trans (sepConj_mono_right h) ?_
  rw [← sepConj_assoc, sepConj_comm A X, sepConj_assoc]
  exact anyHere

omit [XHost] in
theorem anyLast {X : SepProp} : X ⊢ X ∗ anyHeap := by
  have h := sepConj_mono_right (P := X) (entails_anyHeap emp)
  rwa [sepConj_emp] at h

omit [XHost] in
theorem anyChain {P Q A : SepProp} (h1 : P ⊢ Q ∗ anyHeap) (h2 : Q ⊢ A ∗ anyHeap) : P ⊢ A ∗ anyHeap := by
  refine SepProp.entails_trans h1 (SepProp.entails_trans (sepConj_mono_left h2) ?_)
  rw [sepConj_assoc]
  exact anyHere

omit [XHost] in
/-- A 32-bit literal written to a 32-bit register, read back as 64 bits. -/
theorem zxOfNat32 {v : Nat} (hv : v < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 v)).toNat = v := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (by lia)]

/-- A load the proof states itself, handed to the stepper as an assumption. -/
theorem wpSRd {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} (hr : MemRd (Satisfies P) a w v)
    (k : MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hr

/-! ## The region -/

end ConLecheX86.Prove.F7.Pw164
