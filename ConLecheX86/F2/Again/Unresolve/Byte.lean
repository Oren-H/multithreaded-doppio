import ConLecheX86.F2.Compose.FrPost.FrontMarked
import ConLecheX86.F2.Store.FvrFacts2
import ConLecheX86.FlushCone.Cap16.TopValueInv
import ConLecheX86.F2.Store.WordsAt2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.F2.Compose.FrPost.FrontMarked

namespace ConLecheX86.F2.Again.Unresolve

/-- Byte 1 of a unit. -/
def b1 (w : BitVec 32) : Nat := w.toNat / 256 % 256
/-- The four flags of byte 1: bits 8 to 11 of the unit. -/
def fl (w : BitVec 32) : Nat := w.toNat / 256 % 16
/-- The height class: bits 12 to 15 of the unit. -/
def cl (w : BitVec 32) : Nat := w.toNat / 4096 % 16

theorem b1_eq (w : BitVec 32) : b1 w = 16 * cl w + fl w := by unfold b1 fl cl; omega
theorem fl_lt (w : BitVec 32) : fl w < 16 := by unfold fl; omega
theorem cl_lt (w : BitVec 32) : cl w < 16 := by unfold cl; omega

/-! ## The flags as four statements -/

/-- The four bits of `p` say `a`, `b`, `c`, `d`. -/
def Fl (p : Nat) (a b c d : Prop) : Prop := (p % 2 = 1 ↔ a) ∧ (p / 2 % 2 = 1 ↔ b) ∧ (p / 4 % 2 = 1 ↔ c) ∧ (p / 8 % 2 = 1 ↔ d)

theorem Fl.congr {p : Nat} {a b c d a' b' c' d' : Prop} (h : Fl p a b c d) (ha : a ↔ a') (hb : b ↔ b') (hc : c ↔ c') (hd : d ↔ d') : Fl p a' b' c' d' :=
  ⟨h.1.trans ha, h.2.1.trans hb, h.2.2.1.trans hc, h.2.2.2.trans hd⟩

/-- Two numbers below 16 with the same four statements are equal. -/
theorem Fl.uniq {p q : Nat} {a b c d : Prop} (hp : p < 16) (hq : q < 16) (h : Fl p a b c d) (h' : Fl q a b c d) : p = q := by
  have e0 := h.1.trans h'.1.symm
  have e1 := h.2.1.trans h'.2.1.symm
  have e2 := h.2.2.1.trans h'.2.2.1.symm
  have e3 := h.2.2.2.trans h'.2.2.2.symm
  omega

set_option maxRecDepth 100000 in
theorem or_bits : ∀ p, p < 16 → ∀ q, q < 16 → (p ||| q) < 16 ∧ ((p ||| q) % 2 = 1 ↔ (p % 2 = 1 ∨ q % 2 = 1)) ∧ ((p ||| q) / 2 % 2 = 1 ↔ (p / 2 % 2 = 1 ∨ q / 2 % 2 = 1)) ∧
    ((p ||| q) / 4 % 2 = 1 ↔ (p / 4 % 2 = 1 ∨ q / 4 % 2 = 1)) ∧ ((p ||| q) / 8 % 2 = 1 ↔ (p / 8 % 2 = 1 ∨ q / 8 % 2 = 1)) := by decide

/-- The flags of an `or`. -/
theorem Fl.or {p q : Nat} {a b c d a' b' c' d' : Prop} (hp : p < 16) (hq : q < 16) (h : Fl p a b c d) (h' : Fl q a' b' c' d') :
    Fl (p ||| q) (a ∨ a') (b ∨ b') (c ∨ c') (d ∨ d') := by
  obtain ⟨-, h0, h1, h2, h3⟩ := or_bits p hp q hq
  exact ⟨h0.trans (or_congr h.1 h'.1), h1.trans (or_congr h.2.1 h'.2.1), h2.trans (or_congr h.2.2.1 h'.2.2.1), h3.trans (or_congr h.2.2.2 h'.2.2.2)⟩

/-! ## A header behind the reading -/

theorem fld_unit (us : List (BitVec 32)) (j lo n : Nat) : fld (hdrAt us j) lo n = (us.getD j 0).toNat / 2 ^ lo % 2 ^ n := by
  unfold fld; rw [toNat_hdrAtU us j]

theorem cl_unit (us : List (BitVec 32)) (j : Nat) : cl (us.getD j 0) = cls us j := (cls_unit us j).symm

/-- **The four flags of a node's header** (`HdrOK`, bit 11 by its own name). -/
theorem unit_fl {st : Store} {us : List (BitVec 32)} (hA : ArenaOK2 st us) {h : Handle} {e : Entry} (he : st.nodes[h]? = some e) :
    Fl (fl (us.getD h 0)) (e.hdr.fv = true) (e.hdr.lp = true) (st.resBit h = false) (bit11 us h = true) := by
  have hH := (hA.node h e he).1
  have h0 := hH.fv
  have h1 := hH.lp
  have h2 := hH.nres
  rw [fld_unit] at h0 h1 h2
  have hb : bit11 us h = true ↔ (us.getD h 0).toNat / 2 ^ 11 % 2 ^ 1 = 1 := by unfold bit11; rw [decide_eq_true_iff, fld_unit]
  generalize (us.getD h 0) = w at *
  unfold fl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h0]; omega
  · rw [← h1]; omega
  · rw [← h2]; omega
  · rw [hb]; omega

/-- **The four flags of a child's header**, with the header that the parent's maker reads (`hdrD`). -/
theorem kid_fl {st : Store} {us : List (BitVec 32)} (hA : ArenaOK2 st us) {c : Handle} (hc : (st.nodes[c]?).isSome = true) :
    Fl (fl (us.getD c 0)) ((st.hdrD c).fv = true) ((st.hdrD c).lp = true) (st.resBit c = false) (bit11 us c = true) := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hc
  have : st.hdrD c = e.hdr := by unfold hdrD hdr?; rw [he]; rfl
  rw [this]; exact unit_fl hA he

theorem fl4 : Fl 4 False False True False := by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

set_option maxRecDepth 100000 in
/-- Two bits taken out of the middle. -/
theorem mid_bits : ∀ q, q < 16 → (q / 2 % 4) % 2 = q / 2 % 2 ∧ (q / 2 % 4) / 2 = q / 4 % 2 := by decide

section Node
variable {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (hA : ArenaOK2 st us) (hM : FrontMarks st)
include hwf hA hM

/-- What is known of the header of the node `v` at `a`: its flags by its children's, bit 11 and the class by their clauses. -/
theorem node_fl {a : Handle} {v : Node} (hv : st.node? a = some v) :
    Fl (fl (us.getD a 0)) ((hdrOf st v).fv = true) ((hdrOf st v).lp = true) (freshBit st.resBit v = false) (bit11 us a = true) ∧
      Bit11W (hdrAt us a) us v ∧ ClsW (hdrAt us a) us v ∧ ∀ c ∈ v.kids, (st.nodes[c]?).isSome = true := by
  obtain ⟨e, he, rfl⟩ := node?_eq_some hv
  have h1 := unit_fl hA he
  rw [hwf.hdr a e he, hM.bit hv] at h1
  exact ⟨h1, (hA.fvr a e he).bit, (hA.fvr a e he).cls, ConLecheX86.Prove.Cap16.TopValue.kids_some hv (hwf.decodes a e he)⟩

/-- **An application, a lambda, an arrow**: the flags of both children together, one class above the higher child. -/
theorem byte_two {a f b : Handle} {v : Node} (hv : st.node? a = some v) (hk : v = .e (.app f b) ∨ v = .e (.lam f b) ∨ v = .e (.forallE f b)) :
    b1 (us.getD a 0) = 16 * min 15 (max (cl (us.getD f 0)) (cl (us.getD b 0)) + 1) + (fl (us.getD f 0) ||| fl (us.getD b 0)) := by
  obtain ⟨hF, hB, hC, hK⟩ := node_fl hwf hA hM hv
  have kf := kid_fl hA (hK f (by rcases hk with rfl | rfl | rfl <;> simp [Node.kids]))
  have kb := kid_fl hA (hK b (by rcases hk with rfl | rfl | rfl <;> simp [Node.kids]))
  have hor := Fl.or (fl_lt _) (fl_lt _) kf kb
  have hlt := (or_bits _ (fl_lt (us.getD f 0)) _ (fl_lt (us.getD b 0))).1
  have hfl : fl (us.getD a 0) = (fl (us.getD f 0) ||| fl (us.getD b 0)) := by
    refine Fl.uniq (fl_lt _) hlt hF (hor.congr ?_ ?_ ?_ ?_)
    · rcases hk with rfl | rfl | rfl <;> simp [hdrOf]
    · rcases hk with rfl | rfl | rfl <;> simp [hdrOf]
    · rcases hk with rfl | rfl | rfl <;> simp only [freshBit] <;> cases st.resBit f <;> cases st.resBit b <;> simp
    · have : bit11 us a = (bit11 us f || bit11 us b) := by rcases hk with rfl | rfl | rfl <;> exact hB
      rw [this]; simp
  have hcl : cl (us.getD a 0) = min 15 (max (cl (us.getD f 0)) (cl (us.getD b 0)) + 1) := by
    simp only [cl_unit]
    rcases hk with rfl | rfl | rfl <;> exact hC
  rw [b1_eq, hfl, hcl]

/-- **A let**: the flags of its three children together, two classes above the highest. -/
theorem byte_let {a t w b : Handle} (hv : st.node? a = some (.e (.letE t w b))) :
    b1 (us.getD a 0) = 16 * min 15 (max (max (cl (us.getD t 0)) (cl (us.getD w 0))) (cl (us.getD b 0)) + 2) +
      ((fl (us.getD t 0) ||| fl (us.getD w 0)) ||| fl (us.getD b 0)) := by
  obtain ⟨hF, hB, hC, hK⟩ := node_fl hwf hA hM hv
  have kt := kid_fl hA (hK t (by simp [Node.kids]))
  have kw := kid_fl hA (hK w (by simp [Node.kids]))
  have kb := kid_fl hA (hK b (by simp [Node.kids]))
  have hlt := (or_bits _ (fl_lt (us.getD t 0)) _ (fl_lt (us.getD w 0))).1
  have hor := Fl.or hlt (fl_lt _) (Fl.or (fl_lt _) (fl_lt _) kt kw) kb
  have hlt' := (or_bits _ hlt _ (fl_lt (us.getD b 0))).1
  have hfl : fl (us.getD a 0) = ((fl (us.getD t 0) ||| fl (us.getD w 0)) ||| fl (us.getD b 0)) := by
    refine Fl.uniq (fl_lt _) hlt' hF (hor.congr ?_ ?_ ?_ ?_)
    · simp [hdrOf]
    · simp [hdrOf]
    · simp only [freshBit]; cases st.resBit t <;> cases st.resBit w <;> cases st.resBit b <;> simp
    · have : bit11 us a = (bit11 us t || bit11 us w || bit11 us b) := hB
      rw [this]; simp
  have hcl : cl (us.getD a 0) = min 15 (max (max (cl (us.getD t 0)) (cl (us.getD w 0))) (cl (us.getD b 0)) + 2) := by
    simp only [cl_unit]; exact hC
  rw [b1_eq, hfl, hcl]

/-- **A projection**: its structure's flags and "not resolved", one class above. -/
theorem byte_proj {a sn i e : Handle} (hv : st.node? a = some (.e (.proj sn i e))) :
    b1 (us.getD a 0) = 16 * min 15 (cl (us.getD e 0) + 1) + (fl (us.getD e 0) ||| 4) := by
  obtain ⟨hF, hB, hC, hK⟩ := node_fl hwf hA hM hv
  have ke := kid_fl hA (hK e (by simp [Node.kids]))
  have hor := Fl.or (fl_lt _) (by decide : (4 : Nat) < 16) ke fl4
  have hlt := (or_bits _ (fl_lt (us.getD e 0)) 4 (by decide)).1
  have hfl : fl (us.getD a 0) = (fl (us.getD e 0) ||| 4) := by
    refine Fl.uniq (fl_lt _) hlt hF (hor.congr ?_ ?_ ?_ ?_)
    · simp [hdrOf]
    · simp [hdrOf]
    · simp [freshBit]
    · have : bit11 us a = bit11 us e := hB
      rw [this]; simp
  have hcl : cl (us.getD a 0) = min 15 (cl (us.getD e 0) + 1) := by simp only [cl_unit]; exact hC
  rw [b1_eq, hfl, hcl]

/-- **A free variable**: a free variable inside, two flags of its type, bit 11 for a number from 8 on; class 1. -/
theorem byte_fvar {a i ty : Handle} (hv : st.node? a = some (.e (.fvar i ty))) :
    b1 (us.getD a 0) = 16 + (1 + 2 * (fl (us.getD ty 0) / 2 % 4) + if 8 ≤ i then 8 else 0) := by
  obtain ⟨hF, hB, hC, hK⟩ := node_fl hwf hA hM hv
  have ke := kid_fl hA (hK ty (by simp [Node.kids]))
  have hb : bit11 us a = decide (8 ≤ i) := hB
  obtain ⟨m1, m2⟩ := mid_bits _ (fl_lt (us.getD ty 0))
  have m3 : fl (us.getD ty 0) / 2 % 4 < 4 := Nat.mod_lt _ (by decide)
  have hfl : fl (us.getD a 0) = 1 + 2 * (fl (us.getD ty 0) / 2 % 4) + if 8 ≤ i then 8 else 0 := by
    refine Fl.uniq (fl_lt _) (by split <;> omega) hF ⟨?_, ?_, ?_, ?_⟩
    · simp only [hdrOf]; split <;> simp <;> omega
    · simp only [hdrOf]; rw [← ke.2.1, ← m1]; clear m1 m2; generalize fl (us.getD ty 0) / 2 % 4 = m at m3 ⊢; split <;> omega
    · simp only [freshBit]; rw [← ke.2.2.1, ← m2]; clear m1 m2; generalize fl (us.getD ty 0) / 2 % 4 = m at m3 ⊢; split <;> omega
    · rw [hb, decide_eq_true_iff]; clear m1 m2; generalize fl (us.getD ty 0) / 2 % 4 = m at m3 ⊢; by_cases hh : 8 ≤ i <;> simp only [hh, ↓reduceIte, iff_true, iff_false] <;> omega
  have hcl : cl (us.getD a 0) = 1 := by simp only [cl_unit]; exact hC
  rw [b1_eq, hfl, hcl]

/-- **A constant**: the level parameters' flag of its levels, "not resolved"; class 1. -/
theorem byte_const {a n ls : Handle} (hv : st.node? a = some (.e (.const n ls))) :
    b1 (us.getD a 0) = 16 + (2 * (fl (us.getD ls 0) / 2 % 2) + 4) := by
  obtain ⟨hF, hB, hC, hK⟩ := node_fl hwf hA hM hv
  have ke := kid_fl hA (hK ls (by simp [Node.kids]))
  have hb : bit11 us a = false := hB
  have hfl : fl (us.getD a 0) = 2 * (fl (us.getD ls 0) / 2 % 2) + 4 := by
    refine Fl.uniq (fl_lt _) (by omega) hF ⟨?_, ?_, ?_, ?_⟩
    · simp only [hdrOf]; simp <;> omega
    · simp only [hdrOf]; rw [← ke.2.1]; omega
    · simp only [freshBit]; simp <;> omega
    · rw [hb]; simp <;> omega
  have hcl : cl (us.getD a 0) = 1 := by simp only [cl_unit]; exact hC
  rw [b1_eq, hfl, hcl]

/-- **A sort**: the level parameters' flag of its level; class 1. -/
theorem byte_sort {a u : Handle} (hv : st.node? a = some (.e (.sort u))) :
    b1 (us.getD a 0) = 16 + 2 * (fl (us.getD u 0) / 2 % 2) := by
  obtain ⟨hF, hB, hC, hK⟩ := node_fl hwf hA hM hv
  have ke := kid_fl hA (hK u (by simp [Node.kids]))
  have hb : bit11 us a = false := hB
  have hfl : fl (us.getD a 0) = 2 * (fl (us.getD u 0) / 2 % 2) := by
    refine Fl.uniq (fl_lt _) (by omega) hF ⟨?_, ?_, ?_, ?_⟩
    · simp only [hdrOf]; simp
    · simp only [hdrOf]; rw [← ke.2.1]; omega
    · simp only [freshBit]; simp <;> omega
    · rw [hb]; simp <;> omega
  have hcl : cl (us.getD a 0) = 1 := by simp only [cl_unit]; exact hC
  rw [b1_eq, hfl, hcl]

/-- **A bound variable**: no flag; class 1. -/
theorem byte_bvar {a i : Handle} (hv : st.node? a = some (.e (.bvar i))) : b1 (us.getD a 0) = 16 := by
  obtain ⟨hF, hB, hC, hK⟩ := node_fl hwf hA hM hv
  have hb : bit11 us a = false := hB
  have hfl : fl (us.getD a 0) = 0 := by
    refine Fl.uniq (fl_lt _) (by omega) hF ⟨?_, ?_, ?_, ?_⟩
    · simp [hdrOf]
    · simp [hdrOf]
    · simp [freshBit]
    · rw [hb]; simp
  have hcl : cl (us.getD a 0) = 1 := by simp only [cl_unit]; exact hC
  rw [b1_eq, hfl, hcl]

/-- **A string's literal**: "not resolved"; class 1. -/
theorem byte_str {a x : Handle} (hv : st.node? a = some (.e (.strLit x))) : b1 (us.getD a 0) = 20 := by
  obtain ⟨hF, hB, hC, hK⟩ := node_fl hwf hA hM hv
  have hb : bit11 us a = false := hB
  have hfl : fl (us.getD a 0) = 4 := by
    refine Fl.uniq (fl_lt _) (by omega) hF ⟨?_, ?_, ?_, ?_⟩
    · simp [hdrOf]
    · simp [hdrOf]
    · simp [freshBit]
    · rw [hb]; simp
  have hcl : cl (us.getD a 0) = 1 := by simp only [cl_unit]; exact hC
  rw [b1_eq, hfl, hcl]

/-- **A number's literal**: "not resolved", bit 11 for a long number; class 1. -/
theorem byte_nat {a n : Nat} (hv : st.node? a = some (.e (.natLit n))) : b1 (us.getD a 0) = 20 + if 2 ^ 64 ≤ n then 8 else 0 := by
  obtain ⟨hF, hB, hC, hK⟩ := node_fl hwf hA hM hv
  have hb : bit11 us a = decide (2 ^ 64 ≤ n) := hB
  have hfl : fl (us.getD a 0) = 4 + if 2 ^ 64 ≤ n then 8 else 0 := by
    refine Fl.uniq (fl_lt _) (by split <;> omega) hF ⟨?_, ?_, ?_, ?_⟩
    · simp only [hdrOf]; split <;> simp
    · simp only [hdrOf]; split <;> simp
    · simp only [freshBit]; split <;> simp
    · rw [hb, decide_eq_true_iff]; split <;> omega
  have hcl : cl (us.getD a 0) = 1 := by simp only [cl_unit]; exact hC
  rw [b1_eq, hfl, hcl]; omega

end Node

/-! ## What the instructions compute -/

theorem and_shl (x m k : Nat) : x &&& (m <<< k) = ((x >>> k) &&& m) <<< k := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h : k ≤ i
  · simp [h, Nat.add_sub_cancel' h]
  · simp [h]

/-- The mask of the classes. -/
theorem and_cl (w : BitVec 32) : (w &&& 61440#32).toNat = 4096 * cl w := by
  rw [BitVec.toNat_and, show (61440#32).toNat = 15 <<< 12 from rfl, and_shl, show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  unfold cl; omega

/-- The mask of the flags. -/
theorem and_fl (w : BitVec 32) : (w &&& 3840#32).toNat = 256 * fl w := by
  rw [BitVec.toNat_and, show (3840#32).toNat = 15 <<< 8 from rfl, and_shl, show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  unfold fl; omega

theorem fl_or (x y : BitVec 32) : fl (x ||| y) = (fl x ||| fl y) := by
  unfold fl
  have h := fun n : Nat => (Nat.shiftRight_eq_div_pow n 8).symm
  simp only [show (256 : Nat) = 2 ^ 8 from rfl, show (16 : Nat) = 2 ^ 4 from rfl, h, BitVec.toNat_or, Nat.shiftRight_or_distrib, Nat.or_mod_two_pow]

theorem cl_or (x y : BitVec 32) : cl (x ||| y) = (cl x ||| cl y) := by
  unfold cl
  have h := fun n : Nat => (Nat.shiftRight_eq_div_pow n 12).symm
  simp only [show (4096 : Nat) = 2 ^ 12 from rfl, show (16 : Nat) = 2 ^ 4 from rfl, h, BitVec.toNat_or, Nat.shiftRight_or_distrib, Nat.or_mod_two_pow]

/-- "Not resolved" is set (`orl $1024`): the class stays. -/
theorem res_val (w : BitVec 32) : cl (w ||| 1024#32) = cl w ∧ fl (w ||| 1024#32) = (fl w ||| 4) := by
  rw [cl_or, fl_or]
  exact ⟨Nat.or_zero _, rfl⟩

/-- A class part and a flags part, put together by `or`. -/
theorem or_parts {m p : BitVec 32} {c q : Nat} (hm : m.toNat = 4096 * c) (hp : p.toNat = 256 * q) (hq : q < 16) : (m ||| p).toNat = 4096 * c + 256 * q := by
  rw [BitVec.toNat_or, hm, hp, show 4096 * c = c <<< 12 by rw [Nat.shiftLeft_eq]; omega, ← Nat.shiftLeft_add_eq_or_of_lt (by omega)]

/-- The larger of two classes (`cmpl %edx, %eax; cmovbl %edx, %eax`). -/
theorem max_val {x y : BitVec 32} {c d : Nat} (hx : x.toNat = 4096 * c) (hy : y.toNat = 4096 * d) : (if x.ult y = true then y else x).toNat = 4096 * max c d := by
  rw [BitVec.ult_eq_decide, hx, hy]
  simp only [decide_eq_true_eq]
  split
  · rw [hy]; omega
  · rw [hx]; omega

/-- **Two headers joined**: the larger class, the flags of both; a header again for what reads classes and flags (the first step of a let). -/
theorem join_val (x y : BitVec 32) :
    cl ((if (x &&& 61440#32).ult (y &&& 61440#32) = true then y &&& 61440#32 else x &&& 61440#32) ||| ((x ||| y) &&& 3840#32)) = max (cl x) (cl y) ∧
      fl ((if (x &&& 61440#32).ult (y &&& 61440#32) = true then y &&& 61440#32 else x &&& 61440#32) ||| ((x ||| y) &&& 3840#32)) = (fl x ||| fl y) := by
  have hr := or_parts (max_val (and_cl x) (and_cl y)) ((and_fl (x ||| y)).trans (by rw [fl_or])) (or_bits _ (fl_lt x) _ (fl_lt y)).1
  have h1 := cl_lt x
  have h2 := cl_lt y
  have h3 := (or_bits _ (fl_lt x) _ (fl_lt y)).1
  constructor
  · rw [cl, hr]; omega
  · rw [fl, hr]; omega

/-- A unit widened and cut again. -/
theorem w32 (w : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 w) = w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have := w.isLt
  omega

/-- **What `cap_unresolve__two` computes** from two headers and `k` classes to be added. -/
theorem two_val (x y c : BitVec 32) {k : Nat} (hc : c.toNat = 4096 * k) (hk : k ≤ 2) :
    let m := c + (if (x &&& 61440#32).ult (y &&& 61440#32) = true then y &&& 61440#32 else x &&& 61440#32)
    (BitVec.setWidth 8 (((if (61440#32).ult m = true then 61440#32 else m) ||| ((x ||| y) &&& 3840#32)) >>> 8)).toNat = 16 * min 15 (max (cl x) (cl y) + k) + (fl x ||| fl y) := by
  intro m
  rw [BitVec.toNat_setWidth]
  have h1 := cl_lt x
  have h2 := cl_lt y
  have h3 := (or_bits _ (fl_lt x) _ (fl_lt y)).1
  have hm : m.toNat = 4096 * (max (cl x) (cl y) + k) := by
    rw [BitVec.toNat_add, max_val (and_cl x) (and_cl y), hc]; omega
  have hs : (if (61440#32).ult m = true then 61440#32 else m).toNat = 4096 * min 15 (max (cl x) (cl y) + k) := by
    rw [BitVec.ult_eq_decide, hm]
    have h15 : (61440#32).toNat = 61440 := rfl
    simp only [decide_eq_true_eq, h15]
    split
    · rw [h15]; omega
    · rw [hm]; omega
  rw [BitVec.toNat_ushiftRight, or_parts hs ((and_fl (x ||| y)).trans (by rw [fl_or])) h3, Nat.shiftRight_eq_div_pow]
  omega

theorem flag_val (w : BitVec 32) : w >>> 8 &&& 2#32 = BitVec.ofNat 32 (2 * (fl w / 2 % 2)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, show (2#32).toNat = 1 <<< 1 from rfl, BitVec.toNat_ofNat, and_shl, show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  unfold fl; omega

theorem flags_val (w : BitVec 32) : w >>> 8 &&& 6#32 = BitVec.ofNat 32 (2 * (fl w / 2 % 4)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, show (6#32).toNat = 3 <<< 1 from rfl, BitVec.toNat_ofNat, and_shl, show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  unfold fl; omega

/-- The byte of a sort. -/
theorem sort_val (w : BitVec 32) : (BitVec.setWidth 8 (16#32 ||| w >>> 8 &&& 2#32)).toNat = 16 + 2 * (fl w / 2 % 2) := by
  rw [flag_val]
  exact (by decide : ∀ m, m < 2 → (BitVec.setWidth 8 (16#32 ||| BitVec.ofNat 32 (2 * m))).toNat = 16 + 2 * m) _ (Nat.mod_lt _ (by decide))

/-- The byte of a constant. -/
theorem const_val (w : BitVec 32) : (BitVec.setWidth 8 (16#32 ||| w >>> 8 &&& 2#32 ||| 4#32)).toNat = 16 + (2 * (fl w / 2 % 2) + 4) := by
  rw [flag_val]
  exact (by decide : ∀ m, m < 2 → (BitVec.setWidth 8 (16#32 ||| BitVec.ofNat 32 (2 * m) ||| 4#32)).toNat = 16 + (2 * m + 4)) _ (Nat.mod_lt _ (by decide))

/-- The byte of a free variable with a number below 8 ... -/
theorem fvar_val (w : BitVec 32) : (BitVec.setWidth 8 (16#32 ||| w >>> 8 &&& 6#32 ||| 1#32)).toNat = 16 + (1 + 2 * (fl w / 2 % 4) + 0) := by
  rw [flags_val]
  exact (by decide : ∀ m, m < 4 → (BitVec.setWidth 8 (16#32 ||| BitVec.ofNat 32 (2 * m) ||| 1#32)).toNat = 16 + (1 + 2 * m + 0)) _ (Nat.mod_lt _ (by decide))

/-- ... and from 8 on. -/
theorem fvar_val8 (w : BitVec 32) : (BitVec.setWidth 8 (16#32 ||| w >>> 8 &&& 6#32 ||| 1#32 ||| 8#32)).toNat = 16 + (1 + 2 * (fl w / 2 % 4) + 8) := by
  rw [flags_val]
  exact (by decide : ∀ m, m < 4 → (BitVec.setWidth 8 (16#32 ||| BitVec.ofNat 32 (2 * m) ||| 1#32 ||| 8#32)).toNat = 16 + (1 + 2 * m + 8)) _ (Nat.mod_lt _ (by decide))

/-! ## Two units that agree but for byte 1 -/

theorem mask_lo (w : BitVec 32) : (w &&& 0xFFFF00FF#32).toNat % 256 = w.toNat % 256 := by
  rw [BitVec.toNat_and, show (256 : Nat) = 2 ^ 8 from rfl, Nat.and_mod_two_pow, show (0xFFFF00FF#32).toNat % 2 ^ 8 = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

theorem mask_hi (w : BitVec 32) : (w &&& 0xFFFF00FF#32).toNat / 65536 = w.toNat / 65536 := by
  have h := fun n : Nat => (Nat.shiftRight_eq_div_pow n 16).symm
  rw [BitVec.toNat_and, show (65536 : Nat) = 2 ^ 16 from rfl, h, Nat.shiftRight_and_distrib, show (0xFFFF00FF#32).toNat >>> 16 = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, h]
  have := w.isLt
  rw [Nat.shiftRight_eq_div_pow]
  omega

/-- Two units that agree but for byte 1 have the same tag byte ... -/
theorem tag_of_mask {w w' : BitVec 32} (h : w &&& 0xFFFF00FF#32 = w' &&& 0xFFFF00FF#32) : w.toNat % 256 = w'.toNat % 256 := by
  rw [← mask_lo w, ← mask_lo w', h]

/-- ... and are equal once byte 1 is written. -/
theorem byte_ext {w w' : BitVec 32} (h : w &&& 0xFFFF00FF#32 = w' &&& 0xFFFF00FF#32) (v : BitVec 8) (hv : v.toNat = b1 w') : putU w 1 .W8 v = w' := by
  have h0 := tag_of_mask h
  have h2 : w.toNat / 65536 = w'.toNat / 65536 := by rw [← mask_hi w, ← mask_hi w', h]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_putU w 1 .W8 v (by decide)]
  have hb : Width.bytes .W8 = 1 := rfl
  rw [hb]
  unfold b1 at hv
  have hv' : (BitVec.toNat v) = w'.toNat / 256 % 256 := hv
  show w.toNat % 2 ^ (8 * 1) + BitVec.toNat v * 2 ^ (8 * 1) + w.toNat / 2 ^ (8 * (1 + 1)) * 2 ^ (8 * (1 + 1)) = _
  rw [hv']
  omega

end ConLecheX86.F2.Again.Unresolve
