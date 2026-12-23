import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Prove.F7.KFacts

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7.Pw164

/-- The zero-extended low byte of a live expression node's header unit is its tag. -/
theorem tag_val {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = BitVec.ofNat 32 (tagOf (.e e)) := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, hn, he⟩ := hn
  have ht := (har.node h ent hn).1.tag
  rw [he] at ht
  have hlt : tagOf (.e e) < 256 := by cases e <;> simp [tagOf]
  exact tagXu ht hlt

/-- The machine's tag test, taken. -/
theorem tag_of {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) {c : Nat} (hc : c < 256)
    (ht : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = BitVec.ofNat 32 c) : tagOf (.e e) = c := by
  rw [tag_val har hv] at ht
  have := congrArg BitVec.toNat ht
  simp only [BitVec.toNat_ofNat] at this
  have hlt : tagOf (.e e) < 256 := by cases e <;> simp [tagOf]
  omega

/-- The machine's tag test, not taken. -/
theorem tag_ne {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) {c : Nat}
    (ht : (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) == BitVec.ofNat 32 c) = false) :
    tagOf (.e e) ≠ c := by
  intro hte
  rw [tag_val har hv, hte] at ht
  simp at ht

/-- The machine's byte tag test `cmpb $c, 0(%r15,%r_,4)`, taken: the node's tag is `c`. -/
theorem tag_of_b {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) {c : Nat} (hc : c < 256)
    (ht : BitVec.setWidth 8 (us.getD h 0#32) = BitVec.ofNat 8 c) : tagOf (.e e) = c := by
  apply tag_of har hv hc
  rw [ht]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The machine's byte tag test `cmpb $c, 0(%r15,%r_,4)`, not taken: the node's tag is not `c`. -/
theorem tag_ne_b {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) {c : Nat}
    (ht : (BitVec.setWidth 8 (us.getD h 0#32) == BitVec.ofNat 8 c) = false) :
    tagOf (.e e) ≠ c := by
  intro hte
  have hlt : tagOf (.e e) < 256 := by cases e <;> simp [tagOf]
  have h1 := congrArg BitVec.toNat (tag_val har hv)
  have h8 : BitVec.setWidth 8 (us.getD h 0#32) = BitVec.ofNat 8 c := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1 ⊢
    omega
  rw [h8] at ht
  simp at ht

/-- A tag byte loaded into `eax` in the same block (`movzbl`) against a literal: taken. -/
theorem tag_eq_of_al {v : NodeE} {r : BitVec 8} {c : Nat}
    (hr : BitVec.setWidth 32 r = BitVec.ofNat 32 (tagOf (.e v))) (hc : c < 256)
    (ht : BitVec.setWidth 32 r = BitVec.ofNat 32 c) : tagOf (.e v) = c := by
  rw [hr] at ht
  have h2 := congrArg BitVec.toNat ht
  have hlt : tagOf (.e v) < 256 := by cases v <;> simp [tagOf]
  simp only [BitVec.toNat_ofNat] at h2
  omega

/-- A tag byte loaded into `eax` in the same block (`movzbl`) against a literal: not taken. -/
theorem tag_ne_of_al {v : NodeE} {r : BitVec 8} {c : Nat}
    (hr : BitVec.setWidth 32 r = BitVec.ofNat 32 (tagOf (.e v)))
    (ht : (BitVec.setWidth 32 r == BitVec.ofNat 32 c) = false) : tagOf (.e v) ≠ c := by
  intro he
  rw [hr, he] at ht
  simp at ht

theorem viewE_span_w {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) {n : Nat} (hw : n ≤ (Node.e v).units) : h + n ≤ img.us.length := by
  have := (live_facts2 hok hv).2.2.2.1
  simp only [Handle] at this ⊢
  omega

theorem p4_node_span {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : Node}
    (hv : st.node? h = some v) : h + v.units ≤ img.us.length := by
  obtain ⟨ent, he, hn⟩ := node?_eq_some hv
  have h1 := hok.wf2.span h ent he
  have h3 := hok.wf2.top_le
  have h4 := hok.wf2.cap_le
  have h5 := hok.arena.len
  rw [hn] at h1
  simp only [Handle] at h1 ⊢
  omega

/-- `cmpb $7, 0(%r15,%r_,4)`, taken: the node is a `forallE`. -/
theorem pi_of_tagb {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) (hb : BitVec.setWidth 8 (img.us.getD h 0#32) = 7#8) :
    ∃ ty b, v = .forallE ty b := by
  have h1 : (BitVec.setWidth 8 (img.us.getD h 0#32)).toNat = tagOf (.e v) :=
    ConLecheX86.F2.Prove.F7.viewE_tag8 hok hv
  rw [hb] at h1
  have h2 : tagOf (.e v) = 7 := h1.symm
  cases v <;> simp only [tagOf] at h2 <;> first | exact ⟨_, _, rfl⟩ | omega

/-- `cmpb $7, 0(%r15,%r_,4)`, not taken: the node is not a `forallE`. -/
theorem not_pi_of_tagb {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) (hb : (BitVec.setWidth 8 (img.us.getD h 0#32) == 7#8) = false) :
    ∀ ty b, v ≠ .forallE ty b := by
  rintro ty b rfl
  have h1 : (BitVec.setWidth 8 (img.us.getD h 0#32)).toNat = tagOf (.e (NodeE.forallE ty b)) :=
    ConLecheX86.F2.Prove.F7.viewE_tag8 hok hv
  have h2 : BitVec.setWidth 8 (img.us.getD h 0#32) = 7#8 := BitVec.eq_of_toNat_eq (by rw [h1]; rfl)
  rw [h2] at hb
  simp at hb

/-- `cmpb $3, 0(%r15,%r_,4)`, taken: the node is a `sort`. -/
theorem sort_of_tagb {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) (hb : BitVec.setWidth 8 (img.us.getD h 0#32) = 3#8) :
    ∃ u, v = .sort u := by
  have h1 : (BitVec.setWidth 8 (img.us.getD h 0#32)).toNat = tagOf (.e v) :=
    ConLecheX86.F2.Prove.F7.viewE_tag8 hok hv
  rw [hb] at h1
  have h2 : tagOf (.e v) = 3 := h1.symm
  cases v <;> simp only [tagOf] at h2 <;> first | exact ⟨_, rfl⟩ | omega

/-- `cmpb $3, 0(%r15,%r_,4)`, not taken: the node is not a `sort`. -/
theorem not_sort_of_tagb {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) (hb : (BitVec.setWidth 8 (img.us.getD h 0#32) == 3#8) = false) :
    ∀ u, v ≠ .sort u := by
  rintro u rfl
  have h1 : (BitVec.setWidth 8 (img.us.getD h 0#32)).toNat = tagOf (.e (NodeE.sort u)) :=
    ConLecheX86.F2.Prove.F7.viewE_tag8 hok hv
  have h2 : BitVec.setWidth 8 (img.us.getD h 0#32) = 3#8 := BitVec.eq_of_toNat_eq (by rw [h1]; rfl)
  rw [h2] at hb
  simp at hb

/-- `movl c(%r15,%r,4)` at unit `w + j` (`c = 4 j`), zero-extended into the 64-bit register: the value `a` the unit
holds (a 12-byte node's child: `FieldsOK2`'s `us.getD (h + 1)`, `us.getD (h + 2)`). -/
theorem ldU {us : List (BitVec 32)} {r : BitVec 64} {w j a : Nat} (hr : r.toNat = w)
    (hf : us.getD (w + j) 0 = BitVec.ofNat 32 a) (ha : a < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD (r.toNat + j) 0#32)).toNat = a := by
  rw [hr]; exact unit_val hf ha

/-- `movl c(%r15,%r,4)` at the LOW unit of a packed field word `u64At us (w + j) = pack p q`. -/
theorem ldPkLoU {us : List (BitVec 32)} {r : BitVec 64} {w j p q : Nat} (hr : r.toNat = w)
    (hpk : u64At us (w + j) = pack p q) (hp : p < 2 ^ 32) (hq : q < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD (r.toNat + j) 0#32)).toNat = p := by
  rw [hr]; exact unit_val (u64At_pack hpk hp hq).1 hp

/-- `movl c(%r15,%r,4)` at the HIGH unit of a packed field word `u64At us (w + j) = pack p q`. -/
theorem ldPkHiU {us : List (BitVec 32)} {r : BitVec 64} {w j p q : Nat} (hr : r.toNat = w)
    (hpk : u64At us (w + j) = pack p q) (hp : p < 2 ^ 32) (hq : q < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD (r.toNat + (j + 1)) 0#32)).toNat = q := by
  rw [hr, ← Nat.add_assoc]; exact unit_val (u64At_pack hpk hp hq).2 hq

end ConLecheX86.F2.Prove.F7.Pw164
