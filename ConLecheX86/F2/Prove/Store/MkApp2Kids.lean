import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.Prove.Store.Bits
import ConLecheX86.F2.Store.HotLemmas2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkApp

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

/-- A T_APP slot (occupied: an app node, 3 units; empty: handle 0) leaves its units 1, 2 inside the arena. -/
theorem slot_facts2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) (hlen : 3 ≤ img.us.length) :
    ∀ i, i < img.tapp.n → img.tapp.slot i + 3 ≤ img.us.length := by
  intro i hi
  by_cases hs : img.tapp.slot i = 0
  · rw [hs]; omega
  obtain ⟨v, hv, hk⟩ := hok.tapp.sound i hi hs
  obtain ⟨f, a, rfl⟩ := keyApp_isSome (ConLecheX86.Hand.Prove.Store.HomeRange.keyApp_isSome_of_L hk)
  obtain ⟨ent, hent, hnode⟩ := node?_eq_some hv
  have h1 := hok.wf2.span _ ent hent
  have h2 := hok.wf2.top_le
  have h4 := hok.arena.len
  have hu : ent.node.units = 3 := by rw [hnode]; rfl
  simp only [Handle] at h1
  omega

/-- The probe meets an empty slot within `n` steps: if `d + 1` slots were occupied, `d + 1 < n`. -/
theorem next_lt {st : Store} {t : HotImg} {kf : Node → Option (BitVec 64)} {Ex : HotImg → Nat → Node → Prop}
    (ht : ConLecheX86.Hand.Prove.Store.HotNear.HotOKx kf Ex st t) {x d : Nat}
    (hb : ∀ e, e < d + 1 → t.slot (t.walk x e) ≠ 0) : d + 1 < t.n := by
  refine Nat.lt_of_not_le fun hc => ?_
  obtain ⟨de, hde, hz⟩ := ht.exists_empty x
  exact hb de (by omega) hz

/-- The wrap of the probe: `(r + 1) &&& (n - 1)` is the next slot, `n = 2^lg`. -/
theorem wrap1_toNat {r : BitVec 64} {i lg : Nat} (hr : r.toNat = i) (hi : i < 2 ^ lg) (hlg : lg ≤ 56) :
    ((r + 1#64) &&& BitVec.ofNat 64 (2 ^ lg - 1)).toNat = (i + 1) % 2 ^ lg := by
  have hp : 2 ^ lg ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hlg
  rw [BitVec.toNat_and, BitVec.toNat_add, hr, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 2 ^ lg - 1 < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64), Nat.and_two_pow_sub_one_eq_mod]

theorem hdrH_eq (x y : BitVec 32) :
    (if (BitVec.setWidth 16 x).ult (BitVec.setWidth 16 y) = true then y else x) &&& 61440#32 =
      (if BitVec.ult (x &&& 61440#32) (y &&& 61440#32) = true then y &&& 61440#32 else x &&& 61440#32) := by
  have hH : (61440#32).toNat = 61440 := by decide
  have ex : (x &&& 61440#32).toNat = 4096 * (x.toNat / 4096 % 16) := by rw [BitVec.toNat_and, hH, and_H]
  have ey : (y &&& 61440#32).toNat = 4096 * (y.toNat / 4096 % 16) := by rw [BitVec.toNat_and, hH, and_H]
  have hx := x.isLt
  have hy := y.isLt
  have l16 : ∀ z : BitVec 32, (BitVec.setWidth 16 z).toNat = z.toNat % 65536 := fun z => by
    rw [BitVec.toNat_setWidth]
  split <;> split
  · rfl
  · rename_i h1 h2
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, l16, l16] at h1
    simp only [BitVec.ult_eq_decide, decide_eq_true_eq, ex, ey] at h2
    apply BitVec.eq_of_toNat_eq
    rw [ex, ey]; omega
  · rename_i h1 h2
    simp only [BitVec.ult_eq_decide, decide_eq_true_eq, l16] at h1
    rw [BitVec.ult_eq_decide, decide_eq_true_eq, ex, ey] at h2
    apply BitVec.eq_of_toNat_eq
    rw [ex, ey]; omega
  · rfl

theorem sw32_ofNat {n : Nat} (h : n < 2 ^ 32) : BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem put_base (t : HotImg) (i h : Nat) : (t.put i h).base = t.base := rfl
theorem put_lg (t : HotImg) (i h : Nat) : (t.put i h).lg = t.lg := rfl
theorem put_count (t : HotImg) (i h : Nat) : (t.put i h).count = t.count + 1 := rfl
theorem put_limit (t : HotImg) (i h : Nat) : (t.put i h).limit = t.limit := rfl
theorem put_slots (t : HotImg) (i h : Nat) : (t.put i h).slots = t.slots.set i (BitVec.ofNat 32 h) := rfl

theorem zext_toNat (v : BitVec 32) : (BitVec.setWidth 64 v).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := v.isLt; omega)]

theorem sw32_of_toNat {r : BitVec 64} {f : Nat} (h : r.toNat = f) : BitVec.setWidth 32 r = BitVec.ofNat 32 f := by
  rw [← h, BitVec.ofNat_toNat]

theorem slot_ne_of_beq {v : BitVec 32} (h : (v == 0#32) = false) : v.toNat ≠ 0 := by
  intro h0
  have h0' : v = 0#32 := BitVec.eq_of_toNat_eq (by simpa using h0)
  rw [h0'] at h; exact absurd h (by decide)

/-- A hit: the slot's units 1, 2 are the children: the slot names THE node `app f a`, `mkApp2` returns it. -/
theorem hit_facts {x : Args} (hok : StoreImgOK2 x.st x.img) {j : Nat} (hj : j < x.img.tapp.n)
    (hf2 : 2 ≤ x.f) (hf32 : x.f < 2 ^ 32) (ha32 : x.a < 2 ^ 32)
    (h1 : x.img.us.getD (x.img.tapp.slot j + 1) 0#32 = BitVec.ofNat 32 x.f)
    (h2 : x.img.us.getD (x.img.tapp.slot j + 2) 0#32 = BitVec.ofNat 32 x.a) :
    x.st.mkApp2 x.f x.a = some (x.img.tapp.slot j, x.st) := by
  have hnz : x.img.tapp.slot j ≠ 0 := by
    intro h0
    have hu1 : x.img.us.getD (0 + 1) 0#32 = 0#32 := hok.arena.unit1
    rw [h0, hu1] at h1
    have := congrArg BitVec.toNat h1
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf32, Nat.zero_mod] at this
    omega
  exact mkApp2_hit hok.wf (HotOKx.hit_app2 hok.wf hok.arena hok.tapp hj hnz hf32 ha32 h1 h2)

end ConLecheX86.F2.Prove.Store.MkApp
