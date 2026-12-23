import ConLecheX86.Prove.Lvl.EquivN

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept

namespace ConLecheX86.Prove.Lvl.EquivN

/-- `leqv_put`'s write. -/
def tput (t : DImg) (u v : Nat) (r : Bool) : DImg :=
  t.put (t.slotOf (HCB * keyW u v)) (keyW u v) (BitVec.ofNat 64 (1 + r.toNat))

theorem keyW_toNat {u v : Nat} (hu : u < 2 ^ 32) (hv : v < 2 ^ 32) : (keyW u v).toNat = u + v * 2 ^ 32 := by
  unfold keyW
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have : v * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hv (by decide)
  omega

theorem keyW_inj {a b u v : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hu : u < 2 ^ 32) (hv : v < 2 ^ 32)
    (h : keyW a b = keyW u v) : a = u ∧ b = v := by
  have h' := congrArg BitVec.toNat h
  rw [keyW_toNat ha hb, keyW_toNat hu hv] at h'
  omega

theorem keyW_ne_zero {u v : Nat} (hu1 : 1 ≤ u) (hu : u < 2 ^ 32) (hv : v < 2 ^ 32) : keyW u v ≠ 0#64 := by
  intro h
  have h' := congrArg BitVec.toNat h
  rw [keyW_toNat hu hv] at h'
  simp at h'
  omega

/-- The machine's slot of a key is the model's cell. -/
theorem slot_eq {t : DImg} {m : Nat} (hl : t.lg = m) {u v : Nat} (hu : u < 2 ^ 32)
    (hv : v < 2 ^ 32) : t.slotOf (HCB * keyW u v) = leqvSlot m (u, v) := by
  subst hl
  unfold DImg.slotOf leqvSlot hcTop
  rw [BitVec.toNat_mul, keyW_toNat hu hv, Nat.shiftRight_eq_div_pow]
  congr 1
  simp only [HCB, hcBin, BitVec.toNat_ofNat]
  congr 1
  rw [Nat.mul_comm]
  omega

theorem w0_put_same {t : DImg} {i : Nat} {a b : BitVec 64} (hi : 2 * i + 1 < t.ws.length) : (t.put i a b).w0 i = a := by
  unfold DImg.put DImg.w0
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  simp [show 2 * i ≠ 2 * i + 1 by omega, show 2 * i < t.ws.length by omega]

theorem w1_put_same {t : DImg} {i : Nat} {a b : BitVec 64} (hi : 2 * i + 1 < t.ws.length) : (t.put i a b).w1 i = b := by
  unfold DImg.put DImg.w1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  simp [hi]

theorem w0_put_other {t : DImg} {i j : Nat} {a b : BitVec 64} (hj : j ≠ i) : (t.put i a b).w0 j = t.w0 j := by
  unfold DImg.put DImg.w0
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  rw [if_neg (by omega), if_neg (by omega)]

theorem w1_put_other {t : DImg} {i j : Nat} {a b : BitVec 64} (hj : j ≠ i) : (t.put i a b).w1 j = t.w1 j := by
  unfold DImg.put DImg.w1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  rw [if_neg (by omega), if_neg (by omega)]

/-- **`leqv_get`'s answer is the model's probe**: 0 on none, `1 + b` on `some b`. -/
theorem read_rel {σ : RState} {t : DImg} (hr : LeqvRel σ t) (hok : DOK t) {u v : Nat} (hu1 : 1 ≤ u)
    (hu : u < 2 ^ 32) (hv : v < 2 ^ 32) :
    leqvRead t u v = match σ.eqv.get? (u, v) with | none => 0 | some b => 1 + b.toNat := by
  have hs := slot_eq hr.lg hu hv
  have hlt : t.slotOf (HCB * keyW u v) < t.cap := slotOf_lt _ _ (by have := hok.lg_le; omega)
  have hsl := hr.slot _ hlt
  unfold leqvRead
  simp only [RState.eqv]
  rw [← hs]
  revert hsl
  cases hc : σ.leqvC[t.slotOf (HCB * keyW u v)]? with
  | none =>
    intro hsl
    simp only [SlotRel] at hsl
    rw [hsl, if_neg (Ne.symm (keyW_ne_zero hu1 hu hv))]
  | some p =>
    obtain ⟨⟨a, b⟩, r⟩ := p
    intro hsl
    simp only [SlotRel] at hsl
    obtain ⟨-, ha, hb, h0, h1⟩ := hsl
    by_cases he : (a, b) = (u, v)
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [if_pos h0, h1]
      simp only [beq_self_eq_true, ite_true, BitVec.toNat_ofNat]
      cases r <;> simp
    · have hne : keyW a b ≠ keyW u v := fun h => he (by obtain ⟨h1, h2⟩ := keyW_inj ha hb hu hv h; rw [h1, h2])
      rw [h0, if_neg hne]
      have : ((a, b) == (u, v)) = false := by simpa using he
      simp [this]

theorem tput_ws_length (t : DImg) (u v : Nat) (b : Bool) : (tput t u v b).ws.length = t.ws.length := by
  simp only [tput, DImg.put, List.length_set]

theorem tput_lg (t : DImg) (u v : Nat) (b : Bool) : (tput t u v b).lg = t.lg := rfl

theorem tput_dok {t : DImg} (hok : DOK t) (u v : Nat) (b : Bool) : DOK (tput t u v b) :=
  ⟨by rw [tput_lg]; exact hok.lg_pos, by rw [tput_lg]; exact hok.lg_le,
    by rw [tput_ws_length, tput_lg]; exact hok.len⟩

theorem put_slot {σ : RState} {t : DImg} (hr : LeqvRel σ t) (hok : DOK t) {u v : Nat} (hu1 : 1 ≤ u)
    (hu : u < 2 ^ 32) (hv : v < 2 ^ 32) (b : Bool) (j : Nat) (hj : j < t.cap) :
    SlotRel ((σ.putEqv (u, v) b).leqvC[j]?) ((tput t u v b).w0 j) ((tput t u v b).w1 j) := by
  have hs := slot_eq hr.lg hu hv
  have hlt : t.slotOf (HCB * keyW u v) < t.cap := slotOf_lt _ _ (by have := hok.lg_le; omega)
  have hi : 2 * t.slotOf (HCB * keyW u v) + 1 < t.ws.length := by
    rw [hok.len]; have : t.cap = 2 ^ t.lg := rfl; omega
  simp only [RState.putEqv]
  rw [← hs, Std.HashMap.getElem?_insert]
  by_cases hji : t.slotOf (HCB * keyW u v) = j
  · subst hji
    simp only [beq_self_eq_true, ite_true, tput]
    rw [w0_put_same hi, w1_put_same hi]
    exact ⟨hu1, hu, hv, rfl, rfl⟩
  · have hb : (t.slotOf (HCB * keyW u v) == j) = false := by simpa using hji
    simp only [hb, Bool.false_eq_true, ite_false, tput]
    rw [w0_put_other (Ne.symm hji), w1_put_other (Ne.symm hji)]
    exact hr.slot j hj

theorem put_big {σ : RState} {t : DImg} (hr : LeqvRel σ t) (hok : DOK t) {u v : Nat}
    (hu : u < 2 ^ 32) (hv : v < 2 ^ 32) (b : Bool) (j : Nat) (hj : t.cap ≤ j) :
    (σ.putEqv (u, v) b).leqvC[j]? = none := by
  have hs := slot_eq hr.lg hu hv
  have hlt : t.slotOf (HCB * keyW u v) < t.cap := slotOf_lt _ _ (by have := hok.lg_le; omega)
  simp only [RState.putEqv]
  rw [Std.HashMap.getElem?_insert]
  have hne : (leqvSlot σ.sideLog (u, v) == j) = false := by
    rw [← hs]; simp only [beq_eq_false_iff_ne]; omega
  simp only [hne, Bool.false_eq_true, ite_false]
  exact hr.big j hj

/-- **`leqv_put`'s write is the model's put.** -/
theorem put_rel {σ : RState} {t : DImg} (hr : LeqvRel σ t) (hok : DOK t) {u v : Nat} (hu1 : 1 ≤ u)
    (hu : u < 2 ^ 32) (hv : v < 2 ^ 32) (b : Bool) :
    LeqvRel (σ.putEqv (u, v) b) (tput t u v b) ∧ DOK (tput t u v b) :=
  ⟨⟨by rw [tput_lg]; exact hr.lg, fun j hj => put_slot hr hok hu1 hu hv b j hj,
    fun j hj => put_big hr hok hu hv b j hj⟩, tput_dok hok u v b⟩

/-- A step that keeps `leqvC` and `sideLog` keeps the relation. -/
theorem LeqvRel.of_eq {σ σ' : RState} {t : DImg} (hr : LeqvRel σ t) (hc : σ'.leqvC = σ.leqvC)
    (hl : σ'.sideLog = σ.sideLog) : LeqvRel σ' t :=
  ⟨by rw [hl]; exact hr.lg, fun i hi => by rw [hc]; exact hr.slot i hi, fun i hi => by rw [hc]; exact hr.big i hi⟩

end ConLecheX86.Prove.Lvl.EquivN
