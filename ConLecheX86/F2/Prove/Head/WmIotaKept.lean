import ConLecheX86.F2.Prove.Head.WmIotaBase
import ConLecheX86.F2.Prove.Head.WmIotaModel
import ConLecheX86.F2.Prove.F7.StkView

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Kept.FrRk (RkAt RkTab PLACES_eq)

namespace ConLecheX86.F2.Prove.F7.WmIota

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

/-- The node alone is its key. -/
theorem key_node (r : Nat) : rkKey r 0 = r := by unfold ConLecheX86.Link.Head.rkKey; omega

/-! ## The questions -/

/-- The key and the value at the place of the key `x`. -/
def rkK (ws : List (BitVec 64)) (x : Nat) : BitVec 64 := ws.getD (2 * rkPlace x) 0#64
def rkV (ws : List (BitVec 64)) (x : Nat) : BitVec 64 := ws.getD (2 * rkPlace x + 1) 0#64

section Questions

variable {σ : RState} {ws : List (BitVec 64)}

theorem rk_at (h : RkTab (fun p => σ.hm.rk[p]?) ws) (x : Nat) : RkAt (rkK ws x) (rkV ws x) σ.hm.rk[rkPlace x]? :=
  h.slot _ (by rw [PLACES_eq]; exact ConLecheX86.Link.Head.rkPlace_lt x)

theorem rkRule_of {r c n : Nat} {b : Handle} {nf na : Nat} (h : σ.hm.rk[rkPlace (rkKey r c)]? = some (.rule r c b nf na)) :
    rkRule σ r c n = if na = n then some (b, nf) else none := by
  unfold ConLecheX86.Link.Head.rkRule
  rw [Std.HashMap.get?_eq_getElem?, h]
  simp only [true_and]

/-- **Both comparisons say yes**: the rule is kept, and the value holds it. -/
theorem rule_yes (h : RkTab (fun p => σ.hm.rk[p]?) ws) {r c n : Nat} (hr : 0 < r) (hr2 : r < 2 ^ 32) (hc : 0 < c) (hk : (rkK ws (rkKey r c)).toNat = rkKey r c)
    (hn : (rkV ws (rkKey r c)).toNat / 2 ^ 48 = n) :
    ∃ b nf, rkRule σ r c n = some (b, nf) ∧ (rkV ws (rkKey r c)).toNat % 2 ^ 32 = b ∧ (rkV ws (rkKey r c)).toNat / 2 ^ 32 % 2 ^ 16 = nf ∧ nf ≤ n := by
  have h1 := rk_at h (rkKey r c)
  obtain ⟨b, nf, na, he⟩ := (h1.rule_iff hr hr2 hc).1 hk
  rw [he] at h1
  obtain ⟨e1, e2, e3⟩ := h1.value
  have h2 := h1.le
  have e4 : na = n := e3.symm.trans hn
  exact ⟨b, nf, by rw [rkRule_of he, if_pos e4], e1, e2, e4 ▸ h2⟩

/-- The key is another one: nothing is kept. -/
theorem rule_key (h : RkTab (fun p => σ.hm.rk[p]?) ws) {r c : Nat} (n : Nat) (hr : 0 < r) (hr2 : r < 2 ^ 32) (hc : 0 < c) (hk : (rkK ws (rkKey r c)).toNat ≠ rkKey r c) :
    rkRule σ r c n = none := by
  cases hq : rkRule σ r c n with
  | none => rfl
  | some p =>
    obtain ⟨b, nf⟩ := p
    have h1 := ConLecheX86.Link.Head.rkRule_some hq
    rw [Std.HashMap.get?_eq_getElem?] at h1
    exact absurd (((rk_at h (rkKey r c)).rule_iff hr hr2 hc).2 ⟨b, nf, n, h1⟩) hk

/-- The key is this one, the number of arguments is another one. -/
theorem rule_num (h : RkTab (fun p => σ.hm.rk[p]?) ws) {r c n : Nat} (hr : 0 < r) (hr2 : r < 2 ^ 32) (hc : 0 < c) (hk : (rkK ws (rkKey r c)).toNat = rkKey r c)
    (hn : (rkV ws (rkKey r c)).toNat / 2 ^ 48 ≠ n) : rkRule σ r c n = none := by
  have h1 := rk_at h (rkKey r c)
  obtain ⟨b, nf, na, he⟩ := (h1.rule_iff hr hr2 hc).1 hk
  rw [he] at h1
  rw [rkRule_of he, if_neg fun e => hn (h1.value.2.2.trans e)]

/-- **The short way is kept.** -/
theorem short_yes (h : RkTab (fun p => σ.hm.rk[p]?) ws) {r : Nat} (hr : 0 < r) (hr2 : r < 2 ^ 32) (hk : (rkK ws r).toNat = r) : rkShort σ r = true := by
  have h1 := (RkAt.short_iff (rk_at h r) hr hr2).1 hk
  unfold ConLecheX86.Link.Head.rkShort
  rw [key_node, Std.HashMap.get?_eq_getElem?, h1]
  exact decide_eq_true rfl

theorem short_no (h : RkTab (fun p => σ.hm.rk[p]?) ws) {r : Nat} (hr : 0 < r) (hr2 : r < 2 ^ 32) (hk : (rkK ws r).toNat ≠ r) : rkShort σ r = false := by
  cases hq : rkShort σ r with
  | false => rfl
  | true =>
    have h1 := ConLecheX86.Link.Head.rkShort_true hq
    rw [key_node, Std.HashMap.get?_eq_getElem?] at h1
    exact absurd ((RkAt.short_iff (rk_at h r) hr hr2).2 h1) hk

/-- The body of a kept rule is a node. -/
theorem rule_live (h : ConLecheX86.Hand.Kept.FrAsk.RkLive σ) {r c n : Nat} {b : Handle} {nf : Nat} (hq : rkRule σ r c n = some (b, nf)) : (σ.store.viewE? b).isSome = true := by
  have h1 := ConLecheX86.Link.Head.rkRule_some hq
  rw [Std.HashMap.get?_eq_getElem?] at h1
  exact h _ _ _ _ _ _ h1

end Questions

/-! ## The value's parts, as the text takes them -/

/-- `movl %eax, %eax`. -/
theorem val_b (v : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 v)).toNat = v.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]; omega

/-- `shrq $32`, `movzwl %cx, %ecx`. -/
theorem val_nf (v : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (v >>> 32)))).toNat = v.toNat / 2 ^ 32 % 2 ^ 16 := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

/-- `shrq $48`. -/
theorem val_na (v : BitVec 64) : (v >>> 48).toNat = v.toNat / 2 ^ 48 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-! ## The major's arguments -/

/-- **The major of a hit**: its arguments, as many as were counted; no fewer than the rule's fields. -/
theorem hit_args {st : Store} {m : Handle} {n nf : Nat} (hn : Red.numArgsS st m 0 = some n) (hle : nf ≤ n) :
    ∃ L, Red.appArgsAccS st m [] = some L ∧ L.length = n ∧ nf ≤ L.length := by
  obtain ⟨L, h1, h2⟩ := numArgs_appArgs (acc := []) hn
  have h3 : L.length = n := by simpa using h2
  exact ⟨L, h1, h3, h3 ▸ hle⟩

end ConLecheX86.F2.Prove.F7.WmIota
