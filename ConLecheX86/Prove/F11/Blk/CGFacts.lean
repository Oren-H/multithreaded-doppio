import ConLecheX86.Prove.F11.Blk.CGCuts

open Kraken.X64

/-! # `ib_ctor_groups`: small facts the regions share (tags, codes, words) -/

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 (lo32 hi32 IbList)
open ConLecheX86.Prove.F11.G0

namespace ConLecheX86.Prove.F11.Blk

variable {σ : Type} [IndCtx σ]

theorem tag_app {v : NodeE} : BitVec.ofNat 8 (tagOf (.e v)) = 5#8 ↔ ∃ f a, v = .app f a := by
  cases v <;> simp [ConLecheX86.Prove.Store.tagOf]

theorem tag_const {v : NodeE} : BitVec.ofNat 8 (tagOf (.e v)) = 4#8 ↔ ∃ n us, v = .const n us := by
  cases v <;> simp [ConLecheX86.Prove.Store.tagOf]

theorem lo32_nat (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 0))).toNat = w.toNat % 2 ^ 32 := by
  simp [BitVec.toNat_setWidth]; omega

theorem lo32_eq (ws : List (BitVec 64)) (j : Nat) : (lo32 ws j).toNat = (ws.getD j 0#64).toNat % 2 ^ 32 := by
  simp [lo32, BitVec.toNat_setWidth]

theorem hi32_eq (ws : List (BitVec 64)) (j : Nat) : (hi32 ws j).toNat = (ws.getD j 0#64).toNat / 2 ^ 32 % 2 ^ 32 := by
  simp [hi32, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem memberIdx_not_const {st : Store} {names : List Handle} {lvls h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) (hnc : ¬∃ n us, v = .const n us) : cgMemberIdxP st names lvls h = none := by
  unfold cgMemberIdxP; rw [hv]
  split
  · rename_i n us he; cases he; exact absurd ⟨n, us, rfl⟩ hnc
  · rfl

theorem memberIdx_const {st : Store} {names : List Handle} {lvls h n us : Handle}
    (hv : st.viewE? h = some (.const n us)) :
    cgMemberIdxP st names lvls h = if us == lvls then names.findIdx? (· == n) else none := by
  unfold cgMemberIdxP; rw [hv]

theorem lo32_nat0 (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = w.toNat % 2 ^ 32 := by
  simp [BitVec.toNat_setWidth]; omega

theorem not_app_of {v : NodeE} (h : (BitVec.ofNat 8 (tagOf (.e v)) == 5#8) = false) : ∀ f a, v ≠ .app f a := by
  intro f a he; subst he; simp [ConLecheX86.Prove.Store.tagOf] at h

theorem not_const_of {v : NodeE} (h : (BitVec.ofNat 8 (tagOf (.e v)) == 4#8) = false) : ¬∃ n us, v = .const n us := by
  rintro ⟨n, us, rfl⟩; simp [ConLecheX86.Prove.Store.tagOf] at h

theorem ult32 {a b : BitVec 64} :
    ((BitVec.setWidth 32 a).ult (BitVec.setWidth 32 b) = true) ↔ a.toNat % 2 ^ 32 < b.toNat % 2 ^ 32 := by
  simp [BitVec.ult, BitVec.toNat_setWidth]

theorem ult32_false {a b : BitVec 64} :
    ((BitVec.setWidth 32 a).ult (BitVec.setWidth 32 b) = false) ↔ ¬ a.toNat % 2 ^ 32 < b.toNat % 2 ^ 32 := by
  rw [← ult32]; simp

theorem w32_nat {r : BitVec 64} (h : r.toNat < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = r.toNat := by
  rw [lo32_nat0]; omega

theorem eq32_nat {r : BitVec 64} {v : BitVec 32} (h : BitVec.setWidth 32 r = v) (hr : r.toNat < 2 ^ 32) :
    v.toNat = r.toNat := by
  rw [← h, BitVec.toNat_setWidth]; omega

theorem ne32_nat {r : BitVec 64} {v : BitVec 32} (h : (BitVec.setWidth 32 r == v) = false) (hr : r.toNat < 2 ^ 32) :
    v.toNat ≠ r.toNat := by
  intro he; apply absurd h
  have : BitVec.setWidth 32 r = v := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, he]; omega)
  simp [this]

end ConLecheX86.Prove.F11.Blk
