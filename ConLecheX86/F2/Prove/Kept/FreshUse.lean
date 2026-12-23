import ConLecheX86.F2.Prove.Kept.TypePutC

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Kept.Fresh (freshStore)
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs FreshWords)
open ConLecheX86.F2.Prove.Kept.TypePut (FreshOK)
open ConLecheX86.F2.Prove.Kept (nres)

namespace ConLecheX86.F2.Prove.Kept.FreshUse

/-- One call of `kr_fresh` at `h` from `(st, img)` to `(st', img')`, as `freshC`'s post states it. -/
def FStep (st : Store) (V : EnvV) (img : StoreImg2) (h : Nat) (st' : Store)
    (img' : StoreImg2) : Prop :=
  freshStore st V h = some st' ∧ StoreImgOK2 st' img' ∧ FreshWords st img img'

/-- **What the second call needs** (`pm_put`: `kr_fresh(a)`, then `kr_fresh(b)` on the refreshed image): the
arguments at `b` on the store and image after the first call. A hypothesis of `pm_put`'s theorem. -/
def FreshNext : Prop :=
  ∀ (x : FArgs) (b : Nat) (st1 : Store) (img1 : StoreImg2), FreshOK x → (x.st.decodeE b).isSome →
    FStep x.st x.V x.img x.h st1 img1 → FreshOK { x with st := st1, img := img1, h := b }

/-- `FreshOK` at another key of the same store. -/
theorem freshOK_at {x : FArgs} {b : Nat} (hx : FreshOK x) (hb : (x.st.decodeE b).isSome) :
    FreshOK { x with h := b } := by
  obtain ⟨f1, -, f3, f4, f5, f6, f7⟩ := hx
  exact ⟨f1, hb, f3, f4, f5, f6, f7⟩

/-- Bit 10 of a unit with bit 10 cleared. -/
theorem nres_clear (w : BitVec 32) : (w &&& ~~~1024#32).toNat / 1024 % 2 = 0 := by
  have h : (w &&& ~~~1024#32).getLsbD 10 = false := by
    simp
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq] at h
  have : (w &&& ~~~1024#32).toNat / 2 ^ 10 % 2 ≠ 1 := by simpa using h
  have : (w &&& ~~~1024#32).toNat / 2 ^ 10 % 2 < 2 := Nat.mod_lt _ (by decide)
  show (w &&& ~~~1024#32).toNat / 2 ^ 10 % 2 = 0
  omega

/-- **`kr_fresh` only clears R bits**: a bit clear before its call is clear after. -/
theorem nres_mono {st : Store} {img img' : StoreImg2} (hw : FreshWords st img img') {j : Nat}
    (hj : nres img.us j = false) : nres img'.us j = false := by
  rcases hw.2.2 j with h | ⟨-, h⟩
  · simp only [nres] at hj ⊢; rw [h]; exact hj
  · simp only [nres]; rw [h, nres_clear]; decide

end ConLecheX86.F2.Prove.Kept.FreshUse
