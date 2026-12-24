import ConLecheX86.Hand.Kept.FrPwm
import ConLecheX86.F2.Prove.Kept.PwmPut

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.Prove.Store (SideImg SideOK)
open ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.Kept (SX sidePut sideWord)
open ConLecheX86.F2.Prove.Kept.PwmPut (PwmOK)
open ConLecheX86.Hand.Kept.PwRun (PwRun)
open ConLecheX86.F2.Prove.Kept.SideViewPut (slot_set word_key word_val)

namespace ConLecheX86.Hand.Kept.FrPwm

/-- The slots after a write of `sideWord h v` at slot `j`: each occupied one is valid. -/
theorem slots_fill {fe : EnvV} {σ : RState} {f : Img} {h v j c : Nat} {bs : List (BitVec 32)} (hh : h < 2 ^ 32) (hv : v < 2 ^ 32)
    (hj : j < f.slots.length) (hold : ∀ i, i < f.n → f.slot i ≠ 0 → PwRun fe σ (f.key i) (f.val i))
    (hr : PwRun fe σ h v) :
    ∀ i, i < f.n → ({ f with slots := f.slots.set j (sideWord h v), count := c, bits := bs } : SideImg).slot i ≠ 0 →
      PwRun fe σ (({ f with slots := f.slots.set j (sideWord h v), count := c, bits := bs } : SideImg).key i)
        (({ f with slots := f.slots.set j (sideWord h v), count := c, bits := bs } : SideImg).val i) := by
  intro i hi hs
  have hsl := slot_set (bs := bs) f j (sideWord h v) c i hj
  show PwRun fe σ ((({ f with slots := f.slots.set j (sideWord h v), count := c, bits := bs } : SideImg).slot i).toNat % 2 ^ 32)
    ((({ f with slots := f.slots.set j (sideWord h v), count := c, bits := bs } : SideImg).slot i).toNat / 2 ^ 32)
  rw [hsl] at hs ⊢
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]
    rw [word_key hh hv, word_val hh hv]
    exact hr
  · simp only [hij, ↓reduceIte] at hs ⊢
    exact hold i hi hs

/-- **A put of a valid slot keeps the clause**: `h` a key `0 < h < 2 ^ 32`, `v < 2 ^ 32` its value, valid at the
state. -/
theorem OK.put {fe : EnvV} {σ : RState} {f : Img} {h v : Nat} (hok : OK fe σ f) (hr : PwRun fe σ h v)
    (h0 : h ≠ 0) (hh : h < 2 ^ 32) (hv : v < 2 ^ 32) : OK fe σ (sidePut f h v) := by
  refine ⟨hok.1.put h0 hh hv, ?_⟩
  have hjl : (SX f).stop h < f.slots.length := by
    rw [hok.1.side.len]; exact XImg.stop_lt (SX f) h
  by_cases hz : f.slot ((SX f).stop h) = 0#64
  · by_cases hcl : f.count < f.limit
    · rw [ConLecheX86.F2.Prove.Kept.SP.sidePut_new f hz hcl]
      exact slots_fill (c := f.count + 1) (bs := ConLecheX86.Prove.Store.setBit f.bits h) hh hv hjl hok.2 hr
    · rw [ConLecheX86.F2.Prove.Kept.SP.sidePut_full f hz hcl]; exact hok.2
  · rw [ConLecheX86.F2.Prove.Kept.SP.sidePut_hit f hz]
    exact slots_fill (c := f.count) (bs := ConLecheX86.Prove.Store.setBit f.bits h) hh hv hjl hok.2 hr

end ConLecheX86.Hand.Kept.FrPwm
