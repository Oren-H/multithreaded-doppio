import ConLecheX86.Prove.Kept.ModelX
import ConLecheX86.F2.Model2.Memo2

open Kraken.X64

open ConLecheX86.Model X86WP.Heap ConLecheX86.Prove.Store ConLecheX86.Prove.Kept

namespace ConLecheX86.F2.Prove.Kept

/-- **`kr_x_put`'s write is the model's X-record put** (second form: `putURaw2 L`). -/
theorem XRel.putK (L : Lim2) {s : RState} {t : XImg} (hr : XRel s t) {e : Bool} {f h k v : Nat} (hh : h < 2 ^ 32)
    (h0 : h ≠ 0) (hk : XImg.xslot e f = some k) (hv0 : v ≠ 0) (hv : v < 2 ^ 32) :
    XRel (s.putURaw2 L e (slotOfF f) h v) (t.putK k h v) := by
  cases e
  · have hf : f = 0 ∨ f = 1 := by
      delta XImg.xslot at hk
      by_cases h0 : f = 0
      · exact Or.inl h0
      · by_cases h1 : f = 1
        · exact Or.inr h1
        · simp [h0, h1] at hk
    rcases hf with rfl | rfl
    · exact hr.putK hh h0 hk hv0 hv
    · exact hr.putK hh h0 hk hv0 hv
  · exact hr.putK hh h0 hk hv0 hv

/-- A T1 or T2 write of the second form leaves the X-records. -/
theorem XRel.putT (L : Lim2) {s : RState} {t : XImg} (hr : XRel s t) (sl : Slot)
    (hsl : sl = .infer ∨ sl = .whnfCore) (h v : Handle) : XRel (s.putURaw2 L false sl h v) t := by
  rcases hsl with rfl | rfl
  · exact ⟨hr.ok, hr.inv, hr.lg, hr.limit, hr.top, hr.rlim, hr.size, hr.map, hr.big, hr.two, hr.twoNe, hr.off⟩
  · exact ⟨hr.ok, hr.inv, hr.lg, hr.limit, hr.top, hr.rlim, hr.size, hr.map, hr.big, hr.two, hr.twoNe, hr.off⟩

end ConLecheX86.F2.Prove.Kept
