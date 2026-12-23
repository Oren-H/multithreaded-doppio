import ConLecheX86.Prove.Kept.ModelPair
import ConLecheX86.F2.Model2.Memo2

open Kraken.X64

open ConLecheX86.Model X86WP.Heap ConLecheX86.Prove.Store ConLecheX86.Prove.Kept

namespace ConLecheX86.F2.Prove.Kept

/-- A unary write of the second form leaves the PAIR. -/
theorem PairRel.putURaw (L : Lim2) {s : RState} {p : PairImg} (hr : PairRel s p) (e : Bool) (sl : Slot)
    (k v : Handle) : PairRel (s.putURaw2 L e sl k v) p := by
  by_cases hp : e = false ∧ (sl = .whnfCore ∨ sl = .infer)
  · obtain ⟨rfl, rfl | rfl⟩ := hp
    · exact ⟨hr.ok, hr.lg, hr.sets, hr.big, hr.vals⟩
    · exact ⟨hr.ok, hr.lg, hr.sets, hr.big, hr.vals⟩
  · have he : s.putURaw2 L e sl k v = s.putURaw e sl k v := by
      cases e <;> cases sl <;> first | rfl | exact absurd ⟨rfl, by simp⟩ hp
    rw [he]
    exact hr.putURaw e sl k v

end ConLecheX86.F2.Prove.Kept
