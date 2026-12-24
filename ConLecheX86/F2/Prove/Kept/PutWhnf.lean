import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Memo3

namespace ConLecheX86.F2.Prove.Kept

open ConLecheX86.Model

theorem putWhnfM_eq (L : Lim2) (fe : EnvV) (eager : Bool) (k v : Handle) : putWhnfM fe eager k v = putUMF2 L fe eager .whnf k v := by
  unfold putWhnfM putUMF2
  congr 1; funext _; congr 1; funext s
  unfold RState.putUF2
  cases eager <;> simp [RState.putURaw2, RState.putURaw, Slot.kept]

end ConLecheX86.F2.Prove.Kept
