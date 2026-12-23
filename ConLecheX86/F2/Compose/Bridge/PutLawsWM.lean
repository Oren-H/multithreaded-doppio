import ConLecheX86.F2.Prove.View.Laws.PutLaws
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Prove.View.WholeM

open Kraken.X64

namespace ConLecheX86.F2.Compose.Bridge.PutLawsWM

open ConLecheX86.F2.Prove.F7 (KView)
open ConLecheX86.F2.Compose.Bridge.Kept (PutLaws)
open ConLecheX86.F2.Prove.View (WholeLaws law_t_put law_env_put)

variable [X86WP.XHost]

/-- **`PutLaws` at the whole view over the map.** -/
theorem putLawsWholeM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : WholeLaws L2) :
    PutLaws (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) :=
  ⟨fun h hok hok' hp => law_t_put h hok hok' hp, fun h hok hok' hp => law_env_put h hok hok' hp⟩

/-- **`PutLaws` at the whole view over the map with the environment image** (`KView.withEnv`). -/
theorem putLawsWithEnvM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2}
    (L : WholeLaws L2) :
    PutLaws (KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) :=
  ⟨fun h hok hok' hp => law_t_put h hok hok' hp, fun h hok hok' hp => law_env_put h hok hok' hp⟩

end ConLecheX86.F2.Compose.Bridge.PutLawsWM
