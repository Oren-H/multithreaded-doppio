import ConLecheX86.F2.Compose.Bridge.WantQ
import ConLecheX86.F2.Compose.F8
import ConLecheX86.F2.Compose.Bridge.KeptWholeViewM
import ConLecheX86.F2.Prove.View.Laws.InstancesM
import ConLecheX86.F2.Prove.Kept.LmGet

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View.WholeM (wholeKView)

namespace ConLecheX86.F2.Compose.Supply.ChainSupply

variable [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata] (M : LMap) (V : ConLecheX86.F2.Compose.Views)

/-- **`kr_x_get` at the memo of the kept forms, at the whole view**: nothing changes, and what is kept at an application is a lambda without open variables. -/
theorem chainGet_whole : ConLecheX86.F2.Prove.Head.ChainGet (wholeKView M V.WL) := by
  obtain ⟨_, p_lg⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_lm_get
  obtain ⟨_, p_xg⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_kr_x_get
  exact ConLecheX86.F2.Compose.Bridge.Kept.chainGet_meets p_xg (ConLecheX86.F2.Prove.Kept.LmGet.lm_get_meets_f2 p_lg) (ConLecheX86.F2.Compose.F8.f8_far_x (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.F8.kr_far_in3)
    (ConLecheX86.F2.Compose.Bridge.KeptM.wholeKeptKRelM M V.WL) (ConLecheX86.F2.Prove.View.InstancesM.wholeFreshEnvM M V.WL)

end ConLecheX86.F2.Compose.Supply.ChainSupply
