import ConLecheX86Text.Version30
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.FieldsF8
import ConLecheX86.F2.Compose.F8
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.Fill.StepF5
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.Hand.Lx.CtAtX

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.Hand.Compose.CtCalleesXC3

/-- **`CtAtX.CtCalleesX` at every entry image, at every `ro`**, from the contract of `inst_lparams_x` there. -/
theorem ctCalleesX_c3_ro {ro : Program} (V : ConLecheX86.F2.Compose.Views) :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ro] (i0 : ConLecheX86.Prove.Store.StoreTImg),
      (ConLecheX86.Hand.Lx.ilpXC
        (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0))).Meets 0
          (Kraken.Labels.label! "inst_lparams_x") →
      ConLecheX86.Hand.Lx.CtAtX.CtCalleesX
        (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) := by
  intro _ _ i0 h_ilpx
  obtain ⟨_, p_find⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_G6a1_env_find
  obtain ⟨_, p_ctty_get⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F8BMemo1_kr_ctty_get
  obtain ⟨_, p_ctval_get⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F8BMemo1_kr_ctval_get
  obtain ⟨_, p_ctty_put⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F8BPut1_kr_ctty_put
  obtain ⟨_, p_ctval_put⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Placed3.inf3t_F8BPut1_kr_ctval_put
  exact ConLecheX86.F2.Compose.Fill.StepF5.ctCallees_of_fields
    (ConLecheX86.F2.Compose.F8.allF8_of3 (ro := ro) V) h_ilpx p_find p_ctty_get p_ctval_get p_ctty_put
    p_ctval_put

end ConLecheX86.Hand.Compose.CtCalleesXC3
