import ConLecheX86.F2.Compose.Closed.GenRecM
import ConLecheX86.F2.Compose.Closed.G3MinorM

open Kraken.X64

set_option autoImplicit false

namespace ConLecheX86.F2.Compose.Closed.GenRecMinorPay

theorem h_minor_paid : ConLecheX86.F2.Compose.Closed.GenRecM.minor_S := by
  intro _ ro _ M Lb hM V nd hnd
  exact ConLecheX86.F2.Compose.Closed.G3M.minor_ty_closed_c3M (ro := ro) M hM V nd hnd

end ConLecheX86.F2.Compose.Closed.GenRecMinorPay
