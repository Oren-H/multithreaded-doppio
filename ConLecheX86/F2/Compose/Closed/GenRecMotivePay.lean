import ConLecheX86.F2.Compose.Closed.GenRecM
import ConLecheX86.F2.Compose.Closed.G3MotiveM

open Kraken.X64

set_option autoImplicit false

namespace ConLecheX86.F2.Compose.Closed.GenRecMotivePay

theorem h_motive_paid : ConLecheX86.F2.Compose.Closed.GenRecM.motive_S := by
  intro _ ro _ M Lb hM V nd nm nM hnm hnM hnd h80 hslack
  exact ConLecheX86.F2.Compose.Closed.G3M.gen_motive_ty_closed_c3M (ro := ro) M hM V nd nm nM
    hnm hnM hnd h80 hslack

theorem h_grtTy_paid : ConLecheX86.F2.Compose.Closed.GenRecM.grtTy_S := by
  intro _ ro _ M Lb hM V nd hnd
  exact ConLecheX86.F2.Compose.Closed.G3M.ib_class_gen_rec_ty_c3M (ro := ro) M hM V nd hnd

end ConLecheX86.F2.Compose.Closed.GenRecMotivePay
