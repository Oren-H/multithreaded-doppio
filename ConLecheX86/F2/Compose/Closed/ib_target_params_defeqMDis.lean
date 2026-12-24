import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Closed.ib_target_params_defeqM
import ConLecheX86.F2.Compose.Bridge.RfvKCallees
import ConLecheX86.F2.Compose.Closed.ib_replace_fvars

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Closed.ib_target_params_defeqMDis

open ConLecheX86.F2.Compose.Closed (RfvCalleesKnotF2 RfvVKeepF2 IbReplaceFvarsClosedF2)

theorem rfvCallees_knot_holds [XHost] : RfvCalleesKnotF2 := by
  intro _ V dm st0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  exact ConLecheX86.F2.Compose.Bridge.RfvK.rfvCallees_knot (V := V) (dm := dm) st0
    a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13

theorem rfvV_keep_holds [XHost] : RfvVKeepF2 := by
  intro vi0 st0
  exact ConLecheX86.F2.Compose.Bridge.RfvK.rfvV_keep vi0 st0

theorem ib_replace_fvars_closed_holds [XHost] : IbReplaceFvarsClosedF2 := by
  intro _ code ro _ P_ww k hk W dm dd h_app h_lam h_pi h_keep h_let h_proj h_sort h_const h_fvar h_lzero h_appN
    h_decl h_dm
  exact ConLecheX86.F2.Compose.Closed.ib_replace_fvars_closed (code := code) (ro := ro) (k := k) P_ww hk W dm dd
    h_app h_lam h_pi h_keep h_let h_proj h_sort h_const h_fvar h_lzero h_appN h_decl h_dm

end ConLecheX86.F2.Compose.Closed.ib_target_params_defeqMDis
