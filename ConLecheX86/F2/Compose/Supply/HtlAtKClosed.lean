import ConLecheX86Text.Version26
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Compose.Supply.HtlAtKC
import ConLecheX86.F2.Compose.Supply.HtlAtKGen
import ConLecheX86.F2.Compose.Closed.FieldsAgreeS

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.ValueM (MapAt)

namespace ConLecheX86.F2.Compose.Supply.HtlAtKClosed

/-- **`htl_at` of `g_closedK` from the knot `hc3` alone.** -/
theorem htl_at_closed
    (hc3 : ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL) :
    ∀ (P : MapAt) (n : Nat), ConLecheX86.F2.Compose.Supply.GivenIMc.HTlAt P n :=
  ConLecheX86.F2.Compose.Supply.HtlAtKC.htl_atKC hc3
    (@ConLecheX86.F2.Compose.Supply.HtlAtKGen.genRec_K
      @ConLecheX86.F2.Compose.Closed.FieldsAgreeS.fieldsAgree_closed)

end ConLecheX86.F2.Compose.Supply.HtlAtKClosed
