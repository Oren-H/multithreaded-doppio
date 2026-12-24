import ConLecheX86Text.Version30
import ConLecheX86.F2.Compose.Closed.FieldSortsC3M
import ConLecheX86.F2.Compose.Closed.F4Levels
import ConLecheX86.F2.Compose.Closed.lvl_leq
import ConLecheX86.F2.Compose.Bridge.WTgParts
import ConLecheX86.F2.Compose.BridgeF4
import ConLecheX86.F2.Prove.View.Laws.LKeep
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.Hand.Prove.Lvl.LlqLiftLeq
import ConLecheX86.F2.Compose.Placed3.New

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Mech X86WP.Heap SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose (Views)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Model (Lim2)

namespace ConLecheX86.F2.Compose.Closed.FieldSortsC3MPaid

theorem fieldSortsG_c3M :
    ∀ [XHost] {ro : Program} [HostOf ConLecheX86.Text.Version30.code ro] (M : LMap) (_V : Views)
      {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
      (_hTV : T.V = ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M L) (c nd : Nat) (_hnd : 80 + c ≤ nd) (_h48 : 48 ≤ c)
      (_hin : (ConLecheX86.F2.Prove.F7.inferC T.V T.K ConLecheX86.Model.knotFuel).Meets 0
        (Kraken.Labels.label! "infer"))
      (_hes : (ConLecheX86.F2.Prove.F11.ensureSortKC T c).Meets 0 (Kraken.Labels.label! "ensure_sort")),
      (ConLecheX86.F2.Prove.F11.Leaf.fieldSortsG T nd).Meets 0 (Kraken.Labels.label! "ib_field_sorts") := by
  intro _ ro _ M V L2 L T hTV c nd hnd h48 hin hes
  exact ConLecheX86.F2.Compose.Closed.FieldSortsC3M.fieldSortsG_c3M (ro := ro)
    M V L T hTV c nd hnd h48 hin hes

end ConLecheX86.F2.Compose.Closed.FieldSortsC3MPaid
