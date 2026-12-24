import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.F2.Compose.ValueViewsMText

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full full_is)
open ConLecheX86.Prove.F9.ClCheck (Lof)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (mapOf ElOK mapOf_is)

namespace ConLecheX86.F2.Compose.ValueM

/-- **The interface at a call**: `imAt` at the map the call is read at and the call's input length. -/
noncomputable def IM [XHost] (a : CallArgs) : ConLecheX86.Prove.F9.Decl.Iface :=
  imAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size

/-- `IM a` unfolded: `imAt` at the call's `MapAt` and input length. -/
theorem IM_eq [XHost] (a : CallArgs) :
    IM a = imAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size := rfl

/-- **`IM` with the call first**: the same values, `IMc a = IM a` under every host. -/
noncomputable abbrev IMc : CallArgs → ∀ [XHost], ConLecheX86.Prove.F9.Decl.Iface := fun a => IM a

end ConLecheX86.F2.Compose.ValueM
