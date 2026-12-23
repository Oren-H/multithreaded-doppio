import ConLecheX86Text.Version14
import ConLecheX86.F2.Compose.Supply.SgGatesAt
import ConLecheX86.F2.Compose.Closed.HkindIMc
import ConLecheX86.F2.Compose.Supply.SuppliedC16
import ConLecheX86.F2.Compose.Supply.InferBridgeAt
import ConLecheX86.F2.Compose.Supply.RestIMcDefeq
import ConLecheX86.F2.Compose.Supply.MkLZeroAt
import ConLecheX86.F2.Compose.Supply.LvlEquivBridge
import ConLecheX86.F2.Compose.Supply.NatOpAt
import ConLecheX86.F2.Compose.Supply.ByteOpAt
import ConLecheX86.F2.Compose.Supply.ReducePinAt
import ConLecheX86.F2.Compose.Supply.DivModAtE

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.Closed.HkindIMc (RO)
open ConLecheX86.F2.Compose.ValueM (mapAtOf)

namespace ConLecheX86.F2.Compose.Supply.DeclStepOf

/-- **`decl_kind` at every call**, from the two facts. -/
theorem hkind_of
    (hkeep : ∀ [XHost] (V : ConLecheX86.F2.Compose.Views),
      ConLecheX86.F2.Prove.F9.Arms.KeepsDeclR (ConLecheX86.F2.Prove.F9.Arms.Whole.armsWhole V.O V.LR))
    (g : ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code RO], ∀ a : CallArgs, RestIMc.Given (mapAtOf a) a.b.size) :
    ∀ (a : CallArgs), ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code RO],
      (ConLecheX86.Prove.F9.ArmX.kindXC (ConLecheX86.F2.Compose.ValueM.IMc a) none).Meets 0
        (Kraken.Labels.label! "decl_kind") :=
  ConLecheX86.F2.Compose.Closed.HkindIMc.hkind_IMc
    hkeep
    (SuppliedC16.supplied (ro := RO))
    InferBridgeAt.infer_bridge_top
    RestIMcDefeq.defeq_bridge_closedH
    MkLZeroAt.mkLZero_bridge
    LvlEquivBridge.lvlEquiv_bridge_at_map
    NatOpAt.natOp_at_top
    (fun P n hD => ByteOpAt.byteOp_at_host (ro := RO) P n hD)
    (fun P n hI hD => SgGatesAt.ofListCR_at (ro := RO) P n hI hD)
    ReducePinAt.reducePin_at_binder
    (DivModAtE.divMod_at_e (ro := RO))
    g

/-- **`decl_gate` at every call**, from the two facts. -/
theorem hgate_of
    (hkeep : ∀ [XHost] (V : ConLecheX86.F2.Compose.Views),
      ConLecheX86.F2.Prove.F9.Arms.KeepsDeclR (ConLecheX86.F2.Prove.F9.Arms.Whole.armsWhole V.O V.LR))
    (g : ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code RO], ∀ a : CallArgs, RestIMc.Given (mapAtOf a) a.b.size) :
    ∀ (a : CallArgs), ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata],
      (ConLecheX86.Prove.F9.ArmX.gateXC (ConLecheX86.F2.Compose.ValueM.IMc a)).Meets 0
        (Kraken.Labels.label! "decl_gate") := fun a _ _ =>
  SgGatesAt.declGate_IMc (ro := RO) a (g a).hI (g a).hD (hkind_of hkeep g a)

end ConLecheX86.F2.Compose.Supply.DeclStepOf
