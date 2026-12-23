import ConLecheX86Text.Version14
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Supply.GivenIMc
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.Prove.F9.ArmX193
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR

open Kraken.X64

set_option autoImplicit false

namespace ConLecheX86.F2.Compose.Supply.GClosed

open X86WP (XHost)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Compose.ValueM (MapAt mapAtOf viewsAt)
open ConLecheX86.F2.Compose.Supply.ArmsAtMap (armsAt)
open ConLecheX86.F2.Compose.Supply.RestIMc (Given InferAt DefeqAt InferLamAt)
open ConLecheX86.F2.Compose.Supply.GivenIMc (FRmAt HPsAt HTlAt)

/-- **`hkind_IMc`'s `g`, as one theorem.** The instance binders are at theorem level, so this is cited whole at
the slot. -/
theorem g_closed [XHost]
    [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
    (inferDC_bridge : ∀ (P : MapAt) (n : Nat), InferAt P n →
      (ConLecheX86.F2.Prove.F9.PinsC.inferDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "infer"))
    (defeqDC_bridge : ∀ (P : MapAt) (n : Nat), DefeqAt P n →
      (ConLecheX86.F2.Prove.F9.PinsC.defeqDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "defeq"))
    (ind_at : ∀ [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata] (P : MapAt) (n : Nat),
      FRmAt P n → HPsAt P n → HTlAt P n →
      (ConLecheX86.Prove.F9.Decl.kindC (armsAt P n).toIface (some 6)).Meets 0
        (Kraken.Labels.label! "ib_check_ind_decl"))
    (knot_entries : ∀ a : CallArgs,
      ConLecheX86.F2.Compose.Supply.CalleesMapC16.WhnfAt (mapAtOf a) a.b.size ∧
        InferAt (mapAtOf a) a.b.size ∧ DefeqAt (mapAtOf a) a.b.size ∧ InferLamAt (mapAtOf a) a.b.size)
    (hps_at : ∀ (P : MapAt) (n : Nat), HPsAt P n)
    (htl_at : ∀ (P : MapAt) (n : Nat), HTlAt P n)
    (h64 : System.Platform.numBits = 64)
    (frm_at : ∀ (P : MapAt) (n : Nat), FRmAt P n) :
    ∀ a : CallArgs, Given (mapAtOf a) a.b.size :=
  ConLecheX86.F2.Compose.Supply.GivenIMc.given_IMc inferDC_bridge defeqDC_bridge ind_at
    (fun a => (knot_entries a).1) (fun a => (knot_entries a).2.1) (fun a => (knot_entries a).2.2.1)
    (fun a => (knot_entries a).2.2.2)
    (fun a => frm_at (mapAtOf a) a.b.size)
    (fun a => hps_at (mapAtOf a) a.b.size)
    (fun a => htl_at (mapAtOf a) a.b.size)

end ConLecheX86.F2.Compose.Supply.GClosed
