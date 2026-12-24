import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Supply.GClosed
import ConLecheX86.F2.Compose.Bridge.DcBridgeAtM
import ConLecheX86.F2.Compose.Supply.GivenFClosed
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Compose.ValueM (MapAt mapAtOf viewsAt)
open ConLecheX86.F2.Compose.Supply.ArmsAtMap (armsAt)
open ConLecheX86.F2.Compose.Supply.RestIMc (Given InferAt DefeqAt)
open ConLecheX86.F2.Compose.Supply.GivenIMc (FRmAt HPsAt HTlAt)

namespace ConLecheX86.F2.Compose.Supply.GClosedK

/-- The pins' `inferDC` bridge at every map, from `hc3`. -/
theorem inferDC_bridge_of [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (hc3 : ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL)
    (P : MapAt) (n : Nat) (_ : InferAt P n) :
    (ConLecheX86.F2.Prove.F9.PinsC.inferDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "infer") :=
  ConLecheX86.F2.Compose.Bridge.DcBridgeAtM.inferDC_bridge_at P.M P.Lw P.is n
    (viewsAt P.M P.Lw P.is n).LR (hc3 P.M P.is (viewsAt P.M P.Lw P.is n))

/-- The pins' `defeqDC` bridge at every map, from `hc3`. -/
theorem defeqDC_bridge_of [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (hc3 : ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL)
    (P : MapAt) (n : Nat) (_ : DefeqAt P n) :
    (ConLecheX86.F2.Prove.F9.PinsC.defeqDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "defeq") :=
  ConLecheX86.F2.Compose.Bridge.DcBridgeAtM.defeqDC_bridge_at P.M P.Lw P.is n
    (viewsAt P.M P.Lw P.is n).LR (hc3 P.M P.is (viewsAt P.M P.Lw P.is n))

/-- **`g` with the bridges and the knot entries paid.** -/
theorem g_closedK [XHost]
    [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
    (hc3 : ∀ [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata]
      (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL)
    (ind_at : ∀ [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata] (P : MapAt) (n : Nat),
      FRmAt P n → HPsAt P n → HTlAt P n →
      (ConLecheX86.Prove.F9.Decl.kindC (armsAt P n).toIface (some 6)).Meets 0
        (Kraken.Labels.label! "ib_check_ind_decl"))
    (hps_at : ∀ (P : MapAt) (n : Nat), HPsAt P n)
    (htl_at : ∀ (P : MapAt) (n : Nat), HTlAt P n)
    (h64 : System.Platform.numBits = 64)
    (frm_at : ∀ (P : MapAt) (n : Nat), FRmAt P n) :
    ∀ a : CallArgs, Given (mapAtOf a) a.b.size :=
  ConLecheX86.F2.Compose.Supply.GClosed.g_closed
    (inferDC_bridge_of hc3) (defeqDC_bridge_of hc3) ind_at
    (fun a => ConLecheX86.F2.Compose.Supply.GivenFClosed.knot_entries_IMc hc3 a a.b.size)
    hps_at htl_at h64 frm_at

end ConLecheX86.F2.Compose.Supply.GClosedK
