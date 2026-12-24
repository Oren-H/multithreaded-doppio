import ConLecheX86.F2.Prove.F7.DefeqStated
import ConLecheX86Text.Version29
import ConLecheX86.F2.Compose.Supply.GivenFAt
import ConLecheX86.F2.Prove.F7.KnotWc
import ConLecheX86.F2.Prove.Head.KnotB

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Compose.ValueM (MapAt mapAtOf viewsAt)

namespace ConLecheX86.F2.Compose.Supply.GivenFClosed

theorem knotFns_at [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
    (hc3 : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL)
    (P : MapAt) (n : Nat) :
    ConLecheX86.F2.Compose.KnotM.KnotFnsM P.M (viewsAt P.M P.Lw P.is n).WL :=
  hc3 P.M P.is (viewsAt P.M P.Lw P.is n)

/-- **Per call, `Given`'s three knot entries** from `hc3`. -/
theorem knot_entries_IMc [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]
    (hc3 : ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb →
      ∀ V : ConLecheX86.F2.Compose.Views, ConLecheX86.F2.Compose.KnotM.KnotFnsM M V.WL)
    (a : CallArgs) (n : Nat) :
    ConLecheX86.F2.Compose.Supply.CalleesMapC16.WhnfAt (mapAtOf a) n ∧
      ConLecheX86.F2.Compose.Supply.RestIMc.InferAt (mapAtOf a) n ∧
      ConLecheX86.F2.Compose.Supply.RestIMc.DefeqAt (mapAtOf a) n ∧
      ConLecheX86.F2.Compose.Supply.RestIMc.InferLamAt (mapAtOf a) n :=
  ConLecheX86.F2.Compose.Supply.GivenFAt.knot_entries_IMc (knotFns_at hc3) a n

abbrev HdbodyM [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (V : ConLecheX86.F2.Compose.Views) : Prop :=
  ∀ f : Nat, 1 ≤ f → ConLecheX86.F2.Prove.F7.KnotBelow (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL)
      (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) (f + 1) →
    (ConLecheX86.F2.Prove.F7.V13.armNeC (ConLecheX86.F2.Compose.Bridge.KnotArmsM.KV M V.WL)
      (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2)
      (ConLecheX86.F2.Prove.F7.DefeqStated.bodyU (ConLecheX86.F2.Prove.Head.UWm V.L2)) f).Meets 0
      (Kraken.Labels.label! "defeq_body")

end ConLecheX86.F2.Compose.Supply.GivenFClosed
