import ConLecheX86Text.Version30
import ConLecheX86.F2.Compose.Bridge.KnotTieM
import ConLecheX86.F2.Compose.Supply.RestIMc

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Compose.ValueM (MapAt mapAtOf viewsAt)

namespace ConLecheX86.F2.Compose.Supply.GivenFAt

/-- **`Given.whnf` from the knot's value at the call's map**. -/
theorem whnf_at [XHost] (P : MapAt) (n : Nat)
    (F : ConLecheX86.F2.Compose.KnotM.KnotFnsM P.M (viewsAt P.M P.Lw P.is n).WL) :
    ConLecheX86.F2.Compose.Supply.CalleesMapC16.WhnfAt P n :=
  ConLecheX86.F2.Compose.KnotM.whnf_at_fuelTop P.M _ F

/-- **`Given.infer0` from the knot's value at the call's map**. -/
theorem infer_at [XHost] (P : MapAt) (n : Nat)
    (F : ConLecheX86.F2.Compose.KnotM.KnotFnsM P.M (viewsAt P.M P.Lw P.is n).WL) :
    ConLecheX86.F2.Compose.Supply.RestIMc.InferAt P n :=
  ConLecheX86.F2.Compose.KnotM.infer_at_fuelTop P.M _ F

/-- **`Given.defeq0` from the knot's value at the call's map**. -/
theorem defeq_at [XHost] (P : MapAt) (n : Nat)
    (F : ConLecheX86.F2.Compose.KnotM.KnotFnsM P.M (viewsAt P.M P.Lw P.is n).WL) :
    ConLecheX86.F2.Compose.Supply.RestIMc.DefeqAt P n :=
  ConLecheX86.F2.Compose.KnotM.defeq_at_fuelTop P.M _ F

/-- `Given.lam0` from the knot's value at the call's map. -/
theorem lam_at [XHost] (P : MapAt) (n : Nat)
    (F : ConLecheX86.F2.Compose.KnotM.KnotFnsM P.M (viewsAt P.M P.Lw P.is n).WL) :
    ConLecheX86.F2.Compose.Supply.RestIMc.InferLamAt P n :=
  ConLecheX86.F2.Compose.Bridge.KnotArmsInferWM.lamKC_of _
    (ConLecheX86.F2.Compose.KnotM.infer_lam_at_fuelTop P.M _ F)

/-- **The four knot facts of `Given` at a `MapAt`**, from the knot's value there. -/
theorem knot_entries_at [XHost] (P : MapAt) (n : Nat)
    (F : ConLecheX86.F2.Compose.KnotM.KnotFnsM P.M (viewsAt P.M P.Lw P.is n).WL) :
    ConLecheX86.F2.Compose.Supply.CalleesMapC16.WhnfAt P n ∧
      ConLecheX86.F2.Compose.Supply.RestIMc.InferAt P n ∧
      ConLecheX86.F2.Compose.Supply.RestIMc.DefeqAt P n ∧
      ConLecheX86.F2.Compose.Supply.RestIMc.InferLamAt P n :=
  ⟨whnf_at P n F, infer_at P n F, defeq_at P n F, lam_at P n F⟩

theorem knot_entries_IMc [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version30.code ConLecheX86.Text.Version30.rodata]
    (hF : ∀ (P : MapAt) (n : Nat),
      ConLecheX86.F2.Compose.KnotM.KnotFnsM P.M (viewsAt P.M P.Lw P.is n).WL)
    (a : CallArgs) (n : Nat) :
    ConLecheX86.F2.Compose.Supply.CalleesMapC16.WhnfAt (mapAtOf a) n ∧
      ConLecheX86.F2.Compose.Supply.RestIMc.InferAt (mapAtOf a) n ∧
      ConLecheX86.F2.Compose.Supply.RestIMc.DefeqAt (mapAtOf a) n ∧
      ConLecheX86.F2.Compose.Supply.RestIMc.InferLamAt (mapAtOf a) n :=
  knot_entries_at (mapAtOf a) n (hF (mapAtOf a) n)

end ConLecheX86.F2.Compose.Supply.GivenFAt
