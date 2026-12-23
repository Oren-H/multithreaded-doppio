import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Copies.DKXF11
import ConLecheX86.F2.Compose.TierF11
import ConLecheX86.F2.Prove.F11.EnvKeepRead
import ConLecheX86.Hand.F2.Compose.TierF11R
import ConLecheX86.Hand.Prove.F11.CcvAtKeepR2

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.KeepsFlagsTheTier

abbrev BodiesKeepM3F2 : Prop :=
  ∀ (L : Lim2) (fe : EnvV), ConLecheX86.Prove.F11.EnvKeepRead.Knot.BodiesKeep (knotBodiesF2 L fe)

variable [XHost]

theorem bodiesKeep_m3 (bodiesKeep_m3Bodies : BodiesKeepM3F2) (L2 : Lim2) (fe : EnvV) :
    ConLecheX86.Prove.F11.EnvKeepRead.Knot.BodiesKeep (knotBodiesF2 L2 fe) :=
  bodiesKeep_m3Bodies L2 fe

theorem keepsFlags_theTier (bodiesKeep_m3Bodies : BodiesKeepM3F2) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) :
    ConLecheX86.Prove.F11.DeclKeepA.KeepsFlagsF2 (ConLecheX86.F2.Compose.Tier.theTierR L) := by
  refine ⟨fun fe n e => ?_, fun fe cv a b c σ v σ' h =>
    ConLecheX86.Prove.F11.KeepsFlagsTier.ccvAt_keeps_knotCoreF2R L2 (ConLecheX86.F2.Compose.Tier.theColdM3 L2)
      (fun fe => ConLecheX86.F2.Prove.F11.EnvKeepRead.Knot.knotH_keeps L2 fe
        (bodiesKeep_m3 bodiesKeep_m3Bodies L2 fe) knotFuel false) fe cv a b c σ v σ' h⟩
  have h : ConLecheX86.Prove.F11.EnvKeepRead.Knot.KnotKeeps
      ((ConLecheX86.F2.Compose.Tier.theTierR L).K fe n e) :=
    ConLecheX86.F2.Prove.F11.EnvKeepRead.Knot.knotH_keeps L2 fe (bodiesKeep_m3 bodiesKeep_m3Bodies L2 fe) n e
  exact ⟨fun d hh σ r σ' hr => h.infer d hh σ σ' r hr,
    fun d a b σ r σ' hr => h.defeq d a b σ σ' r hr,
    fun d hh σ r σ' hr => h.whnf d hh σ σ' r hr⟩

theorem keepsFlags_tierOf (bodiesKeep_m3Bodies : BodiesKeepM3F2) (V : ConLecheX86.F2.Compose.Views) :
    ConLecheX86.Prove.F11.DeclKeepA.KeepsFlagsF2 (ConLecheX86.F2.Compose.Tier.tierOfR V) :=
  keepsFlags_theTier bodiesKeep_m3Bodies V.WL

end ConLecheX86.F2.Compose.KeepsFlagsTheTier
