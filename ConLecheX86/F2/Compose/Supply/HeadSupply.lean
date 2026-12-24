import ConLecheX86.F2.Prove.F7.RnViewM
import ConLecheX86.Compose.HostOf
import ConLecheX86.Compose.Bridge.KeptDefs
import ConLecheX86.Prove.F7.WhnfCoreLemmas
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F7.Infer.T1InlineK
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.DefeqC
import ConLecheX86.F2.Prove.F7.Infer.Entry
import ConLecheX86.Hand.Prove.F7.InferNio
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KnotWc
import ConLecheX86.F2.Prove.F7.PartKnotWcM
import ConLecheX86.F2.Prove.F7.WhnfMeets2
import ConLecheX86.Hand.Prove.F7.WhnfCoreUaC
import ConLecheX86.F2.Prove.F7.DefeqEntry
import ConLecheX86.F2.Prove.F7.Infer.EntryMeets2
import ConLecheX86.F2.Prove.F7.DefeqE
import ConLecheX86.F2.Compose.Bridge.KeptWholeViewM
import ConLecheX86.Hand.Compose.DefeqPairKept
import ConLecheX86.Hand.Compose.DefeqPairPutKept
import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.F7.WhnfCore

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model

namespace ConLecheX86.F2.Compose.Supply.HeadSupply

section Slots

variable {L2 : Lim2} (C : EnvV → Bool → KnotH → ConLecheX86.Link.Head.WmFns) (dq : EnvV → Bool → KnotH → Nat → Handle → Handle → RM Bool)

/-- `infer`'s two bodies are the ones without the machine. -/
theorem head_infer_bodies : ∀ fe, (ConLecheX86.Link.Head.headBodiesF2 L2 C fe ConLecheX86.F2.Prove.Head.rawF (dq fe)).infer = ConLecheX86.F2.Prove.Head.inferB L2 fe ∧
    (ConLecheX86.Link.Head.headBodiesF2 L2 C fe ConLecheX86.F2.Prove.Head.rawF (dq fe)).inferIO = inferIOBF2 fe :=
  fun _ => ⟨rfl, rfl⟩

theorem head_defeq_slot : ∀ fe f e d a b, (ConLecheX86.F2.Prove.Head.headKnot L2 C dq fe (f + 1) e).defeq d a b =
    memoB fe e (fun d a b => ConLecheX86.Model.movedHF2 fe e d a b (dq fe e (ConLecheX86.F2.Prove.Head.headKnot L2 C dq fe f e) d a b)) d a b := by
  intro fe f e d a b
  cases e <;> rfl

/-- `defeqE` is `defeq` in the eager tower. -/
theorem head_defeqE : ∀ fe n e d a b, (ConLecheX86.F2.Prove.Head.headKnot L2 C dq fe n e).defeqE d a b =
    (ConLecheX86.F2.Prove.Head.headKnot L2 C dq fe n true).defeq d a b := by
  intro fe n e d a b
  cases n <;> cases e <;> rfl

end Slots

/-- **What `infer` stands on at the whole view over a map**: the four stack bounds, the four kept tables' contracts, and what `infer`'s own probe and put of the table
of kept types read. -/
def InferOutH [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) : Prop :=
  ∃ ngt npt ngx npx : Nat, ngt + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    npt + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    ngx + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧ npx + 512 ≤ ConLecheX86.Prove.F7.cStackSlack ∧
    (ConLecheX86.F2.Prove.F7.Infer.Entry.typeGetK
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M L))
        (fun fe e => ConLecheX86.Model.probeU fe e .infer) ngt).Meets 0 (Kraken.Labels.label! "kr_type_get") ∧
    (ConLecheX86.F2.Prove.F7.Infer.Entry.typePutK
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M L))
        (fun fe e => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L2 fe e .infer) npt).Meets 0
      (Kraken.Labels.label! "kr_type_put") ∧
    (ConLecheX86.F2.Prove.F7.Infer.Entry.xGetK
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M L))
        ConLecheX86.Compose.Bridge.Kept.xProbe ngx).Meets 0 (Kraken.Labels.label! "kr_x_get") ∧
    (ConLecheX86.F2.Prove.F7.Infer.Entry.xPutK
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M L))
        (fun fe e f h v => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L2 fe e
          (ConLecheX86.Compose.Bridge.Kept.xSlot e f) h v) npx).Meets 0 (Kraken.Labels.label! "kr_x_put") ∧
    ConLecheX86.F2.Prove.F7.Infer.Entry.T1InlineK
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M L))
        (fun fe e => ConLecheX86.Model.probeU fe e .infer) ∧
    ConLecheX86.F2.Prove.F7.Infer.Entry.T1PutInline
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M L))
        (fun fe e => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L2 fe e .infer) ∧
    (ConLecheX86.F2.Prove.Kept.KrFarX.farC 1536#64 1544#64).Meets 56 (Kraken.Labels.label! "kr_far_t1m") ∧
    (ConLecheX86.F2.Prove.F7.Infer.Entry.wantGetK
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M L)) ngx).Meets 0 (Kraken.Labels.label! "kr_x_get") ∧
    (ConLecheX86.F2.Prove.F7.Infer.Entry.wantPutK
        (ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.F7.KnotWcM.WcM M L)) npx).Meets 0 (Kraken.Labels.label! "kr_x_put")

end ConLecheX86.F2.Compose.Supply.HeadSupply
