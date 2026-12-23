import ConLecheX86Text.Version14
import ConLecheX86.Prove.F11.Blk.RbEndMs
import ConLecheX86.F2.Compose.Supply.RestIMc
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersSpec
import ConLecheX86.F2.Prove.F11.Drv.PassSpecE
import ConLecheX86.Hand.F2.Compose.TierF11MR
import ConLecheX86.Prove.F11.Blk.CtorGroupsC
import AsmRead
import X86WP.Loop.Tactic

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Compose.ValueM (MapAt mapAtOf viewsAt)
open ConLecheX86.F2.Compose.Supply.ArmsAtMap (armsAt)
open ConLecheX86.F2.Compose.Supply.CalleesMapC16 (WhnfAt)
open ConLecheX86.F2.Compose.Supply.RestIMc (Given InferAt DefeqAt InferLamAt)

namespace ConLecheX86.F2.Compose.Supply.GivenIMc

abbrev FRmAt (P : MapAt) (n : Nat) : Prop :=
  ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata] {k : Nat},
    XInfixAt ConLecheX86.Text.Version14.fn.ib_reduce_members k → ∀ (nd na nc nw ns np nq : Nat),
    (na ≤ nd ∧ nc ≤ nd ∧ nw ≤ nd ∧ nq ≤ nd ∧ ns ≤ nd ∧ np ≤ nd) → 80 ≤ nw → 40 ≤ nq →
    ConLecheX86.F2.Prove.F9.Arms.ccvNeed ≤ nc →
    ConLecheX86.F2.Prove.F11.Drv.ReduceMembers.PinsLaw
      (ConLecheX86.F2.Compose.TierM.tierOfMR P.M (viewsAt P.M P.Lw P.is n)) →
    (ConLecheX86.F2.Prove.F11.Drv.ReduceMembers.rmIC
      (ConLecheX86.F2.Compose.TierM.tierOfMR P.M (viewsAt P.M P.Lw P.is n)) nd).Meets 0
      (Kraken.Labels.label! "ib_reduce_members")

abbrev HPsAt (P : MapAt) (n : Nat) : Prop :=
  ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata] (W : ConLecheX86.F2.Prove.F7.KView)
    (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, X86WP.Heap.SepProp.NoRO
      (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
    (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView P.M (viewsAt P.M P.Lw P.is n).WL)
    (_hK : K = (ConLecheX86.F2.Compose.TierM.tierOfMR P.M (viewsAt P.M P.Lw P.is n)).K)
    (_hIt : I = (ConLecheX86.F2.Compose.TierM.tierOfMR P.M (viewsAt P.M P.Lw P.is n)).I), ∀ np : Nat,
    656 ≤ np → ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ np →
    (ConLecheX86.F2.Prove.F11.Drv.passICE (ConLecheX86.F2.Prove.F11.Drv.tierE W K I hI hN)
      (ConLecheX86.F2.Prove.F11.Drv.envLinkE W)
      (ConLecheX86.Prove.F11.Drv.PassRecG ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView)
      ConLecheX86.Prove.F11.Drv.TailPL
      (ConLecheX86.Prove.F11.Drv.PassPS ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView) np).Meets 0
      (Kraken.Labels.label! "ib_check_block_pass")

abbrev HTlAt (P : MapAt) (n : Nat) : Prop :=
  ∀ [XHost] [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata] (W : ConLecheX86.F2.Prove.F7.KView)
    (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false)
    (hN : ∀ S B x, X86WP.Heap.SepProp.NoRO
      (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
    (_hW : W = ConLecheX86.F2.Prove.View.WholeM.wholeKView P.M (viewsAt P.M P.Lw P.is n).WL)
    (_hK : K = (ConLecheX86.F2.Compose.TierM.tierOfMR P.M (viewsAt P.M P.Lw P.is n)).K)
    (_hIt : I = (ConLecheX86.F2.Compose.TierM.tierOfMR P.M (viewsAt P.M P.Lw P.is n)).I),
    ∀ (BK : ConLecheX86.Prove.F11.Drv.BlockRel),
    (∀ R0 b pa p block, BK R0 b pa p block →
      ConLecheX86.Prove.F11.G2.ShapeIn R0 b pa p ∧ ConLecheX86.Prove.F11.Tbl.NamesAgree p) → ∀ (nl : Nat),
    ConLecheX86.F2.Prove.F9.Arms.ccvNeed + 160 ≤ nl →
    (ConLecheX86.F2.Prove.F11.Drv.tailEC W K I hI hN
      (ConLecheX86.Prove.F11.Drv.PassRecG ConLecheX86.Prove.F11.Iota.FlagsAt.Forms.faView)
      ConLecheX86.Prove.F11.Drv.TailPL ConLecheX86.Prove.F11.Drv.TabsQV BK nl).Meets 0
      (Kraken.Labels.label! "ib_check_block_tail")

section

variable [XHost] [hH : HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata]
  (inferDC_bridge : ∀ (P : MapAt) (n : Nat), InferAt P n →
    (ConLecheX86.F2.Prove.F9.PinsC.inferDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "infer"))
  (defeqDC_bridge : ∀ (P : MapAt) (n : Nat), DefeqAt P n →
    (ConLecheX86.F2.Prove.F9.PinsC.defeqDCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "defeq"))
  (ind_at : ∀ [HostOf ConLecheX86.Text.Version14.code ConLecheX86.Text.Version14.rodata] (P : MapAt) (n : Nat),
    FRmAt P n → HPsAt P n → HTlAt P n →
    (ConLecheX86.Prove.F9.Decl.kindC (armsAt P n).toIface (some 6)).Meets 0
      (Kraken.Labels.label! "ib_check_ind_decl"))

include hH inferDC_bridge defeqDC_bridge ind_at

/-- **The record at ONE map**, each field by one citation of its producer. -/
theorem given_at (P : MapAt) (n : Nat) (whnf : WhnfAt P n) (infer0 : InferAt P n) (defeq0 : DefeqAt P n)
    (lam0 : InferLamAt P n)
    (f_rm : FRmAt P n) (h_ps : HPsAt P n) (h_tl : HTlAt P n) :
    Given P n where
  whnf := whnf
  infer0 := infer0
  defeq0 := defeq0
  lam0 := lam0
  hI := inferDC_bridge P n infer0
  hD := defeqDC_bridge P n defeq0
  ind := ind_at P n f_rm h_ps h_tl

theorem given_IMc
    (whnf : ∀ a : CallArgs, WhnfAt (mapAtOf a) a.b.size)
    (infer0 : ∀ a : CallArgs, InferAt (mapAtOf a) a.b.size)
    (defeq0 : ∀ a : CallArgs, DefeqAt (mapAtOf a) a.b.size)
    (lam0 : ∀ a : CallArgs, InferLamAt (mapAtOf a) a.b.size)
    (f_rm : ∀ a : CallArgs, FRmAt (mapAtOf a) a.b.size)
    (h_ps : ∀ a : CallArgs, HPsAt (mapAtOf a) a.b.size)
    (h_tl : ∀ a : CallArgs, HTlAt (mapAtOf a) a.b.size) :
    ∀ a : CallArgs, Given (mapAtOf a) a.b.size :=
  fun a => given_at inferDC_bridge defeqDC_bridge ind_at (mapAtOf a) a.b.size (whnf a) (infer0 a)
    (defeq0 a) (lam0 a) (f_rm a) (h_ps a) (h_tl a)

end


end ConLecheX86.F2.Compose.Supply.GivenIMc
