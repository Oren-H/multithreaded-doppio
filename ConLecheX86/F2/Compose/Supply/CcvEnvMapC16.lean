import ConLecheX86Text.Version37
import ConLecheX86.Carry.Tie
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Prove.F9.UcCode
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Compose.ValueFamilyM
import ConLecheX86.F2.Compose.ValueViewsM
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.F9.CrBin
import ConLecheX86.F2.Prove.F9.CrNames
import ConLecheX86.F2.Prove.F9.UcTopCuts
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Mech.CallRoom
import X86WP.Heap.Extra
import ConLecheX86.Prove.Kit.Atoms
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.CrCode
import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.F9.UcCrForm
import ConLecheX86.F2.Prove.F9.UcSpec
import ConLecheX86.F2.Prove.F9.UcTopSpec
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Prove.F9.UcGo
import ConLecheX86.F2.Prove.F9.UcCuts
import ConLecheX86.Prove.F9.UcFacts
import ConLecheX86.Prove.F9.UcShape
import ConLecheX86.F2.Prove.F9.UcCall
import ConLecheX86.F2.Prove.F9.UcOut
import X86WP.Heap.Store
import ConLecheX86.F2.Prove.F9.UcShape
import ConLecheX86.Prove.F11.Slot
import ConLecheX86.Prove.F11.Tac
import X86WP.Heap.Pick
import ConLecheX86.Prove.F9.LpOut
import ConLecheX86.Prove.F9.LpMark
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.F9.EnsureSort
import ConLecheX86.F2.Compose.Bridge.CcvArmsB.EnsureSortM
import ConLecheX86.Hand.F2.Prove.Kept.ResMarkMeets
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.Hand.F2.Prove.F9.UcCodeR
import ConLecheX86.Hand.F2.Prove.F9.UcCodeRText
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.F2.Compose.Supply.UnresAt
import ConLecheX86.F2.Compose.Supply.ZeroWordsText
import ConLecheX86.F2.Compose.Supply.BlockWalks
import ConLecheX86.F2.Compose.Supply.LitFlagsAt
import ConLecheX86.F2.Prove.F9.EnsureSortText
import ConLecheX86.F2.Compose.ValueViewsMText
import ConLecheX86.F2.Prove.F9.CrBothText
import ConLecheX86.F2.Prove.Walk.WalksBCode

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.ValueM (MapAt)

namespace ConLecheX86.F2.Compose.Supply.CcvEnvMapC16

/-! ## The placements -/

set_option maxRecDepth 100000 in
/-- `consts_resolve` is a part of the composed code. -/
theorem p_consts_resolve : ConLecheX86.Text.Version37.fn.consts_resolve <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  infix_tree

set_option maxRecDepth 100000 in
/-- `ensure_sort` is a part of the composed code. -/
theorem p_ensure_sort : ConLecheX86.Text.F2.fn.ensure_sort <:+: ConLecheX86.Text.Version37.code := by
  rw [← ConLecheX86.Carry.Tie.ensure_sort]
  delta ConLecheX86.Text.Version37.code
  infix_tree

set_option maxRecDepth 100000 in
/-- `UcCodeR.code`, which is `unres_class.s` whole (`code_eq_text`), is a part of the composed code. -/
theorem p_uc_code : ConLecheX86.F2.Prove.F9.UcCodeR.code <:+: ConLecheX86.Text.Version37.code := by
  rw [ConLecheX86.F2.Prove.F9.UcCodeR.code_eq_text]
  delta ConLecheX86.Text.Version37.code
  infix_tree

variable {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro]

include ro

/-! ## `cv_resolve` and `ensure_sort` at every map -/

theorem resolve_at
    (armsAt : MapAt → Nat → ConLecheX86.F2.Prove.F9.Arms.ArmsIR)
    (resolve_bridge : ∀ (P : MapAt) (n : Nat) {k : Nat},
      XInfixAt ConLecheX86.F2.Prove.F9.UcCodeR.code k →
      ConLecheX86.F2.Prove.F9.Cr.crTopBoth.Meets 0 (Kraken.Labels.label! "consts_resolve") →
      ConLecheX86.F2.Prove.Kept.Fresh.resMarkX.Meets 0 (Kraken.Labels.label! "res_mark") →
      ConLecheX86.F2.Prove.F9.Un.ucTopN.Meets 0 (Kraken.Labels.label! "unres_walk") →
        (ConLecheX86.F2.Prove.F9.Arms.resolveCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "cv_resolve"))
    (P : MapAt) (n : Nat) :
    (ConLecheX86.F2.Prove.F9.Arms.resolveCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "cv_resolve") := by
  obtain ⟨_, hkc⟩ := HostOf.placed (ro := ro) p_consts_resolve
  obtain ⟨_, hke⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_env_find
  obtain ⟨_, hku⟩ := HostOf.placed (ro := ro) p_uc_code
  obtain ⟨_, hkw⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_walk_wrap
  obtain ⟨_, hkr⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3_res_mark
  have hW := ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_f2 hkw
  haveI : ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK := ConLecheX86.F2.Compose.Supply.ZeroWords.zeroOK_of ro
  have hl : ∀ h w, _ := fun h w => ConLecheX86.F2.Compose.Supply.LitFlagsAt.lit_stored_at (ro := ro) h w
  obtain ⟨_, hkb⟩ := ConLecheX86.F2.Compose.Supply.ZeroWords.ZeroOK.walksB
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hb⟩ := ConLecheX86.F2.Prove.Walk.WalksBCode.placed hkb
  have hC := ConLecheX86.F2.Prove.F9.Cr.consts_resolve_both hkc hke hb.cr hl hW ConLecheX86.F2.Compose.Supply.ZeroWords.look_ok ConLecheX86.F2.Compose.Supply.ZeroWords.clear_ok ConLecheX86.F2.Compose.Supply.ZeroWords.leaf_ok
  have hU := ConLecheX86.F2.Compose.Supply.UnresAt.unres_at (ro := ro)
  exact resolve_bridge P n hku hC (ConLecheX86.F2.Prove.Kept.Fresh.X.resMarkX_meets_text hkr) hU

/-- **`ensure_sort` at every map**, from `whnf`'s knot contract at the map's knot view (`hw`) and the map's bridge
`ensureSort_bridge`, for every knot `K` and rank `r`. -/
theorem ensureSort_at
    (armsAt : MapAt → Nat → ConLecheX86.F2.Prove.F9.Arms.ArmsIR)
    (K : ConLecheX86.Model.EnvV → Nat → Bool → ConLecheX86.Model.KnotH) (r : Nat)
    (P : MapAt) (n : Nat)
    (ensureSort_bridge :
      (ConLecheX86.F2.Prove.F9.ESort.ensureSortC
        (ConLecheX86.F2.Compose.Bridge.CcvArmsB.EnsureSortM.KVM P.M
          (ConLecheX86.F2.Compose.ValueM.viewsAt P.M P.Lw P.is n).WL) K r).Meets 0
          (Kraken.Labels.label! "ensure_sort") →
        (ConLecheX86.F2.Prove.F9.Arms.ensureSortCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "ensure_sort"))
    (hw : (ConLecheX86.F2.Prove.F7.whnfC
      (ConLecheX86.F2.Compose.Bridge.CcvArmsB.EnsureSortM.KVM P.M
        (ConLecheX86.F2.Compose.ValueM.viewsAt P.M P.Lw P.is n).WL) K r).Meets 0
        (Kraken.Labels.label! "whnf")) :
    (ConLecheX86.F2.Prove.F9.Arms.ensureSortCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "ensure_sort") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) p_ensure_sort
  exact ensureSort_bridge (ConLecheX86.F2.Prove.F9.ESort.ensure_sort_meets_text _ K hw hk)

end ConLecheX86.F2.Compose.Supply.CcvEnvMapC16
