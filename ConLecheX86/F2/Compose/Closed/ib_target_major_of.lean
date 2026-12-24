import ConLecheX86.Compose.HostOf
import ConLecheX86.Prove.F11.View
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Code.IbNestContainer
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F5.SpineText2
import ConLecheX86.F2.Prove.F5.HasLooseBVarK
import ConLecheX86.F2.Prove.F5.HasLooseBVarKF11
import ConLecheX86.F2.Prove.F5.HasLooseBVarStated2
import ConLecheX86.F2.Compose.Closed.ib_alloc
import ConLecheX86.F2.Compose.Closed.spine_len
import ConLecheX86.F2.Prove.F11.Nest.Code.IbNestContainerText
import ConLecheX86.F2.Prove.Env.EnvFindText

open Kraken.X64

open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Prove.F11 (TierI)

namespace ConLecheX86.F2.Compose.Closed

theorem ib_target_major_of_closed
    (major_of_meets_final : ∀ [XHost] (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) {k : Nat},
      XInfixAt ConLecheX86.Text.F2.fn.ib_target_major_of k →
      ∀ (nd nN nH nL nF nI nP nR nO : Nat),
      128 ≤ nd → 112 + nN ≤ nd → 112 + nH ≤ nd → 112 + nL ≤ nd → 112 + nR ≤ nd → 112 + nO ≤ nd →
      112 + (64 + max nF (max nI (nP + 48))) ≤ nd →
      ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.QuotSlot T.V →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
      ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len") →
      ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill") →
      (ConLecheX86.F2.Prove.F11.Nest.nestContainerC T L nN).Meets 0 (Kraken.Labels.label! "ib_nest_container") →
      (ConLecheX86.F2.Prove.F11.hlbInK T nH).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in") →
      (ConLecheX86.F2.Prove.F11.fvarRangeK T nR).Meets 0 (Kraken.Labels.label! "ib_fvar_range") →
      (ConLecheX86.F2.Prove.F11.nestOccRK T nO).Meets 0 (Kraken.Labels.label! "ib_nest_occ") →
      (∀ mode, (ConLecheX86.F2.Prove.F11.G4T.FSpec.outsideInstC T mode nF nI nP).Meets 0
        (Kraken.Labels.label! "ib_target_outside_inst")) →
      (ConLecheX86.F2.Prove.F11.lvlEquivK T nL).Meets 0 (Kraken.Labels.label! "lvl_equiv") →
      (ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.majorOfC T L nd).Meets 0
        (Kraken.Labels.label! "ib_target_major_of"))
    (ib_nest_container_meets : ∀ [XHost] {k : Nat},
      XInfixAt ConLecheX86.F2.Prove.F11.Nest.Code.IbNestContainer.code k →
      ∀ (T : TierI) (W : ConLecheX86.F2.Prove.F7.KView), T.V = ConLecheX86.F2.Prove.F7.KView.withEnv W →
      ∀ (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V), ConLecheX86.F2.Prove.F11.Nest.TierTypes T →
      ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find") →
      ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc") →
      (@ConLecheX86.F2.Prove.F11.G0.stripPisBodyC _ _ T.I).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body") →
      ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len") →
      (ConLecheX86.F2.Prove.F11.Nest.nestContainerC T L 80).Meets 0 (Kraken.Labels.label! "ib_nest_container"))
    [XHost] {code ro : Program} [HostOf code ro]
    (P_code_len : ConLecheX86.F2.Prove.F5.Spine.code_len <:+: code)
    (P_ib_alloc : ConLecheX86.Text.F2.fn.ib_alloc <:+: code)
    (P_ib_nest_container : ConLecheX86.Text.F2.fn.ib_nest_container <:+: code)
    (P_has_loose_bvar : ConLecheX86.Text.F2.fn.has_loose_bvar <:+: code)
    (P_spine : ConLecheX86.Text.F2.fn.spine <:+: code)
    (P_env_find : ConLecheX86.Text.F2.fn.env_find <:+: code)
    (T : TierI) (W : ConLecheX86.F2.Prove.F7.KView) (hT : T.V = ConLecheX86.F2.Prove.F7.KView.withEnv W)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (hty : ConLecheX86.F2.Prove.F11.Nest.TierTypes T)
    {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_target_major_of k)
    (nd nH nL nF nI nP nR nO : Nat) (Lb : ConLecheX86.F2.Prove.F5.HasLooseBVar.LbvView T.V)
    (hn0 : 128 ≤ nd) (hnN : 112 + 80 ≤ nd) (hnH : 112 + nH ≤ nd) (hnL : 112 + nL ≤ nd) (hnR : 112 + nR ≤ nd)
    (hnO : 112 + nO ≤ nd) (hnF : 112 + (64 + max nF (max nI (nP + 48))) ≤ nd)
    (hq : ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.QuotSlot T.V)
    (hsb : (@ConLecheX86.F2.Prove.F11.G0.stripPisBodyC _ _ T.I).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (hfr : (ConLecheX86.F2.Prove.F11.fvarRangeK T nR).Meets 0 (Kraken.Labels.label! "ib_fvar_range"))
    (hno : (ConLecheX86.F2.Prove.F11.nestOccRK T nO).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hoi : ∀ mode, (ConLecheX86.F2.Prove.F11.G4T.FSpec.outsideInstC T mode nF nI nP).Meets 0
      (Kraken.Labels.label! "ib_target_outside_inst"))
    (hle : (ConLecheX86.F2.Prove.F11.lvlEquivK T nL).Meets 0 (Kraken.Labels.label! "lvl_equiv")) :
    (ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.majorOfC T L nd).Meets 0
      (Kraken.Labels.label! "ib_target_major_of") := by
  obtain ⟨_, h_ib_alloc⟩ := HostOf.placed (ro := ro) P_ib_alloc
  obtain ⟨_, h_ib_nest_container⟩ := HostOf.placed (ro := ro) P_ib_nest_container
  obtain ⟨_, h_env_find⟩ := HostOf.placed (ro := ro) P_env_find
  obtain ⟨_, h_spine⟩ := HostOf.placed (ro := ro) P_spine
  obtain ⟨_, h_hlb⟩ := HostOf.placed (ro := ro) P_has_loose_bvar
  exact major_of_meets_final T L hk nd 80 nH nL nF nI nP nR nO
    hn0 hnN hnH hnL hnR hnO hnF hq
    (ib_alloc_closed h_ib_alloc)
    (spine_len_closed h_spine)
    (ConLecheX86.F2.Prove.F5.Spine.spine_fill_meets_f2 h_spine)
    (ib_nest_container_meets
      (ConLecheX86.F2.Prove.F11.Nest.Code.IbNestContainer.code_eq_text ▸ h_ib_nest_container) T W hT L hty
      (ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets h_env_find)
      (ib_alloc_closed h_ib_alloc) hsb (spine_len_closed h_spine))
    (ConLecheX86.F2.Prove.F5.HasLooseBVarF11.hlbInK_of_readC (nd := nH) T Lb
      (ConLecheX86.F2.Prove.F5.HLB.has_loose_bvar_in_meets_f2 h_hlb))
    hfr hno hoi hle

end ConLecheX86.F2.Compose.Closed
