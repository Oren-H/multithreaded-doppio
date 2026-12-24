import ConLecheX86Text.Version29
import ConLecheX86.F2.Prove.F11.G4T.MajorNfs
import ConLecheX86.F2.Prove.F11.G4T.OutsideInst
import ConLecheX86.F2.Prove.F11.G0.Alloc
import ConLecheX86.F2.Prove.F11.G0.PiBinders
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.CutTieC3
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Prove.F11.G4T.OutsideInstText
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfsText
import ConLecheX86.F2.Prove.F11.G0.PiBindersText
import ConLecheX86.F2.Prove.Env.EnvFindText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Closed.Part261b

theorem ib_target_outside_inst_c3 {ro : Program} :
    ∀ [XHost] [HostOf ConLecheX86.Text.Version29.code ro] (T : ConLecheX86.F2.Prove.F11.TierI)
      (mode : ConLeche.CheckMode) (nF nI nP : Nat) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V),
      ConLecheX86.F2.Prove.F11.G4T.FSpec.FoundLive T.V →
      (ConLecheX86.F2.Prove.F11.Leaf.famTeleXK T mode L nF).Meets 0 (Kraken.Labels.label! "ib_family_telescope") →
      (ConLecheX86.F2.Prove.F11.Leaf.instLPXK T L nI).Meets 0 (Kraken.Labels.label! "inst_lparams") →
      (ConLecheX86.F2.Prove.F11.InstPis.ipwEC T nP).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with") →
      (ConLecheX86.F2.Prove.F11.G4T.FSpec.outsideInstC T mode nF nI nP).Meets 0
        (Kraken.Labels.label! "ib_target_outside_inst") := by
  intro _ _ T mode nF nI nP L hfl hft hil hip
  letI := T.I
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro)
    (ConLecheX86.F2.Compose.CutTieC3.F11G4T1_ib_target_outside_inst_c3 ▸
      ConLecheX86.F2.Compose.Placed3.inf3_ib_target_outside_inst)
  obtain ⟨_, hef⟩ := HostOf.placed (ro := ro)
    (ConLecheX86.F2.Compose.CutTieC3.G6a1_env_find_c3 ▸ ConLecheX86.F2.Compose.Placed3.inf3_env_find)
  obtain ⟨_, hpb⟩ := HostOf.placed (ro := ro)
    (ConLecheX86.F2.Compose.CutTieC3.F11G0_1_ib_pi_binders_c3 ▸
      ConLecheX86.F2.Compose.Placed3.inf3_ib_pi_binders)
  exact ConLecheX86.F2.Prove.F11.G4T.OutsideInst.ib_target_outside_inst_meets_text (T := T) hk mode nF nI nP L hfl
    (ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets hef) hft hil hip
    (ConLecheX86.F2.Prove.F11.G0.PiBinders.ib_pi_binders_meets hpb)

end ConLecheX86.F2.Compose.Closed.Part261b
