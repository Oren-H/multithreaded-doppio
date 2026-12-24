import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Supply.ArmsAtMap
import ConLecheX86.F2.Prove.F9.ArmsBridgeAxM
import ConLecheX86.F2.Prove.F9.ArmsBridgePinsM
import ConLecheX86.F2.Prove.F9.PinsB.TrustCompiler
import ConLecheX86.F2.Prove.F9.PinsB.StdAxiom
import ConLecheX86.F2.Prove.F9.PinsB.LitShape
import ConLecheX86.F2.Prove.F9.PinCrecV
import ConLecheX86.F2.Prove.F9.LpsEq
import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.F9.PinsB.LitShapeROClosed
import ConLecheX86.F2.Compose.Placed3C16.Part3
import ConLecheX86.F2.Compose.Placed3C16.Part4
import ConLecheX86.F2.Compose.Bridge.CcvArmsB.AllLPM
import ConLecheX86.Hand.Prove.Lpu2.TopMeets
import ConLecheX86.Hand.Compose.PlacedLpu
import ConLecheX86.Hand.Compose.PlacedLpu2
import ConLecheX86.F2.Compose.Bridge.CcvArmsB.AllLPMText
import ConLecheX86.F2.Prove.F9.PinCrecVText
import ConLecheX86.F2.Prove.F9.PinsB.StdAxiomText
import ConLecheX86.F2.Prove.F9.PinsB.TrustCompilerText
import ConLecheX86.F2.Prove.F9.PinsB.OfReduceAxText
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Compose.Supply.ArmsAtMapText
import ConLecheX86.F2.Prove.F9.PinsB.LitShapeText
import ConLecheX86.F2.Prove.Env.EnvFindText
import ConLecheX86.Hand.Compose.NamesFirstClosed

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.ValueM (MapAt)
open ConLecheX86.F2.Compose.Supply.ArmsAtMap (armsAt)

namespace ConLecheX86.F2.Compose.Supply.ArmsMapC16

/-! ## The placements in the composed code -/

theorem p_env_find : ConLecheX86.Text.F2.fn.env_find <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3C16.inf3_env_find

theorem p_pin_cv_ok : ConLecheX86.Text.F2.fn.pin_cv_ok <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3C16.inf3_pin_cv_ok

theorem p_lps_eq : ConLecheX86.Text.F2.fn.lps_eq <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3C16.inf3_lps_eq

theorem p_std_axiom_ok : ConLecheX86.Text.F2.fn.std_axiom_ok <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3C16.inf3_std_axiom_ok

theorem p_trust_compiler_ok : ConLecheX86.Text.F2.fn.trust_compiler_ok <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3C16.inf3_trust_compiler_ok

theorem p_of_reduce_ax_ok : ConLecheX86.Text.F2.fn.of_reduce_ax_ok <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3C16.inf3_of_reduce_ax_ok

theorem p_pin_eq : ConLecheX86.Text.Version37.fn.pin_eq <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3C16.inf3_pin_eq

theorem p_lit_shape_ok : ConLecheX86.Text.Version37.fn.lit_shape_ok <:+: ConLecheX86.Text.Version37.code :=
  ConLecheX86.F2.Compose.Placed3C16.inf3_lit_shape_ok

variable {ro : Program} [XHost] [HostOf ConLecheX86.Text.Version37.code ro]

include ro

theorem env_find_c16 : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find") := by
  obtain ⟨_, h⟩ := HostOf.placed (ro := ro) p_env_find
  exact ConLecheX86.F2.Prove.Env.EnvFind.env_find_meets h

theorem lps_eq_c16 : ConLecheX86.Prove.F9.LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq") := by
  obtain ⟨_, h⟩ := HostOf.placed (ro := ro) p_lps_eq
  exact ConLecheX86.F2.Prove.F9.LpsEq.lps_eq_meets_f2 h

theorem pin_cv_ok_c16 : ConLecheX86.Prove.F9.PinCv.pinCvC.Meets 0 (Kraken.Labels.label! "pin_cv_ok") := by
  obtain ⟨_, h⟩ := HostOf.placed (ro := ro) p_pin_cv_ok
  exact ConLecheX86.F2.Prove.F9.PinCv.pin_cv_ok_meets h (lps_eq_c16 (ro := ro))

theorem pin_crec_ok_c16 :
    ConLecheX86.F2.Prove.F9.PinsB.CrecV.pinCrecVC.Meets 0 (Kraken.Labels.label! "pin_crec_ok") := by
  obtain ⟨_, h⟩ := HostOf.placed (ro := ro) p_pin_cv_ok
  exact ConLecheX86.F2.Prove.F9.PinCrecV.pin_crec_ok_meetsV h (env_find_c16 (ro := ro)) (lps_eq_c16 (ro := ro))

/-! ## The native contracts in the composed code -/

theorem std_axiom_ok_c16 :
    ConLecheX86.F2.Prove.F9.PinsB.StdAxiom.stdAxiomC.Meets 0 (Kraken.Labels.label! "std_axiom_ok") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) p_std_axiom_ok
  exact ConLecheX86.F2.Prove.F9.PinsB.StdAxiom.std_axiom_ok_meets hk (env_find_c16 (ro := ro))
    (ConLecheX86.F2.Prove.F9.PinsB.CrecV.meets_pinCrecC (pin_crec_ok_c16 (ro := ro))) (pin_cv_ok_c16 (ro := ro))

theorem trust_compiler_ok_c16 :
    ConLecheX86.F2.Prove.F9.PinsB.TrustCompiler.trustCompilerC.Meets 0
      (Kraken.Labels.label! "trust_compiler_ok") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) p_trust_compiler_ok
  exact ConLecheX86.F2.Prove.F9.PinsB.TrustCompiler.trust_compiler_ok_meets hk
    (pin_crec_ok_c16 (ro := ro)) (pin_cv_ok_c16 (ro := ro))

theorem of_reduce_ax_ok_c16 :
    ConLecheX86.F2.Prove.F9.PinsB.OfReduceAx.ofReduceAxC.Meets 0 (Kraken.Labels.label! "of_reduce_ax_ok") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) p_of_reduce_ax_ok
  exact ConLecheX86.F2.Prove.F9.PinsB.OfReduceAx.of_reduce_ax_ok_meets hk (env_find_c16 (ro := ro))
    (pin_crec_ok_c16 (ro := ro)) (pin_cv_ok_c16 (ro := ro))

theorem lit_shape_ok_c16 :
    ConLecheX86.F2.Prove.F9.PinsB.LitShape.litShapeC.Meets 0 (Kraken.Labels.label! "lit_shape_ok") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) p_lit_shape_ok
  obtain ⟨_, hp⟩ := HostOf.placed (ro := ro) p_pin_eq
  exact ConLecheX86.F2.Prove.F9.PinsB.LitShape.lit_shape_ok_meets_f2 hk
    (ConLecheX86.F2.Prove.F9.PinsB.LitShapeRO.pin_eqe_meetsRO_closed_f2 hp)

/-! ## The fields at every map and input length -/

/-- **`stdAx` at every map**, in the composed code. -/
theorem stdAx_at (P : MapAt) (n : Nat) :
    (ConLecheX86.F2.Prove.F9.Arms.stdAxCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "std_axiom_ok") :=
  ConLecheX86.F2.Prove.F9.Arms.BridgeAxM.stdAxiom_bridge _ P.M _ (std_axiom_ok_c16 (ro := ro))

/-- **`trust` at every map**, in the composed code. -/
theorem trust_at (P : MapAt) (n : Nat) :
    (ConLecheX86.F2.Prove.F9.Arms.trustCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "trust_compiler_ok") :=
  ConLecheX86.F2.Prove.F9.Arms.BridgeAxM.trustCompiler_bridge _ P.M _ (trust_compiler_ok_c16 (ro := ro))

/-- **`ofRed` at every map**, in the composed code. -/
theorem ofRed_at (P : MapAt) (n : Nat) :
    (ConLecheX86.F2.Prove.F9.Arms.ofRedCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "of_reduce_ax_ok") :=
  ConLecheX86.F2.Prove.F9.Arms.BridgeAxM.ofReduceAx_bridge _ P.M _ (of_reduce_ax_ok_c16 (ro := ro))

/-- **`ccv.lit` at every map**, in the composed code. -/
theorem litShape_at (P : MapAt) (n : Nat) :
    (ConLecheX86.F2.Prove.F9.Arms.litShapeCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "lit_shape_ok") :=
  ConLecheX86.F2.Prove.F9.Arms.BridgePinsM.litShape_bridge P.M _ _ (lit_shape_ok_c16 (ro := ro))

theorem allLP_at (P : MapAt) (n : Nat) :
    (ConLecheX86.F2.Prove.F9.Arms.allLPCR (armsAt P n)).Meets 0 (Kraken.Labels.label! "all_lparams_defined") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Bridge.CcvArmsB.AllLPM.inf3t_G9c1_all_lparams_defined_c16
  obtain ⟨_, hkl⟩ := HostOf.placed (ro := ro) ConLecheX86.Hand.Compose.PlacedLpu.inf3_lpu
  obtain ⟨_, hkl2⟩ := HostOf.placed (ro := ro) ConLecheX86.Hand.Compose.PlacedLpu2.inf3_lpu2
  obtain ⟨_, hkw⟩ := HostOf.placed (ro := ro)
    ConLecheX86.F2.Compose.Bridge.CcvArmsB.AllLPM.inf3t_InstRev3_walk_wrap_c16
  exact ConLecheX86.F2.Compose.Bridge.CcvArmsB.AllLPM.allLP_c16 P.M _ _ (ro := ro)
    (ConLecheX86.Hand.Prove.Lpu2.Top.all_lparams_defined_meets_u2 hk hkl hkl2 (ConLecheX86.Hand.Compose.NamesFirstClosed.names_first_at (ro := ro))
      (ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_f2 hkw))

end ConLecheX86.F2.Compose.Supply.ArmsMapC16
