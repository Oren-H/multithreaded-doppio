import ConLecheX86.F2.Prove.Env.InstallW
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt RdOK WrOK)
open ConLecheX86.Prove.Env.Halves
open ConLecheX86.Prove.Env.LitRes (litSlots hsl)
open ConLecheX86.F2.Prove.Env.LitRes (litWord)
open ConLecheX86.F2.Prove.Env.InstallCv (envCvC top lim cnt size nameSet cells cellsPre cellsPost hdr crec
  envCvC_pre)
open ConLecheX86.Prove.Env.InstallCv (exit_tail zext32_toNat)
open ConLecheX86.Prove.Env.InstallW (codeAx codeThm codeOp codeDefn Kind kAx kThm kDefn hintB Base hi32_mul8
  defn_rdx defn_r8 defn_r9)
open ConLecheX86.Prove.Exit (GiveUp GiveUpAt)
open ConLecheX86.Prove.Store (pack)

namespace ConLecheX86.F2.Prove.Env.InstallW

theorem codeAx_eq_text : codeAx = ConLecheX86.Text.F2.fn.env_install_axiom := by rfl

theorem codeThm_eq_text : codeThm = ConLecheX86.Text.F2.fn.env_install_thm := by rfl

theorem codeOp_eq_text : codeOp = ConLecheX86.Text.F2.fn.env_install_opaque := by rfl

theorem codeDefn_eq_text : codeDefn = ConLecheX86.Text.F2.fn.env_install_defn := by rfl

variable [XHost]
open X86WP.Heap.SepProp

theorem env_install_axiom_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.env_install_axiom k)
    (hcv : envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv")) :
    (wC kAx).Meets 0 (Kraken.Labels.label! "env_install_axiom") :=
  env_install_axiom_meets_code (codeAx_eq_text ▸ hk) hcv

theorem env_install_thm_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.env_install_thm k)
    (hcv : envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv")) :
    (wC kThm).Meets 0 (Kraken.Labels.label! "env_install_thm") :=
  env_install_thm_meets_code (codeThm_eq_text ▸ hk) hcv

theorem env_install_opaque_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.env_install_opaque k)
    (hcv : envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv")) :
    (wC kAx).Meets 0 (Kraken.Labels.label! "env_install_opaque") :=
  env_install_opaque_meets_code (codeOp_eq_text ▸ hk) hcv

theorem env_install_defn_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.env_install_defn k)
    (hcv : envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv")) :
    (wC kDefn).Meets 0 (Kraken.Labels.label! "env_install_defn") :=
  env_install_defn_meets_code (codeDefn_eq_text ▸ hk) hcv

end ConLecheX86.F2.Prove.Env.InstallW
