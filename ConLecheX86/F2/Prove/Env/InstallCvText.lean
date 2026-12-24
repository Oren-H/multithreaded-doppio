import ConLecheX86.F2.Prove.Env.InstallCv
import ConLecheX86.F2.Prove.Env.LitResText
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt RdOK WrOK)
open ConLecheX86.Prove.Env.Halves
open ConLecheX86.Prove.Env.LitRes (litSlots hsl Keeps leaf_ret)
open ConLecheX86.F2.Prove.Env.LitRes (litResC litWord)
open ConLecheX86.Prove.Env.InstallCv (or_shl_pack or_shl_pack' sw32_ofNat zext32_toNat six_sets cells0 low_bit bit_odd bit_even rdx_last rdx_next set_step pad_step tail_words idx4 exit_tail Cut Base)
open ConLecheX86.Prove.Exit (GiveUp GiveUpAt)
open ConLecheX86.Prove.Store (pack)

namespace ConLecheX86.F2.Prove.Env.InstallCv

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Env

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.env_install_cv := by rfl

variable [XHost]
open X86WP.Heap.SepProp

theorem env_install_cv_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.env_install_cv k)
    (hlit : litResC.Meets 0 (Kraken.Labels.label! "env_lit_res")) :
    envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv") :=
  env_install_cv_meets_code (code_eq_text ▸ hk) hlit

/-- With env_lit_res's pinned text placed in the same host. -/
theorem env_install_cv_meets_text {k k' : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.env_install_cv k)
    (hk' : XInfixAt ConLecheX86.Text.Version37.fn.env_lit_res k') :
    envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv") :=
  env_install_cv_meets hk (ConLecheX86.F2.Prove.Env.LitRes.env_lit_res_meets hk')

end ConLecheX86.F2.Prove.Env.InstallCv
