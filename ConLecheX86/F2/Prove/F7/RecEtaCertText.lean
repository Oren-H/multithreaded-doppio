import ConLecheX86.F2.Prove.F7.RecEtaCert
import ConLecheX86Text.F2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecAt CRecOK KindAt RuleAt BitIs kindOf ckOf)
open ConLecheX86.F2.Prove.Env (EnvRep envFindC FindArgs)

namespace ConLecheX86.F2.Prove.F7.RecEtaCert

open_if_ns ConLecheX86.Prove.F7.RecEtaCert
open_if_ns ConLecheX86.Prove

section Main

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

omit [XHost] in
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.rec_eta_cert := by rfl

end Main

end ConLecheX86.F2.Prove.F7.RecEtaCert
