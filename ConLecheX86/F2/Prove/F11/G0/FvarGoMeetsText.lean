import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F11.G0.FvarGoMeets
import ConLecheX86.F2.Prove.F11.G0.CodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.G0.FvarGo

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0
open ConLecheX86.Prove.F11.G0.Fvar ConLecheX86.Prove.F11.G0.FvarGo
open ConLecheX86.F2.Prove.F11.G0.FvarRangeCode
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.Walk.Wn.Key (KLookRuns)
variable [XHost]

theorem fvr_go_met_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.ib_fvar_range k) (look : KLookRuns) (n : Nat) : Met n := fvr_go_met (code_eq_text ▸ hk) look n

end ConLecheX86.F2.Prove.F11.G0.FvarGo
