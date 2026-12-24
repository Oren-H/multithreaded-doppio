import ConLecheX86.F2.Prove.F9.PinsC.SubstConst0Base
import ConLecheX86Text.Version30

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F9.PinsC.SC0

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC
open ConLecheX86.Prove.F9.PinsC.SCA (lp_proj_facts lp_wpS_open3 lp_mk_give)

theorem code_eq_text : code = ConLecheX86.Text.Version30.fn.subst_const0 := by rfl

end ConLecheX86.F2.Prove.F9.PinsC.SC0
