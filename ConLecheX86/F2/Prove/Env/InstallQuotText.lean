import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.Env.InstallQuot

open_if_ns ConLecheX86.Prove.Env.InstallQuot
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Env ConLecheX86.Prove.Env.InstallQuot
open ConLecheX86.Prove.Env.QuotAt

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.env_install_quot := by rfl

end ConLecheX86.F2.Prove.Env.InstallQuot
