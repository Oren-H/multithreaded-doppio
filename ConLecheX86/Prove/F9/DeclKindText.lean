import ConLecheX86.Prove.F9.DeclKind
import ConLecheX86Text.F9Decl2

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd)

namespace ConLecheX86.Prove.F9.Decl.Kind

variable [XHost] (I : Iface)

theorem code_eq_text : code = ConLecheX86.Text.F9Decl2.fn.decl_kind := by rfl

end ConLecheX86.Prove.F9.Decl.Kind
