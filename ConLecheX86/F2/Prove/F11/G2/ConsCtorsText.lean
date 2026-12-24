import ConLecheX86.F2.Prove.F11.G2.ConsCtors
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.G2.ConsCtors

open_if_ns ConLecheX86.Prove.F11.G2.ConsCtors
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11.G2
open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11.Leaf
variable [XHost]

omit [XHost] in
theorem code_eq_text : ConLecheX86.Prove.F11.G2.ConsCtors.code = ConLecheX86.Text.F2.fn.ib_cons_ctors := by rfl

end ConLecheX86.F2.Prove.F11.G2.ConsCtors
