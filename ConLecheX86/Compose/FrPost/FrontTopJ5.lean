import ConLecheX86.Compose.FrPost.Assemble
import ConLecheX86.Compose.FrPost.FrMainBlockJ
import ConLecheX86.Compose.Bridge.FrPreSplit12J
import ConLecheX86.Compose.FrPost.PostJ
import ConLecheX86.Compose.ValueFamilyM

open Kraken.X64

open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Prove.F9.ClCheck.ELM (ElOK mapOf)
open ConLecheX86.Prove.F9.IfaceWhole (St)

namespace ConLecheX86.Compose.FrPost.FrontTopJ5

section Model
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Model.Parse

/-- A `ByteArray` built from a list reads back that list (`rfl` at a variable, so no byte is evaluated). -/
theorem mk_toList (l : List UInt8) : (ByteArray.mk (Array.mk l)).data.toList = l := rfl

end Model

variable [X86WP.XHost]

end ConLecheX86.Compose.FrPost.FrontTopJ5
