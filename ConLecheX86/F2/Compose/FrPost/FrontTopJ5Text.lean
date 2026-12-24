import ConLecheX86.F2.Compose.FrPost.FrontTopJ5
import ConLecheX86.F2.Compose.ValuePreludeText

open Kraken.X64

open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St)

namespace ConLecheX86.F2.Compose.FrPost.FrontTopJ5

open_if_ns ConLecheX86.Compose.FrPost.FrontTopJ5
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.FrPost ConLecheX86.Compose.FrPost.FrontTopJ5
variable {L2 : ConLecheX86.Model.Lim2}

section Model

open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Model.Parse
open_if_ns ConLecheX86.F2.Model

/-- **The prelude's bytes as `ValueM.viewsAt` holds them**. -/
def preBM : ByteArray := ⟨⟨ConLecheX86.Prove.F1.bytesU ConLecheX86.F2.Compose.Value.prelude3⟩⟩

theorem preBM_toList : preBM.data.toList = ConLecheX86.Prove.F1.bytesU ConLecheX86.F2.Compose.Value.prelude3 :=
  ConLecheX86.Compose.FrPost.FrontTopJ5.mk_toList (ConLecheX86.Prove.F1.bytesU ConLecheX86.F2.Compose.Value.prelude3)

/-- The prelude's `ByteArray` has the prelude's length. -/
theorem preBM_size : preBM.size = ConLecheX86.F2.Compose.Value.prelude3.length := by
  show preBM.data.size = _
  rw [← Array.length_toList, preBM_toList, ConLecheX86.Prove.F1.bytesU, List.length_map]

end Model

end ConLecheX86.F2.Compose.FrPost.FrontTopJ5
