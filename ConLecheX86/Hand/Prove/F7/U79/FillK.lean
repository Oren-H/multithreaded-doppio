import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.Hand.Prove.F5.InlineLoops

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model
open_if_ns ConLecheX86.F2.Prove.F5.Spine

namespace ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

variable (V : KView) [XHost]

/-- The end of a block whose fall-through post `Q` follows from a run from the label `l` (the next block's head):
an exit at `l`. -/
theorem wpS_nil_exitK {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {l : String} {T : MachineState → Prop}
    (hQ : ∀ sd, Runs (Kraken.Labels.label! l) sd T → Q sd)
    (h : ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! l) s M) : wpS [] Q E s M :=
  wpS_nil fun m hm => hQ _ (h m hm)

end ConLecheX86.F2.Prove.F7
