import ConLecheX86.F2.Prove.Walk.LrKid
import ConLecheX86.F2.Prove.Walk.GoMMiss
import ConLecheX86.F2.Prove.Walk.WnGAppBase
import ConLecheX86.F2.Prove.Walk.WalkReads

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable [XHost]

/-! ## The entry of a block -/

/-- The block `b` at the place `n` of a function's code, followed by a block with the label `l'`: a jump to its label `l`
runs `b`, and its end is a jump to `l'`. -/
theorem kn_block {code b : Program} {k : Nat} (n : Nat) {l l' : String} (hk : XInfixAt code k)
    (hb : (code.drop n).take (b.length + 1) = b ++ [.label l']) (hl : (b ++ [.label l'])[0]? = some (.label l))
    {T : MachineState → Prop} {s : MachineData} {M : DataMem → Prop}
    (h : wpS b (fun s' => Runs (Kraken.Labels.label! l') s' T) (fun a s' => Runs a s' T) s M) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! l) s M := by
  have e : code = code.take n ++ ((b ++ [.label l']) ++ (code.drop n).drop (b.length + 1)) := by
    rw [← hb, List.take_append_drop, List.take_append_drop]
  have h1 : XInfixAt (b ++ [.label l']) (k + (code.take n).length) := infix_append_left (infix_append_right (e ▸ hk))
  have h2 := label_head (infix_append_right h1) (l := l') rfl
  rw [h2] at h
  exact fun _ hm => region_enter (infix_append_left h1) (label_head h1 hl) hm h

end ConLecheX86.F2.Prove.Walk.Lr
