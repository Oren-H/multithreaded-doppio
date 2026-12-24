module

public import Doppio.Bytes.Meaning
public import Doppio.Statement.Call

open Kraken.X64

/-!
# The machine that runs the bytes

DEFINITIONS ONLY. The statement about the checker's text (`Doppio/Statement/TwoCalls.lean`) is about a Lean term, a
Kraken program at any placement. The theorems about the binary are about bytes: the sections of a binary at the addresses where the loader puts
them. This file says how such bytes run.

* `Loaded s`: the bytes of the section `s` are in memory, read-only, at the section's address (the loader maps
  a table section so).
* `Fetch secs pc d next`: one of the code sections `secs` holds, at the address `pc`, an instruction that
  `Doppio.Bytes.decode` reads as `d`, and the instruction ends at `next`. The bytes are the section's (the loader
  maps a code section readable and executable, not writable, so the processor fetches these bytes).
* `step secs Rd Wr`: one step with every access checked, as in the statements of `Doppio/Statement/`
  (`V2.AllP`): the machine fetches the instruction at `pc` and runs it as Kraken's semantics runs what the
  decoder gave (`Decoded.interp`); a read lies in `Rd`, a write in `Wr`, and the instruction executed lies in a
  code section (`InCode`).
* `stepAll secs`: the same step with no access checked (Kraken's own `Effects.All`), for the start code.

An instruction that `decode` gives names no label (every constant is a number), so it runs with no labels
(`noLabels`); `Doppio/Bytes/Place.lean` proves that the labels make no difference to it.
-/

@[expose] public section

namespace Doppio.Machine

open Doppio.Bytes
open ConLecheX86.Check

/-- **The byte at the offset `i` of a section**, as the reading of one byte there. -/
def byteAt (s : Section) (i : Nat) : BitVec 8 := BitVec.ofNat 8 (s.byte i)

/-- **The bytes of a section from the offset `o` up to the offset `o'`.** -/
def range (s : Section) (o o' : Nat) : List (BitVec 8) := (List.range (o' - o)).map fun j => byteAt s (o + j)

/-- **A section in memory**: all its bytes, read-only, at its address. -/
def Loaded (s : Section) : X86WP.Heap.SepProp :=
  X86WP.Heap.pointsToBytesRO (BitVec.ofNat 64 s.addr) (range s 0 s.size)

/-- No label. -/
@[instance_reducible] def noLabels : Kraken.Labels := ⟨fun _ => none⟩

/-- **The instruction at `pc`**: a code section of `secs` holds at the address `pc` the bytes of an instruction
that `decode` reads as `d`, `n` bytes long, inside the section; `next` is the address after it. -/
def Fetch (secs : List Section) (pc : Int64) (d : Decoded) (next : Int64) : Prop :=
  ∃ tx, tx ∈ secs ∧ ∃ o n, o + n ≤ tx.size ∧ pc = tx.at o ∧ next = tx.at (o + n) ∧
    decode (tx.bytes o 15) = some (d, n)

/-- **The span `p` is the place of some bytes of a code section**: `[at o, at (o + n))` inside the section, not
empty. -/
def InCode (secs : List Section) (p : Std.Rco Int64) : Prop :=
  ∃ tx, tx ∈ secs ∧ ∃ o n, o + n ≤ tx.size ∧ 0 < n ∧ p.lower = tx.at o ∧ p.upper = tx.at (o + n)

/-- What the instruction `d` at `[pc, next)` does to the machine: Kraken's semantics of what the decoder gave. -/
def run (d : Decoded) (s : MachineState) (next : Int64) : Effects :=
  letI := noLabels
  d.interp s.data ⟨s.pc, next⟩ (fun m => .done ⟨m, next⟩) (fun a m => .done ⟨m, a⟩)

/-- **One checked step of the machine that runs the bytes of `secs`.** -/
def step (secs : List Section) (Rd Wr : Nat → Prop) (s : MachineState) (post : MachineState → Prop) : Prop :=
  ∃ d next, Fetch secs s.pc d next ∧ V2.AllP Rd Wr (InCode secs) post (run d s next)

/-- **One step of the machine that runs the bytes of `secs`, no access checked.** -/
def stepAll (secs : List Section) (s : MachineState) (post : MachineState → Prop) : Prop :=
  ∃ d next, Fetch secs s.pc d next ∧ Kraken.Effects.All post (run d s next)

end Doppio.Machine
