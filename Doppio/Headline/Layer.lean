module

public import Doppio.Headline.Bridge
public import Doppio.Bytes.Walk
public import Doppio.Bytes.PlaceImage
public import Doppio.Binary.ProcessRun
public import Doppio.Start.Step
public import Doppio.Start.Text

open Kraken.X64

/-!
# What the bytes of a program file have to be: the facts that are generated for each binary

DEFINITIONS ONLY, and none of them is in the statement of the theorem (`Doppio/Headline/Statement.lean`): nothing here
is trusted. The proof of the theorem is written once, for any program file `f` and any checker's text (`code`, `ro`)
for which there is a `Layer f code ro`. The one value of `Layer` for the binary is generated from the binary with its
data (`Doppio/Bytes/Binary/`), every field by evaluation in Lean's kernel. So no hand-written proof holds a number of the
binary, and another binary needs its generated files again and nothing else.

The file has four loaded segments, in this order: the start code and then the six routines of the system calls; the
tables of the start code; the checker's code; the checker's tables.
-/

@[expose] public section

namespace Doppio

open Doppio.Bytes
open ConLecheX86.Start (OsCall)
open ConLecheX86.Text
open Doppio.Machine (movEax retq)

/-- **The six routines of `checker/start/os.s` as directives of Kraken**: for each its label, and its bytes as a block
of data (`syscall` is not in Kraken's syntax): `movl $N, %eax; syscall; retq`, and `jmp os_exit` in the place of the
last `retq`. -/
def osPart : Program := [
  .label "os_openat", .byteArray ⟨#[0xb8, 0x01, 0x01, 0x00, 0x00, 0x0f, 0x05, 0xc3]⟩,
  .label "os_read", .byteArray ⟨#[0xb8, 0x00, 0x00, 0x00, 0x00, 0x0f, 0x05, 0xc3]⟩,
  .label "os_mmap", .byteArray ⟨#[0xb8, 0x09, 0x00, 0x00, 0x00, 0x0f, 0x05, 0xc3]⟩,
  .label "os_madvise", .byteArray ⟨#[0xb8, 0x1c, 0x00, 0x00, 0x00, 0x0f, 0x05, 0xc3]⟩,
  .label "os_write", .byteArray ⟨#[0xb8, 0x01, 0x00, 0x00, 0x00, 0x0f, 0x05, 0xc3]⟩,
  .label "os_exit", .byteArray ⟨#[0xb8, 0xe7, 0x00, 0x00, 0x00, 0x0f, 0x05, 0xeb, 0xf7]⟩]

/-- The place of a routine behind the start code: each routine but the last takes 8 bytes. -/
def osOffset : OsCall → Nat
  | .openat => 0
  | .read => 8
  | .mmap => 16
  | .madvise => 24
  | .write => 32
  | .exit => 40

/-- **The program file `f` holds the start code, the six routines and the checker's text** (`code` its `.text`, `ro` its
`.rodata`), each where its program headers say. -/
structure Layer (f : File) (code ro : Program) where
  /-- The address of every label: the symbols of the binary. -/
  labels : Kraken.Labels
  /-- The four loaded segments. -/
  start : Segment
  startRo : Segment
  text : Segment
  textRo : Segment
  /-- Where the routines begin in the first segment, and the start code ends. -/
  os : Nat
  /-- The program headers. -/
  loaded_eq : f.loaded = [start, startRo, text, textRo]
  code_eq : f.code = [start, text]
  entry_eq : f.entry = start.addr
  /-- No segment takes more bytes in memory than in the file. -/
  memsz_eq : ∀ g ∈ [start, startRo, text, textRo], g.memsz = g.filesz
  /-- The segments lie one after the other, with a byte or more between two of them, and end below 4 GiB. -/
  order : start.addr + start.filesz < startRo.addr ∧ startRo.addr + startRo.filesz < text.addr ∧
    text.addr + text.filesz < textRo.addr ∧ textRo.addr + textRo.filesz < 2 ^ 32
  /-- The start code. -/
  start_holds : Holds labels (start.section f) 0 Start.code os
  startRo_holds : Holds labels (startRo.section f) 0 Start.rodata startRo.filesz
  /-- The routines. -/
  os_holds : Holds labels (start.section f) os osPart start.filesz
  os_at : ∀ c : OsCall, labels.label? c.name = some ((start.section f).at (os + osOffset c))
  os_mov : ∀ c : OsCall, decode ((start.section f).bytes (os + osOffset c) 15) =
    some (movEax (Int64.ofNat (sysNumber c)), 5)
  os_syscall : ∀ c : OsCall, decode ((start.section f).bytes (os + osOffset c + 5) 15) = some (.syscall, 2)
  os_ret : ∀ c : OsCall, c ≠ .exit → decode ((start.section f).bytes (os + osOffset c + 7) 15) = some (retq, 1)
  /-- The checker's text. -/
  text_holds : Holds labels (text.section f) 0 code text.filesz
  textRo_holds : Holds labels (textRo.section f) 0 ro textRo.filesz
  /-- Its `.text` holds instructions and labels only; its `.rodata` labels, numbers and blocks of bytes only. -/
  code_dirs : code.all isCodeDir = true
  ro_dirs : ro.all isTableDir = true

end Doppio
