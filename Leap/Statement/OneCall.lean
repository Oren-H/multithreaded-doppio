module

public import Kraken.X64.SysV
public import Kraken.X64.OmniSemantics
public import Kraken.X64.WP.Host
public import Kraken.X64.LabelSet
public import Leap.Statement.Memory

/-!
# What the statements are built from

Definitions only, and only the ones that the theorems of `Challenge.lean` reach. The statements themselves are in
`Leap/Statement/Strong.lean`. Three names are kept from earlier forms of the statement, because the export of the
proofs carries them: the two namespaces `ConLecheX86.Check` (part A) and `ConLecheX86.Check.V2` (part B), and the
name of this file (Lean derives the names of some bound variables from the module's name, and they are in the
export).

Read with it: Kraken's call and return under the System V convention (`Kraken/X64/SysV.lean`: `Call`, `Ret`,
`SavedRegs`; `Kraken/X64/Stack.lean`), its run (`Kraken/X64/OmniSemantics.lean`: `Executable.step`;
`Kraken/OmniSemantics.lean`: `Eventually`), its host program (`Kraken/X64/WP/Host.lean`), and the heap layer
(`Leap/Statement/Memory.lean`).

## Part A: the text

* the answer code `ACCEPT`, the bytes of a buffer (`bytesOf`), a buffer that does not wrap (`SliceOk`);
* the object is the written TEXT as the reader reads it into Kraken: the directives of its `.text` (`code`) and
  of its `.rodata` (`ro`), each a fragment of a host program (`Code`), AT EVERY PLACEMENT Kraken admits (every host
  program that holds the two fragments, every well-formed layout of it: `∀ [Host]`);
* the text is CLOSED (`ClosedText`): every label it uses is one of its own labels, its entry `cl_check` is a
  label of its `.text`, and its `.rodata` holds no instruction. Kraken's instruction syntax has no system-call
  instruction and its semantics no hook or external function, so a text holds none;
* the read-only image of the text's data in memory (`textImage`), and a return address outside the written
  `.text` (`ReturnOutside`);
* the first time a run meets a condition (`FirstReach`), and being back at the return address (`BackAt`).

## Part B: every access checked

**Why.** Kraken's memory has no page permissions. Every load and store emits an access request
(`require_read_access`, `require_write_access`; every instruction a `require_exec_access` for its own bytes,
`Kraken/Effects.lean` `require_access`, `Kraken/X64/Semantics.lean` `Instr.interp`), and Kraken's `Effects.All` lets
all of them through unchecked (`Kraken/OmniSemantics.lean`). So under Kraken's own step a text that writes a byte
of the input, of its own `.rodata` or of a read-only page of the caller, and puts the old byte back, would meet a
statement about its run; the real binary faults there.

**The checked step.** The run's step is `step1P Rd Wr Ex`: Kraken's step (`Executable.step`, the function of
Kraken's `step1`) with every access request checked: every READ span lies in `Rd`, every WRITE span in `Wr`, and
every instruction executed lies in `Ex`. The statements (`Strong.lean`) give the three sets of a call: the work
region and the return cell are writable; these, the input and the image of the text's own data directives
(`ImageSet`, `textImage`'s bytes) are readable; an instruction's span lies inside the `.text` fragment of the
placement (`ExecIn`).

Three more clauses:
* the processor (section B3, `formsNamed` on the text): a closed text has no form that needs a processor feature
  beyond x86-64 itself, no upper vector register, no floating-point form and no alignment directive in code; the
  statements have no processor premise;
* the text's instruction bytes as a set of addresses (`CodeSet`), from which the statements keep the writable part
  apart;
* at the return, the set of mapped data addresses is kept (`KeptAtReturn`).

A read outside Kraken's data memory needs no clause: it is `nonmem_load`, which no run passes (`Effects.All` and
`AllP` are `False` there). The same for a division fault, `divide_error`. Execution reaching data is
`unimplemented` (no successor) in both.
-/

@[expose] public section

namespace ConLecheX86.Check

open Kraken (Labels WellFormedLayout)
open Kraken.X64.SysV Kraken.X64.Stack
open X86WP.Heap

/-! ## A1. The answer code, the bytes -/

/-- The code of an ACCEPT. The codes of the interface are con-leche's exit codes: 0 ACCEPT, 1 REJECT, 2 DECLINE,
3 NO_CLAIM. The statements name this one only: no theorem says what another answer means. -/
def ACCEPT : BitVec 64 := 0#64

/-- The bytes of a `ByteArray` as the heap layer's bytes. -/
def bytesOf (b : ByteArray) : List (BitVec 8) := b.data.toList.map (·.toBitVec)

/-- A buffer that does not wrap past the top of the address space. -/
def SliceOk (p : BitVec 64) (n : Nat) : Prop := p.toNat + n ≤ 2 ^ 64

/-! ## A2. The text, its placement, its closure -/

/-- The entry's label. -/
def ENTRY : Kraken.Label := "cl_check"

/-- The stack room of the interface: the entry keeps its saved registers and its
stack inside the work region; it uses no byte of the caller's stack but the return cell. -/
def STACK_ROOM : Nat := 0

/-- The fragment `c` sits at index `k` of the host program. -/
abbrev Code [Host] (c : Program) (k : Nat) : Prop := c.IsInfixAt Host.prog k

/-- A directive is an instruction. -/
def isInstrDir : Directive → Bool
  | .instr _ => true
  | _ => false

/-- The fewest bytes a directive can take in a layout: an instruction at least one, a label none, a data directive
its own size (Kraken's `Layout.size` with every instruction one byte long). -/
def minSize : Directive → Nat
  | .instr _ => 1
  | .label _ => 0
  | .byteArray arr => arr.size
  | .word n _ => n

/-- **The text is closed**: its entry `cl_check` is a label of its `.text`; every label any of its directives uses
(a jump, a call, an address, a data word) is a label of the text itself, and no label is defined twice; its
`.rodata` holds data only (labels, data words, byte arrays: no instruction; its `.text` may hold data directives
too, and `textImage` gives their bytes as well); it is small enough to be placed
(at most 2^40 bytes when every instruction takes one byte). The last two make the premises of the statements
satisfiable at every closed text (the witnesses `premises_witness_strong` and `pairPremises_witness_strong` of
`Challenge.lean`): Kraken's layouts require distinct labels and a program below 2^64 bytes, so a text with a label
defined twice would have no placement at all and would meet a statement without saying anything. Every clause is
decidable on a concrete text. -/
structure ClosedText (code ro : Program) : Prop where
  /-- The entry is a label of the `.text`. -/
  entryLabel : ENTRY ∈ Kraken.Program.labels code
  /-- No directive names a label from outside the written text. -/
  labelsClosed : ∀ l ∈ Program.usedLabels (code ++ ro), l ∈ Kraken.Program.labels (code ++ ro)
  /-- No label is defined twice. -/
  labelsNodup : (Kraken.Program.labels (code ++ ro)).Nodup
  /-- The `.rodata` holds no instruction. -/
  roData : ∀ d ∈ ro, isInstrDir d = false
  /-- The text fits in 2^40 bytes at one byte per instruction. -/
  textSmall : ((code ++ ro).map minSize).sum ≤ 2 ^ 40

/-- **The bytes a data directive puts in memory at the address `a`** (what the assembler and the loader make of
it): a byte array its bytes; a data word of `n` bytes its value, little-endian; anything else (a label,
an instruction) no byte. -/
def dirImage [Labels] (d : Directive) (a : Int64) : List (BitVec 8) :=
  match d with
  | .byteArray arr => arr.data.toList.map (·.toBitVec)
  | .word n e => (Int.toBytes n (e.interp! ⟨a, a + .ofNat n⟩).toInt).map (·.toBitVec)
  | _ => []

/-- The read-only image of the directives `ds`, the `i`-th of them at `addr i`. -/
def imageFrom [Labels] (addr : Nat → Int64) : List Directive → Nat → SepProp
  | [], _ => emp
  | d :: ds, i => pointsToBytesRO (addr i).toBitVec (dirImage d (addr i)) ∗ imageFrom addr ds (i + 1)

/-- **The read-only image of the text in memory**: every data directive of the `.text` fragment at `k0` and of the
`.rodata` fragment at `k1`, its bytes at its address in the host's layout. -/
def textImage [Host] (code ro : Program) (k0 k1 : Nat) : SepProp :=
  imageFrom (fun i => Host.addrOf (k0 + i)) code 0 ∗ imageFrom (fun i => Host.addrOf (k1 + i)) ro 0

/-- The `.text` fragment at `k0` covers the address `a`. -/
def InText [Host] (code : Program) (k0 : Nat) (a : Int64) : Prop :=
  ∃ off, off < Host.exe.sizeBefore (k0 + code.length) - Host.exe.sizeBefore k0 ∧
    a = Host.addrOf k0 + Int64.ofNat off

/-- **The return address is not an address of the written `.text`.** -/
def ReturnOutside [Host] (code : Program) (k0 : Nat) (ra : Int64) : Prop := ¬ InText code k0 ra

/-! ## A3. The first time a run meets a condition -/

/-- **The run reaches `post` at the first state that meets `stop`** (Kraken's `Eventually` with a stop: on every
path, every value the semantics leaves open, the run reaches a state that meets `stop`, no earlier state meets
`stop`, and that first state meets `post`). -/
inductive FirstReach (trans : MachineState → (MachineState → Prop) → Prop) (stop post : MachineState → Prop) :
    MachineState → Prop
  | done (s : MachineState) : stop s → post s → FirstReach trans stop post s
  | step (s : MachineState) (mid : MachineState → Prop) : ¬ stop s → trans s mid →
      (∀ m, mid m → FirstReach trans stop post m) → FirstReach trans stop post s

/-- **Back at the return address**: `pc` is `ra` and `rsp` is
as after a `ret` of the call made at `t`. -/
def BackAt (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  st.pc = ra ∧ st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8

end ConLecheX86.Check

namespace ConLecheX86.Check.V2

open ConLecheX86.Check
open Kraken (Labels WellFormedLayout)
open Kraken.X64.SysV Kraken.X64.Stack
open X86WP.Heap

/-! ## B1. The checked step -/

/-- The addresses of the `n` bytes at `p`, as the heap logic places them (modulo 2^64). -/
def InBlock (p : BitVec 64) (n : Nat) (x : Nat) : Prop :=
  ∃ i, i < n ∧ x = (p.toNat + i) % 2 ^ 64

/-- Every address of the access span `r` (Kraken's `Std.Rco Kraken.AddressBound`, bounds in `[0, 2^64]`) lies in
`S`. -/
def SpanIn (S : Nat → Prop) (r : Std.Rco Kraken.AddressBound) : Prop :=
  ∀ x : Nat, r.lower.val ≤ x → x < r.upper.val → S x

/-- **Kraken's `Effects.All` with every access request checked**: as `Kraken.Effects.All` (`Kraken/OmniSemantics.lean`),
except that a read request needs its span in `Rd`, a write request its span in `Wr`, an execute request its span
`Ex`. -/
def AllP (Rd Wr : Nat → Prop) (Ex : Std.Rco Int64 → Prop) (post : MachineState → Prop) : Effects → Prop
  | .done a => post a
  | .unimplemented _ => False
  | .gp_unaligned .. => False
  | .divide_error => False
  | .unaligned_sp .. => False
  | .nonmem_load .. => False
  | .nonmem_store .. => False
  | @Kraken.Effects.undefined _ α _ cont => ∀ v : α, AllP Rd Wr Ex post (cont v)
  | .require_read_access r cont => SpanIn Rd r ∧ AllP Rd Wr Ex post (cont ())
  | .require_write_access r cont => SpanIn Wr r ∧ AllP Rd Wr Ex post (cont ())
  | .require_exec_access p cont => Ex p ∧ AllP Rd Wr Ex post (cont ())

/-- **The checked step**: Kraken's step (`Executable.step`, the function of Kraken's `step1`), its access requests
checked. -/
def step1P (Rd Wr : Nat → Prop) (Ex : Std.Rco Int64 → Prop) (e : Executable) (s : MachineState)
    (post : MachineState → Prop) : Prop :=
  AllP Rd Wr Ex post (Executable.step e s .done)

/-! ## B2. The addresses of the text -/

/-- The bytes of the image of the data directives `ds`, the `i`-th of them at `addr i` (`imageFrom`'s cells). -/
def ImageAt [Labels] (addr : Nat → Int64) (ds : List Directive) (x : Nat) : Prop :=
  ∃ i d, ds[i]? = some d ∧ InBlock (addr i).toBitVec (dirImage d (addr i)).length x

/-- The bytes of the text's read-only image (`textImage`'s cells). -/
def ImageSet [Host] (code ro : Program) (k0 k1 : Nat) (x : Nat) : Prop :=
  ImageAt (fun i => Host.addrOf (k0 + i)) code x ∨ ImageAt (fun i => Host.addrOf (k1 + i)) ro x

/-- **Executable**: an instruction's span `[pc, pc + size)` lies in the
`.text` fragment at `k0` of the placement. -/
def ExecIn [Host] (code : Program) (k0 : Nat) (p : Std.Rco Int64) : Prop :=
  ∃ off len, off + len ≤ Host.exe.sizeBefore (k0 + code.length) - Host.exe.sizeBefore k0 ∧ off < off + len ∧
    p.lower = Host.addrOf k0 + Int64.ofNat off ∧ p.upper = p.lower + Int64.ofNat len

/-- **The text's instruction bytes**: the span that `ExecIn` names, `[addrOf k0, addrOf k0 + size)` with `size`
the bytes of the `.text` fragment, as addresses modulo 2^64 (as `InBlock` places every block). -/
def CodeSet [Host] (code : Program) (k0 : Nat) (x : Nat) : Prop :=
  InBlock (Host.addrOf k0).toBitVec (Host.exe.sizeBefore (k0 + code.length) - Host.exe.sizeBefore k0) x

/-! ## B3. The processor -/

/-- **The processor features a written form can need**, and three refusal tokens that are not features of a processor
(`wide`, `mxcsr`, `fill`: a form no encoding has, a form whose meaning in Kraken holds only at MXCSR's default, an
alignment directive in code). None is named (`Feature.named`), so a closed text has no form that needs one
(`formsNamed`) and the statement has no processor premise: no POPCNT, BMI1, BMI2, ADX, AVX or AVX2 form; no LZCNT
form (CPUID.80000001H:ECX[5] has no field in Kraken's state); no SSSE3 or SSE4.1 form (`pshufb`, `palignr`,
`pblendw`); no AVX-512 or SHA form; `wide` is a legacy SSE form at a width above 128 bits, which no encoding has.
`avx512` also stands for every form that names a vector register numbered 16 to 31 (`highNeeds`). No arm gives
`xsave`. `mxcsr` is the feature of every floating-point
form (`opFloat`, `avxFloat`): its result or flags depend on MXCSR (rounding control, DAZ, FTZ), which Kraken's state
does not hold (its arms compute as at MXCSR's default), so no hypothesis can name it and a closed text has no
floating-point form. `fill` is the "feature" of an alignment
directive in code (`.align N` or `.align N, p`, Kraken's `nopalign`): Kraken steps over it whatever its fill
(`Semantics.lean`, `nop _ | nopalign _ _ => next s`) and gives it a positive size, while the assembler fills it with the
bytes `p` (`.align N, 0` gives `00 00`, which run as `add %al, (%rax)`) or with no byte at all where the address is
already aligned; no hypothesis can name it, so a closed text has no alignment directive in its code (the reader
refuses `.align` in code as well). -/
inductive Feature
  | popcnt | bmi1 | bmi2 | adx | ssse3 | sse41 | avx | avx2
  | lzcnt | avx512 | sha | wide | xsave | mxcsr | fill
  deriving DecidableEq, Repr

/-- No feature is named: the statement has no processor premise. -/
def Feature.named : Feature → Bool
  | .popcnt | .bmi1 | .bmi2 | .adx | .avx | .avx2 => false
  | .ssse3 | .sse41 | .lzcnt | .avx512 | .sha | .wide | .xsave | .mxcsr | .fill => false

/-- The features a general-purpose form needs (none for the x86-64 base set). One arm per constructor of Kraken's
`Operation`, no wildcard: Lean checks that the match covers every constructor. -/
def opNeeds {w : Width} (op : Operation w) : List Feature :=
  match op with
  | .mov .. => []
  | .movsx .. => []
  | .movzx .. => []
  | .push .. => []
  | .pop .. => []
  | .setcc .. => []
  | .cmovcc .. => []
  | .movs .. => []
  | .stos .. => []
  | .lea .. => []
  | .add .. => []
  | .adc .. => []
  | .adcx .. => [.adx]
  | .adox .. => [.adx]
  | .inc .. => []
  | .dec .. => []
  | .neg .. => []
  | .sub .. => []
  | .sbb .. => []
  | .cmp .. => []
  | .mul .. => []
  | .mulx .. => [.bmi2]
  | .imul1 .. => []
  | .imul .. => []
  | .test .. => []
  | .and .. => []
  | .not .. => []
  | .or .. => []
  | .xor .. => []
  | .shl .. => []
  | .shr .. => []
  | .sar .. => []
  | .shld .. => []
  | .shrd .. => []
  | .rol .. => []
  | .ror .. => []
  | .rcl .. => []
  | .rcr .. => []
  | .bswap .. => []
  | .tzcnt .. => [.bmi1]
  | .lzcnt .. => [.lzcnt]
  | .bsr .. => []
  | .popcnt .. => [.popcnt]
  | .btc .. => []
  | .xchg .. => []
  | .rorx .. => [.bmi2]
  | .shlx .. => [.bmi2]
  | .shrx .. => [.bmi2]
  | .sarx .. => [.bmi2]
  | .div .. => []
  | .idiv .. => []
  | .cld .. => []
  | .std .. => []
  | .jcc .. => []
  | .jmp .. => []
  | .call .. => []
  | .ret .. => []
  | .nop .. => []
  | .nopalign .. => [.fill]
  | .prefetch .. => []

/-- A legacy SSE form: its features at 128 bits; above 128 bits it has no encoding (`wide`). One arm per width. -/
def legacyAt (w : AvxWidth) (fs : List Feature) : List Feature :=
  match w with
  | .W128 => fs
  | .W256 => [.wide]
  | .W512 => [.wide]

/-- A VEX move or VEX form of AVX at 128 and 256 bits. -/
def vexAt (w : AvxWidth) : List Feature :=
  match w with
  | .W128 => [.avx]
  | .W256 => [.avx]
  | .W512 => [.avx512]

/-- A VEX integer form: AVX at 128 bits, AVX2 at 256. -/
def vexIntAt (w : AvxWidth) : List Feature :=
  match w with
  | .W128 => [.avx]
  | .W256 => [.avx2]
  | .W512 => [.avx512]

/-- The features a vector form needs (SSE and SSE2 are in the x86-64 base set). One arm per constructor of Kraken's
`AvxOperation`, no wildcard: Lean checks that the match covers every constructor. -/
def avxNeeds {w : AvxWidth} (op : AvxOperation w) : List Feature :=
  match op with
  | .movups .. => legacyAt w []
  | .vmovups .. => vexAt w
  | .movaps .. => legacyAt w []
  | .vmovaps .. => vexAt w
  | .vmovdqa .. => vexAt w
  | .subps .. => legacyAt w []
  | .addps .. => legacyAt w []
  | .movdqu .. => legacyAt w []
  | .movdqa .. => legacyAt w []
  | .paddd .. => legacyAt w []
  | .pshufb .. => legacyAt w [.ssse3]
  | .pshufd .. => legacyAt w []
  | .palignr .. => legacyAt w [.ssse3]
  | .pblendw .. => legacyAt w [.sse41]
  | .vmovdqu .. => vexAt w
  | .vmovIn .. => vexAt w
  | .vmovOut .. => vexAt w
  | .vmovq .. => vexAt w
  | .vzeroupper .. => [.avx]
  | .sha256rnds2 .. => [.sha]
  | .sha256msg1 .. => [.sha]
  | .sha256msg2 .. => [.sha]
  | .vmovdqu32 .. => [.avx512]
  | .vmovdqa32 .. => [.avx512]
  | .vpaddd .. => [.avx512]
  | .vprord .. => [.avx512]
  | .vpsrld .. => [.avx512]
  | .vpternlogd .. => [.avx512]
  | .vpshufb .. => vexIntAt w
  | .vshufps .. => vexAt w
  | .vpermi2q .. => [.avx512]
  | .vpermi2d .. => [.avx512]
  | .vinserti64x4 .. => [.avx512]

/-- The register is one of `%xmm16`..`%xmm31` (or its `ymm` or `zmm` form). -/
def mmHigh (r : RegMm) : Bool :=
  match r with
  | .mm0 | .mm1 | .mm2 | .mm3 | .mm4 | .mm5 | .mm6 | .mm7
  | .mm8 | .mm9 | .mm10 | .mm11 | .mm12 | .mm13 | .mm14 | .mm15 => false
  | .mm16 | .mm17 | .mm18 | .mm19 | .mm20 | .mm21 | .mm22 | .mm23
  | .mm24 | .mm25 | .mm26 | .mm27 | .mm28 | .mm29 | .mm30 | .mm31 => true

/-- A vector register operand that is one of the upper sixteen. -/
def regHigh {w : AvxWidth} : AvxReg w → Bool
  | .xmm r => mmHigh r
  | .ymm r => mmHigh r
  | .zmm r => mmHigh r

/-- A vector register-or-memory operand that is one of the upper sixteen registers (a memory operand is not). -/
def rmHigh {w : AvxWidth} : AvxRegOrMem w → Bool
  | .avx r => regHigh r
  | .mem _ => false

/-- **The form names a vector register numbered 16 to 31**, in any operand (one arm per constructor of Kraken's
`AvxOperation`; Lean checks that the match covers every constructor). Kraken runs such a form like the same form on registers 0-15; the processor has these
registers only in the EVEX encoding (AVX-512F, and AVX-512VL at 128 and 256 bits), and a legacy SSE form has no
encoding that names one (Intel SDM Vol. 2A, 2.6). -/
def avxNamesHigh {w : AvxWidth} (op : AvxOperation w) : Bool :=
  match op with
  | .movups a0 a1 => rmHigh a0 || rmHigh a1
  | .vmovups a0 a1 => rmHigh a0 || rmHigh a1
  | .movaps a0 a1 => rmHigh a0 || rmHigh a1
  | .vmovaps a0 a1 => rmHigh a0 || rmHigh a1
  | .vmovdqa a0 a1 => rmHigh a0 || rmHigh a1
  | .subps a0 a1 => rmHigh a0 || rmHigh a1
  | .addps a0 a1 => rmHigh a0 || rmHigh a1
  | .movdqu a0 a1 => rmHigh a0 || rmHigh a1
  | .movdqa a0 a1 => rmHigh a0 || rmHigh a1
  | .paddd a0 a1 => rmHigh a0 || rmHigh a1
  | .pshufb a0 a1 => rmHigh a0 || rmHigh a1
  | .pshufd a0 a1 _ => rmHigh a0 || rmHigh a1
  | .palignr a0 a1 _ => rmHigh a0 || rmHigh a1
  | .pblendw a0 a1 _ => rmHigh a0 || rmHigh a1
  | .vmovdqu a0 a1 => rmHigh a0 || rmHigh a1
  | .vmovIn _ a1 _ => regHigh a1
  | .vmovOut _ _ a2 => regHigh a2
  | .vmovq a0 a1 => regHigh a0 || regHigh a1
  | .vzeroupper => false
  | .sha256rnds2 a0 a1 => rmHigh a0 || rmHigh a1
  | .sha256msg1 a0 a1 => rmHigh a0 || rmHigh a1
  | .sha256msg2 a0 a1 => rmHigh a0 || rmHigh a1
  | .vmovdqu32 a0 a1 => rmHigh a0 || rmHigh a1
  | .vmovdqa32 a0 a1 => rmHigh a0 || rmHigh a1
  | .vpaddd a0 a1 a2 => rmHigh a0 || rmHigh a1 || rmHigh a2
  | .vprord a0 a1 _ => rmHigh a0 || rmHigh a1
  | .vpsrld a0 a1 _ => rmHigh a0 || rmHigh a1
  | .vpternlogd a0 a1 a2 _ => rmHigh a0 || rmHigh a1 || rmHigh a2
  | .vpshufb a0 a1 a2 => rmHigh a0 || rmHigh a1 || rmHigh a2
  | .vshufps a0 a1 a2 _ => rmHigh a0 || rmHigh a1 || rmHigh a2
  | .vpermi2q a0 a1 a2 => rmHigh a0 || rmHigh a1 || rmHigh a2
  | .vpermi2d a0 a1 a2 => rmHigh a0 || rmHigh a1 || rmHigh a2
  | .vinserti64x4 a0 a1 a2 _ => rmHigh a0 || rmHigh a1 || rmHigh a2

/-- The features the operands of a vector form add: AVX-512 when one is an upper register (the reader `AsmRead`
takes registers 0-15 only, and the statement does not lean on it). -/
def highNeeds {w : AvxWidth} (op : AvxOperation w) : List Feature :=
  if avxNamesHigh op then [.avx512] else []

/-- **A general-purpose form is a floating-point form**: its arm in Kraken's `Operation.interp` reaches
Lean's `Float32` (`sseBinOp`, `Kraken/X64/Semantics.lean`): none does. One arm per constructor, no wildcard
(each value read from the form's arm in `Operation.interp`; Lean checks that the match covers every constructor;
Kraken's syntax has no x87 form). -/
def opFloat {w : Width} (op : Operation w) : Bool :=
  match op with
  | .mov .. => false
  | .movsx .. => false
  | .movzx .. => false
  | .push .. => false
  | .pop .. => false
  | .setcc .. => false
  | .cmovcc .. => false
  | .movs .. => false
  | .stos .. => false
  | .lea .. => false
  | .add .. => false
  | .adc .. => false
  | .adcx .. => false
  | .adox .. => false
  | .inc .. => false
  | .dec .. => false
  | .neg .. => false
  | .sub .. => false
  | .sbb .. => false
  | .cmp .. => false
  | .mul .. => false
  | .mulx .. => false
  | .imul1 .. => false
  | .imul .. => false
  | .test .. => false
  | .and .. => false
  | .not .. => false
  | .or .. => false
  | .xor .. => false
  | .shl .. => false
  | .shr .. => false
  | .sar .. => false
  | .shld .. => false
  | .shrd .. => false
  | .rol .. => false
  | .ror .. => false
  | .rcl .. => false
  | .rcr .. => false
  | .bswap .. => false
  | .tzcnt .. => false
  | .lzcnt .. => false
  | .bsr .. => false
  | .popcnt .. => false
  | .btc .. => false
  | .xchg .. => false
  | .rorx .. => false
  | .shlx .. => false
  | .shrx .. => false
  | .sarx .. => false
  | .div .. => false
  | .idiv .. => false
  | .cld .. => false
  | .std .. => false
  | .jcc .. => false
  | .jmp .. => false
  | .call .. => false
  | .ret .. => false
  | .nop .. => false
  | .nopalign .. => false
  | .prefetch .. => false

/-- **A vector form is a floating-point form**: its arm in Kraken's `AvxOperation.interp` reaches Lean's
`Float32` (`sseBinOp`, `Kraken/X64/Semantics.lean`). One arm per
constructor, no wildcard (as `opFloat`). -/
def avxFloat {w : AvxWidth} (op : AvxOperation w) : Bool :=
  match op with
  | .movups .. => false
  | .vmovups .. => false
  | .movaps .. => false
  | .vmovaps .. => false
  | .vmovdqa .. => false
  | .subps .. => true
  | .addps .. => true
  | .movdqu .. => false
  | .movdqa .. => false
  | .paddd .. => false
  | .pshufb .. => false
  | .pshufd .. => false
  | .palignr .. => false
  | .pblendw .. => false
  | .vmovdqu .. => false
  | .vmovIn .. => false
  | .vmovOut .. => false
  | .vmovq .. => false
  | .vzeroupper .. => false
  | .sha256rnds2 .. => false
  | .sha256msg1 .. => false
  | .sha256msg2 .. => false
  | .vmovdqu32 .. => false
  | .vmovdqa32 .. => false
  | .vpaddd .. => false
  | .vprord .. => false
  | .vpsrld .. => false
  | .vpternlogd .. => false
  | .vpshufb .. => false
  | .vshufps .. => false
  | .vpermi2q .. => false
  | .vpermi2d .. => false
  | .vinserti64x4 .. => false

/-- The feature a floating-point form adds. -/
def floatNeeds (b : Bool) : List Feature := if b then [.mxcsr] else []

/-- **The features an instruction needs** (part of the statement). The
constructor and the width decide it, and for a vector form also whether an operand is an upper register. -/
def instrNeeds : Instr → List Feature
  | .regular _ _ op => floatNeeds (opFloat op) ++ opNeeds op
  | .avx _ _ op => floatNeeds (avxFloat op) ++ highNeeds op ++ avxNeeds op

/-- **Every instruction of the text needs only named features** (decided on the concrete text). -/
def formsNamedB (code : Program) : Bool :=
  code.all fun d => match d with
    | .instr i => (instrNeeds i).all Feature.named
    | _ => true

/-- **The text is closed (part B)**: part A's `ClosedText`, and every instruction of its `.text` needs only named
features (`formsNamedB`). No feature is named, so the text has no form that needs a processor feature beyond
x86-64 itself: no POPCNT, BMI1, BMI2, ADX, AVX, AVX2, `lzcnt`, AVX-512 or SHA
form, no vector register numbered 16 to 31, no floating-point form and no alignment directive. -/
structure ClosedText (code ro : Program) : Prop where
  base : ConLecheX86.Check.ClosedText code ro
  formsNamed : formsNamedB code = true

/-! ## B4. What a return keeps, and the two entries of the two-call form -/

/-- **The machine state a return keeps**: the set of mapped data addresses: no byte became mapped or unmapped.
It holds at the end of every checked run
of every text, so it adds no work to a proof of a text;
it is stated so that a later semantics that maps or unmaps memory cannot go unnoticed. -/
def KeptAtReturn (t s : MachineData) : Prop :=
  ∀ x : BitVec 64, x ∈ s.dmem ↔ x ∈ t.dmem

/-- The first entry's label of the two-call form (`cl_parse`). -/
def PARSE_ENTRY : Kraken.Label := "cl_parse"

/-- The second entry's label of the two-call form (`cl_fold`). -/
def FOLD_ENTRY : Kraken.Label := "cl_fold"

/-- `cl_parse`'s answer "the region now holds a finished parse" (the layout table's `ANS_PARSED`). Not a verdict. -/
def PARSED : BitVec 64 := 4#64

end ConLecheX86.Check.V2
