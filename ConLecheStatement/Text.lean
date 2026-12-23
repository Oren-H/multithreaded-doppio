module

public import Kraken.X64.OmniSemantics
public import ConLecheStatement.KrakenWP.Host
public import Kraken.X64.LabelSet
public import ConLecheStatement.Heap

open Kraken.X64

/-!
# The written text: its placement, its image in memory, and what "closed" means

DEFINITIONS ONLY. The object of the statement is an assembly TEXT read into the directives of Kraken's x86-64
semantics: the list `code` of the directives of its `.text` and the list `ro` of the directives of its `.rodata`.
This module says

* where a text sits: `Code c k`, the directives `c` are the host program's directives from index `k`; the statement
  quantifies over every host program and every layout of it that Kraken admits;
* what its data directives put in memory: `textImage`, read-only cells;
* which addresses are the text's instructions (`ExecIn`, `CodeSet`, `InText`) and its data (`ImageSet`);
* when a text is CLOSED (`V2.ClosedText`): it uses no label of its surroundings, defines no label twice, holds no
  instruction in its `.rodata`, is small enough to be placed, and has only instruction forms of the x86-64 base set
  (`formsNamedB`; the tables below give each form of Kraken's syntax the processor feature it needs, and no feature
  is admitted).

Nothing here names a function of con-leche or a program.
-/

@[expose] public section

namespace ConLecheX86.Check

open Kraken (Labels WellFormedLayout)
open X86WP.Heap

/-! ## 1. The text and its placement -/

/-- The fragment `c` sits at index `k` of the host program. -/
abbrev Code [Host] (c : Program) (k : Nat) : Prop := c.IsInfixAt Host.prog k

/-- A directive is an instruction, or one of the directives that fill code (`.align`, `.nop n`, `.nops`), whose bytes
Kraken does not give. -/
def isInstrDir : Directive → Bool
  | .instr _ | .align .. | .nop _ | .nops _ => true
  | .label _ | .byteArray _ | .word .. => false

/-- The fewest bytes a directive can take in a layout: an instruction at least one, a label none, a data directive
its own size (Kraken's `Layout.size` with every instruction one byte long). -/
def minSize : Directive → Nat
  | .instr _ => 1
  | .label _ => 0
  | .byteArray arr => arr.size
  | .word n _ => n
  | .align .. => 0
  | .nop _ => 1
  | .nops n => n

/-- **The labels of the text are closed**: every label any of its directives uses (a jump, a call, an address, a
data word) is a label of the text itself, and no label is defined twice; its `.rodata` holds data only (labels, data
words, byte arrays: no instruction; its `.text` may hold data directives too, and `textImage` gives their bytes as
well); it is small enough to be placed (at most 2^40 bytes when every instruction takes one byte). The last two make
the premises of the statement satisfiable at every closed text: Kraken's layouts require distinct labels and a
program below 2^64 bytes, so a text with a label defined twice would have no placement at all and would meet the
statement without saying anything. -/
structure ClosedText (code ro : Program) : Prop where
  /-- No directive names a label from outside the written text. -/
  labelsClosed : ∀ l ∈ Program.usedLabels (code ++ ro), l ∈ Kraken.Program.labels (code ++ ro)
  /-- No label is defined twice. -/
  labelsNodup : (Kraken.Program.labels (code ++ ro)).Nodup
  /-- The `.rodata` holds no instruction. -/
  roData : ∀ d ∈ ro, isInstrDir d = false
  /-- The text fits in 2^40 bytes at one byte per instruction. -/
  textSmall : ((code ++ ro).map minSize).sum ≤ 2 ^ 40

instance (code ro : Program) : Decidable (ClosedText code ro) :=
  if h₂ : ∀ l ∈ Program.usedLabels (code ++ ro), l ∈ Kraken.Program.labels (code ++ ro) then
    if h₃ : (Kraken.Program.labels (code ++ ro)).Nodup then
      if h₄ : ∀ d ∈ ro, isInstrDir d = false then
        if h₅ : ((code ++ ro).map minSize).sum ≤ 2 ^ 40 then isTrue ⟨h₂, h₃, h₄, h₅⟩
        else isFalse fun h => h₅ h.textSmall
      else isFalse fun h => h₄ h.roData
    else isFalse fun h => h₃ h.labelsNodup
  else isFalse fun h => h₂ h.labelsClosed

/-! ## 2. The text's data in memory -/

/-- **The bytes a data directive puts in memory at the address `a`** (what the assembler and the loader make of
it): a byte array its bytes; a data word of `n` bytes its value, little-endian; anything else (a label, an
instruction) no byte. -/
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
`.rodata` fragment at `k1`, its bytes at its address in the host's layout. The prelude and the pin list that a text
holds are part of it. -/
def textImage [Host] (code ro : Program) (k0 k1 : Nat) : SepProp :=
  imageFrom (fun i => Host.addrOf (k0 + i)) code 0 ∗ imageFrom (fun i => Host.addrOf (k1 + i)) ro 0

/-! ## 3. The text's addresses -/

/-- The `.text` fragment at `k0` covers the address `a`. -/
def InText [Host] (code : Program) (k0 : Nat) (a : Int64) : Prop :=
  ∃ off, off < Host.exe.sizeBefore (k0 + code.length) - Host.exe.sizeBefore k0 ∧
    a = Host.addrOf k0 + Int64.ofNat off

/-- **The return address is not an address of the written `.text`.** -/
def ReturnOutside [Host] (code : Program) (k0 : Nat) (ra : Int64) : Prop := ¬ InText code k0 ra

end ConLecheX86.Check

namespace ConLecheX86.Check.V2

open ConLecheX86.Check
open Kraken (Labels WellFormedLayout)
open X86WP.Heap

/-- The addresses of the `n` bytes at `p`, as the memory predicates place them (modulo 2^64). -/
def InBlock (p : BitVec 64) (n : Nat) (x : Nat) : Prop :=
  ∃ i, i < n ∧ x = (p.toNat + i) % 2 ^ 64

/-- The bytes of the image of the data directives `ds`, the `i`-th of them at `addr i` (`imageFrom`'s cells). -/
def ImageAt [Labels] (addr : Nat → Int64) (ds : List Directive) (x : Nat) : Prop :=
  ∃ i d, ds[i]? = some d ∧ InBlock (addr i).toBitVec (dirImage d (addr i)).length x

/-- The bytes of the text's read-only image (`textImage`'s cells). -/
def ImageSet [Host] (code ro : Program) (k0 k1 : Nat) (x : Nat) : Prop :=
  ImageAt (fun i => Host.addrOf (k0 + i)) code x ∨ ImageAt (fun i => Host.addrOf (k1 + i)) ro x

/-- **Executable**: an instruction's span `[pc, pc + size)` lies in the `.text` fragment at `k0` of the
placement. -/
def ExecIn [Host] (code : Program) (k0 : Nat) (p : Std.Rco Int64) : Prop :=
  ∃ off len, off + len ≤ Host.exe.sizeBefore (k0 + code.length) - Host.exe.sizeBefore k0 ∧ off < off + len ∧
    p.lower = Host.addrOf k0 + Int64.ofNat off ∧ p.upper = p.lower + Int64.ofNat len

/-- **The text's instruction bytes**: the span that `ExecIn` names, `[addrOf k0, addrOf k0 + size)` with `size`
the bytes of the `.text` fragment, as addresses modulo 2^64 (as `InBlock` places every block). -/
def CodeSet [Host] (code : Program) (k0 : Nat) (x : Nat) : Prop :=
  InBlock (Host.addrOf k0).toBitVec (Host.exe.sizeBefore (k0 + code.length) - Host.exe.sizeBefore k0) x

/-! ## 4. The instruction forms of a closed text: the x86-64 base set only -/

/-- **What an instruction form can need beyond the x86-64 base set**: the processor features of the forms in
Kraken's syntax, and three refusal tokens that are no features of a processor: `wide` (a legacy SSE form above 128
bits, which no encoding has), `mxcsr` (a floating-point form, whose result depends on the rounding control that
Kraken's state does not hold) and `fill` (an alignment directive in code, whose bytes Kraken does not fix). `avx512`
also stands for every form that names a vector register numbered 16 to 31. -/
inductive Feature
  | popcnt | bmi1 | bmi2 | adx | ssse3 | sse41 | avx | avx2
  | lzcnt | avx512 | sha | wide | xsave | mxcsr | fill
  deriving DecidableEq, Repr

/-- **No feature is admitted**: a closed text has no form that needs one, so the statement has no premise about the
processor. -/
def Feature.named : Feature → Bool
  | .popcnt | .bmi1 | .bmi2 | .adx | .avx | .avx2 => false
  | .ssse3 | .sse41 | .lzcnt | .avx512 | .sha | .wide | .xsave | .mxcsr | .fill => false

/-- The features a general-purpose form needs (none for the x86-64 base set): one arm per constructor of Kraken's
`Operation`, no wildcard. -/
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
  | .bsf .. => []
  | .bt .. => []
  | .bts .. => []
  | .btr .. => []
  | .jrcxz .. => []
  | .loop .. => []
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
  | .prefetch .. => []

/-- A legacy SSE form: its features at 128 bits; none of its encodings is wider. -/
def legacyAt (w : AvxWidth) (fs : List Feature) : List Feature :=
  match w with
  | .W128 => fs
  | .W256 => [.wide]
  | .W512 => [.wide]

/-- A VEX move or a VEX form of AVX at 128 and 256 bits. -/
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

/-- The features a vector form needs (SSE and SSE2 are in the x86-64 base set): one arm per constructor of Kraken's
`AvxOperation`, no wildcard. -/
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
  | .padd .. => legacyAt w []
  | .pand .. => legacyAt w []
  | .pandn .. => legacyAt w []
  | .por .. => legacyAt w []
  | .pxor .. => legacyAt w []
  | .psll .. => legacyAt w []
  | .psrl .. => legacyAt w []
  | .punpckl .. => legacyAt w []
  | .punpckh .. => legacyAt w []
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
  | .vpadd .. => vexIntAt w
  | .vpsll .. => vexIntAt w
  | .vpsrl .. => vexIntAt w
  | .vpand .. => vexIntAt w
  | .vpandn .. => vexIntAt w
  | .vpor .. => vexIntAt w
  | .vpxor .. => vexIntAt w
  | .vpunpckl .. => vexIntAt w
  | .vpunpckh .. => vexIntAt w
  | .vpror .. => [.avx512]
  | .vperm2i128 .. => [.avx2]
  | .vpternlogd .. => [.avx512]
  | .vpshufb .. => vexIntAt w
  | .vshufps .. => vexAt w
  | .vpermi2 .. => [.avx512]
  | .vinserti64x4 .. => [.avx512]

/-- The register is one of `%xmm16` to `%xmm31` (or its `ymm` or `zmm` form). -/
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

/-- A shift count that is read from an upper register. -/
def countHigh : AvxShiftCount → Bool
  | .regOrMem rm => rmHigh rm
  | .imm8 _ => false

/-- **The form names a vector register numbered 16 to 31**, in any operand: one arm per constructor of Kraken's
`AvxOperation`. The processor has these registers only in the EVEX encoding (AVX-512), and a legacy SSE form has no
encoding that names one. -/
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
  | .padd _ a0 a1 => rmHigh a0 || rmHigh a1
  | .pand a0 a1 => rmHigh a0 || rmHigh a1
  | .pandn a0 a1 => rmHigh a0 || rmHigh a1
  | .por a0 a1 => rmHigh a0 || rmHigh a1
  | .pxor a0 a1 => rmHigh a0 || rmHigh a1
  | .psll _ a0 c => rmHigh a0 || countHigh c
  | .psrl _ a0 c => rmHigh a0 || countHigh c
  | .punpckl _ a0 a1 => rmHigh a0 || rmHigh a1
  | .punpckh _ a0 a1 => rmHigh a0 || rmHigh a1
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
  | .vpadd _ a0 a1 a2 => rmHigh a0 || rmHigh a1 || rmHigh a2
  | .vpsll _ a0 a1 c => rmHigh a0 || rmHigh a1 || countHigh c
  | .vpsrl _ a0 a1 c => rmHigh a0 || rmHigh a1 || countHigh c
  | .vpand a0 a1 a2 => rmHigh a0 || rmHigh a1 || rmHigh a2
  | .vpandn a0 a1 a2 => rmHigh a0 || rmHigh a1 || rmHigh a2
  | .vpor a0 a1 a2 => rmHigh a0 || rmHigh a1 || rmHigh a2
  | .vpxor a0 a1 a2 => rmHigh a0 || rmHigh a1 || rmHigh a2
  | .vpunpckl _ a0 a1 a2 => rmHigh a0 || rmHigh a1 || rmHigh a2
  | .vpunpckh _ a0 a1 a2 => rmHigh a0 || rmHigh a1 || rmHigh a2
  | .vpror _ a0 a1 _ => rmHigh a0 || rmHigh a1
  | .vperm2i128 a0 a1 a2 _ => rmHigh a0 || rmHigh a1 || rmHigh a2
  | .vpternlogd a0 a1 a2 _ => rmHigh a0 || rmHigh a1 || rmHigh a2
  | .vpshufb a0 a1 a2 => rmHigh a0 || rmHigh a1 || rmHigh a2
  | .vshufps a0 a1 a2 _ => rmHigh a0 || rmHigh a1 || rmHigh a2
  | .vpermi2 _ a0 a1 a2 => rmHigh a0 || rmHigh a1 || rmHigh a2
  | .vinserti64x4 a0 a1 a2 _ => rmHigh a0 || rmHigh a1 || rmHigh a2

/-- The features the operands of a vector form add: AVX-512 when one is an upper register. -/
def highNeeds {w : AvxWidth} (op : AvxOperation w) : List Feature :=
  if avxNamesHigh op then [.avx512] else []

/-- **A general-purpose form is a floating-point form**: none is. One arm per constructor of Kraken's `Operation`, no
wildcard. -/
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
  | .bsf .. => false
  | .bt .. => false
  | .bts .. => false
  | .btr .. => false
  | .jrcxz .. => false
  | .loop .. => false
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
  | .prefetch .. => false

/-- **A vector form is a floating-point form**: its meaning in Kraken goes through Lean's `Float32`. One arm per
constructor of Kraken's `AvxOperation`, no wildcard. -/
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
  | .padd .. => false
  | .pand .. => false
  | .pandn .. => false
  | .por .. => false
  | .pxor .. => false
  | .psll .. => false
  | .psrl .. => false
  | .punpckl .. => false
  | .punpckh .. => false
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
  | .vpadd .. => false
  | .vpsll .. => false
  | .vpsrl .. => false
  | .vpand .. => false
  | .vpandn .. => false
  | .vpor .. => false
  | .vpxor .. => false
  | .vpunpckl .. => false
  | .vpunpckh .. => false
  | .vpror .. => false
  | .vperm2i128 .. => false
  | .vpternlogd .. => false
  | .vpshufb .. => false
  | .vshufps .. => false
  | .vpermi2 .. => false
  | .vinserti64x4 .. => false

/-- The token a floating-point form adds. -/
def floatNeeds (b : Bool) : List Feature := if b then [.mxcsr] else []

/-- **The features an instruction needs**: the constructor and the width decide it, and for a vector form also whether
an operand is an upper register. -/
def instrNeeds : Instr → List Feature
  | .regular _ _ op => floatNeeds (opFloat op) ++ opNeeds op
  | .avx _ _ op => floatNeeds (avxFloat op) ++ highNeeds op ++ avxNeeds op

/-- **Every instruction of the text needs admitted features only**; as none is admitted, every instruction is a form of
the x86-64 base set (SSE and SSE2 included): no POPCNT, BMI1, BMI2, ADX, AVX, AVX2, LZCNT, AVX-512 or SHA form, no
vector register numbered 16 to 31, no floating-point form and no alignment directive in code. -/
def formsNamedB (code : Program) : Bool :=
  code.all fun d => match d with
    | .instr i => (instrNeeds i).all Feature.named
    | .align .. | .nop _ | .nops _ => Feature.named .fill
    | .label _ | .byteArray _ | .word .. => true

/-- **The text is closed**: its labels are closed, its `.rodata` holds data only and it can be placed
(`Check.ClosedText`), and every instruction of its `.text` is a form of the x86-64 base set (`formsNamedB`). -/
structure ClosedText (code ro : Program) : Prop where
  base : ConLecheX86.Check.ClosedText code ro
  formsNamed : formsNamedB code = true

instance (code ro : Program) : Decidable (ClosedText code ro) :=
  if h₁ : ConLecheX86.Check.ClosedText code ro then
    if h₂ : formsNamedB code = true then isTrue ⟨h₁, h₂⟩ else isFalse fun h => h₂ h.formsNamed
  else isFalse fun h => h₁ h.base

end ConLecheX86.Check.V2
