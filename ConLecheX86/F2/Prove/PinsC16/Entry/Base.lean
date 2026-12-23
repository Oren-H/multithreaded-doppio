import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.PinsC16.PadsKeep
import Kraken.X64.Parser
import ConLecheX86Text.F2
import ConLecheX86.Prove.Pins.ReadSpec
import ConLecheX86Text.Pins1b
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F7.MajorIsProof
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model
open_if_ns ConLecheX86.Model.Pins
open ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.PinsC16.Entry
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.PinsC16
open ConLecheX86.Prove.Pins hiding BlobArgs BlobRes DeclLive EntArgs EntRes Env EnvAcc EnvCells EnvKeep EnvKeepB EnvOK IdRes StoreEnvOK TabDec pnBlobC pnEntryC pnIdnameC
open_if_ns ConLecheX86.F2.Prove.Pins

open ConLecheX86.Prove.F1
open_if_ns ConLecheX86.F2.Prove.PinsC16

def b0 : Program := ⸨prog|
pn_entry:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movq %rdi, %rbx
  movq %rsi, %rbp
  movq (%rbx), %rax
  movabsq $1099511627775, %rcx
  andq %rax, %rcx
  movabsq $281474976710655, %rsi
  andq %rax, %rsi
  movabsq $72057594037927935, %rdi
  andq %rax, %rdi
  movabsq $189555352155, %rdx
  cmpq %rdx, %rcx
  je pn_entry__a
  movabsq $12422752156525147, %rdx
  cmpq %rdx, %rdi
  je pn_entry__lam
  movabsq $48526477107803, %rdx
  cmpq %rdx, %rsi
  je pn_entry__ns
  movabsq $189555483227, %rdx
  cmpq %rdx, %rcx
  je pn_entry__c
  movabsq $48526174593627, %rdx
  cmpq %rdx, %rsi
  je pn_entry__fa
  movabsq $189555417691, %rdx
  cmpq %rdx, %rcx
  je pn_entry__b
  movabsq $189556335195, %rdx
  cmpq %rdx, %rcx
  je pn_entry__p
  movabsq $48526393090651, %rdx
  cmpq %rdx, %rsi
  je pn_entry__ln
  movabsq $189556531803, %rdx
  cmpq %rdx, %rcx
  je pn_entry__s
  movabsq $48526476976731, %rdx
  cmpq %rdx, %rsi
  je pn_entry__ls
  movabsq $48526393221723, %rdx
  cmpq %rdx, %rsi
  je pn_entry__nn
  movabsq $48526426645083, %rdx
  cmpq %rdx, %rsi
  je pn_entry__lp
  movabsq $189555679835, %rdx
  cmpq %rdx, %rcx
  je pn_entry__f
  movabsq $48526242095707, %rdx
  cmpq %rdx, %rsi
  je pn_entry__le
  movabsq $48525839442523, %rdx
  cmpq %rdx, %rsi
  je pn_entry__lmax
  movabsq $48525772333659, %rdx
  cmpq %rdx, %rsi
  je pn_entry__limax
  movabsq $3180230131355230811, %rdx
  cmpq %rdx, %rax
  je pn_entry__lstr
  jmp cl_exhausted⸩

def ba : Program := ⸨prog|
pn_entry__a:
  leaq 5(%rbx), %rdi
  movq %rbp, %rsi
  movl $3, %edx
  callq pn_ref
  movq %rax, %r12
  cmpb $44, (%rdx)
  jne cl_exhausted
  leaq 1(%rdx), %rdi
  movq %rbp, %rsi
  movl $3, %edx
  callq pn_ref
  movq %rax, %r13
  cmpb $93, (%rdx)
  jne cl_exhausted
  leaq 1(%rdx), %rbx
  movq %r12, %rdi
  movq %r13, %rsi
  callq st_mk_app
  jmp pn_entry__retexpr⸩

def blam : Program := ⸨prog|
pn_entry__lam:
  leaq 7(%rbx), %rdi
  movq %rbp, %rsi
  movl $3, %edx
  callq pn_ref
  movq %rax, %r12
  cmpb $44, (%rdx)
  jne cl_exhausted
  leaq 1(%rdx), %rdi
  movq %rbp, %rsi
  movl $3, %edx
  callq pn_ref
  movq %rax, %r13
  cmpb $93, (%rdx)
  jne cl_exhausted
  leaq 1(%rdx), %rbx
  movq %r12, %rdi
  movq %r13, %rsi
  callq st_mk_lam
  jmp pn_entry__retexpr⸩

def bns : Program := ⸨prog|
pn_entry__ns:
  leaq 6(%rbx), %rdi
  movq %rbp, %rsi
  movl $1, %edx
  callq pn_ref
  movq %rax, %r12
  cmpb $44, (%rdx)
  jne cl_exhausted
  leaq 1(%rdx), %rdi
  leaq 2(%rdx), %r13
  callq pn_str
  cmpb $93, (%rdx)
  jne cl_exhausted
  leaq 1(%rdx), %rbx
  movq %r13, %rdi
  movq %rax, %rsi
  callq st_intern_str
  movq %r12, %rdi
  movq %rax, %rsi
  callq st_mk_nstr
  movabsq $4294967296, %rcx
  orq %rcx, %rax
  jmp pn_entry__ret⸩

def bc : Program := ⸨prog|
pn_entry__c:
  leaq 5(%rbx), %rdi
  movq %rbp, %rsi
  movl $1, %edx
  callq pn_ref
  movq %rax, %r12
  cmpb $44, (%rdx)
  jne cl_exhausted
  cmpb $91, 1(%rdx)
  jne cl_exhausted
  leaq 2(%rdx), %rbx
  xorl %r13d, %r13d
  cmpb $93, (%rbx)
  je pn_entry__cend⸩

def bclist : Program := ⸨prog|
pn_entry__clist:
  cmpq $4096, %r13
  jae cl_exhausted
  movq %rbx, %rdi
  movq %rbp, %rsi
  movl $2, %edx
  callq pn_ref
  movq 840(%r14), %rcx
  movl %eax, 16384(%rcx,%r13,4)
  addq $1, %r13
  movq %rdx, %rbx
  cmpb $44, (%rbx)
  jne pn_entry__cend
  addq $1, %rbx
  jmp pn_entry__clist⸩

def bcend : Program := ⸨prog|
pn_entry__cend:
  cmpb $93, (%rbx)
  jne cl_exhausted
  cmpb $93, 1(%rbx)
  jne cl_exhausted
  addq $2, %rbx
  movq 840(%r14), %rdi
  addq $16384, %rdi
  movq %r13, %rsi
  callq st_mk_llist
  movq %r12, %rdi
  movq %rax, %rsi
  callq st_mk_const
  jmp pn_entry__retexpr⸩

def bfa : Program := ⸨prog|
pn_entry__fa:
  leaq 6(%rbx), %rdi
  movq %rbp, %rsi
  movl $3, %edx
  callq pn_ref
  movq %rax, %r12
  cmpb $44, (%rdx)
  jne cl_exhausted
  leaq 1(%rdx), %rdi
  movq %rbp, %rsi
  movl $3, %edx
  callq pn_ref
  movq %rax, %r13
  cmpb $93, (%rdx)
  jne cl_exhausted
  leaq 1(%rdx), %rbx
  movq %r12, %rdi
  movq %r13, %rsi
  callq st_mk_pi
  jmp pn_entry__retexpr⸩

def bb : Program := ⸨prog|
pn_entry__b:
  leaq 5(%rbx), %rdi
  callq ps_nat
  cmpb $93, (%rdx)
  jne cl_exhausted
  leaq 1(%rdx), %rbx
  movq %rax, %rdi
  callq st_mk_bvar
  jmp pn_entry__retexpr⸩

def bp : Program := ⸨prog|
pn_entry__p:
  leaq 5(%rbx), %rdi
  movq %rbp, %rsi
  movl $1, %edx
  callq pn_ref
  movq %rax, %r12
  cmpb $44, (%rdx)
  jne cl_exhausted
  leaq 1(%rdx), %rdi
  callq ps_nat
  movq %rax, %r13
  cmpb $44, (%rdx)
  jne cl_exhausted
  leaq 1(%rdx), %rdi
  movq %rbp, %rsi
  movl $3, %edx
  callq pn_ref
  cmpb $93, (%rdx)
  jne cl_exhausted
  leaq 1(%rdx), %rbx
  movq %r12, %rdi
  movq %r13, %rsi
  movq %rax, %rdx
  callq st_mk_proj
  jmp pn_entry__retexpr⸩

def bln : Program := ⸨prog|
pn_entry__ln:
  leaq 6(%rbx), %rdi
  callq ps_nat
  cmpb $93, (%rdx)
  jne cl_exhausted
  leaq 1(%rdx), %rbx
  movq %rax, %rdi
  callq st_mk_natlit
  jmp pn_entry__retexpr⸩

def bs : Program := ⸨prog|
pn_entry__s:
  leaq 5(%rbx), %rdi
  movq %rbp, %rsi
  movl $2, %edx
  callq pn_ref
  cmpb $93, (%rdx)
  jne cl_exhausted
  leaq 1(%rdx), %rbx
  movq %rax, %rdi
  callq st_mk_sort
  jmp pn_entry__retexpr⸩

def bls : Program := ⸨prog|
pn_entry__ls:
  leaq 6(%rbx), %rdi
  movq %rbp, %rsi
  movl $2, %edx
  callq pn_ref
  cmpb $93, (%rdx)
  jne cl_exhausted
  leaq 1(%rdx), %rbx
  movq %rax, %rdi
  callq st_mk_lsucc
  jmp pn_entry__retlevel⸩

def bnn : Program := ⸨prog|
pn_entry__nn:
  leaq 6(%rbx), %rdi
  movq %rbp, %rsi
  movl $1, %edx
  callq pn_ref
  movq %rax, %r12
  cmpb $44, (%rdx)
  jne cl_exhausted
  leaq 1(%rdx), %rdi
  callq ps_nat
  cmpb $93, (%rdx)
  jne cl_exhausted
  leaq 1(%rdx), %rbx
  movq %r12, %rdi
  movq %rax, %rsi
  callq st_mk_nnum
  movabsq $4294967296, %rcx
  orq %rcx, %rax
  jmp pn_entry__ret⸩

def blp : Program := ⸨prog|
pn_entry__lp:
  leaq 6(%rbx), %rdi
  movq %rbp, %rsi
  movl $1, %edx
  callq pn_ref
  cmpb $93, (%rdx)
  jne cl_exhausted
  leaq 1(%rdx), %rbx
  movq %rax, %rdi
  callq st_mk_lparam
  jmp pn_entry__retlevel⸩

def bf : Program := ⸨prog|
pn_entry__f:
  leaq 5(%rbx), %rdi
  callq ps_nat
  movq %rax, %r12
  cmpb $44, (%rdx)
  jne cl_exhausted
  leaq 1(%rdx), %rdi
  movq %rbp, %rsi
  movl $3, %edx
  callq pn_ref
  cmpb $93, (%rdx)
  jne cl_exhausted
  leaq 1(%rdx), %rbx
  movq %r12, %rdi
  movq %rax, %rsi
  callq st_mk_fvar
  jmp pn_entry__retexpr⸩

def ble : Program := ⸨prog|
pn_entry__le:
  leaq 6(%rbx), %rdi
  movq %rbp, %rsi
  movl $3, %edx
  callq pn_ref
  movq %rax, %r12
  cmpb $44, (%rdx)
  jne cl_exhausted
  leaq 1(%rdx), %rdi
  movq %rbp, %rsi
  movl $3, %edx
  callq pn_ref
  movq %rax, %r13
  cmpb $44, (%rdx)
  jne cl_exhausted
  leaq 1(%rdx), %rdi
  movq %rbp, %rsi
  movl $3, %edx
  callq pn_ref
  movq %rax, (%rsp)
  cmpb $93, (%rdx)
  jne cl_exhausted
  leaq 1(%rdx), %rbx
  movq %r12, %rdi
  movq %r13, %rsi
  movq (%rsp), %rdx
  callq st_mk_let
  jmp pn_entry__retexpr⸩

def blmax : Program := ⸨prog|
pn_entry__lmax:
  leaq 6(%rbx), %rdi
  movq %rbp, %rsi
  movl $2, %edx
  callq pn_ref
  movq %rax, %r12
  cmpb $44, (%rdx)
  jne cl_exhausted
  leaq 1(%rdx), %rdi
  movq %rbp, %rsi
  movl $2, %edx
  callq pn_ref
  cmpb $93, (%rdx)
  jne cl_exhausted
  leaq 1(%rdx), %rbx
  movq %r12, %rdi
  movq %rax, %rsi
  callq st_mk_lmax
  jmp pn_entry__retlevel⸩

def blimax : Program := ⸨prog|
pn_entry__limax:
  leaq 6(%rbx), %rdi
  movq %rbp, %rsi
  movl $2, %edx
  callq pn_ref
  movq %rax, %r12
  cmpb $44, (%rdx)
  jne cl_exhausted
  leaq 1(%rdx), %rdi
  movq %rbp, %rsi
  movl $2, %edx
  callq pn_ref
  cmpb $93, (%rdx)
  jne cl_exhausted
  leaq 1(%rdx), %rbx
  movq %r12, %rdi
  movq %rax, %rsi
  callq st_mk_limax
  jmp pn_entry__retlevel⸩

def blstr : Program := ⸨prog|
pn_entry__lstr:
  leaq 8(%rbx), %rdi
  leaq 9(%rbx), %r13
  callq pn_str
  cmpb $93, (%rdx)
  jne cl_exhausted
  leaq 1(%rdx), %rbx
  movq %r13, %rdi
  movq %rax, %rsi
  callq st_intern_str
  movq %rax, %rdi
  callq st_mk_strlit
  jmp pn_entry__retexpr⸩

def bretlevel : Program := ⸨prog|
pn_entry__retlevel:
  movabsq $8589934592, %rcx
  orq %rcx, %rax
  jmp pn_entry__ret⸩

def bretexpr : Program := ⸨prog|
pn_entry__retexpr:
  movabsq $12884901888, %rcx
  orq %rcx, %rax⸩

def bret : Program := ⸨prog|
pn_entry__ret:
  movq %rbx, %rdx
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program :=
  b0 ++ ba ++ blam ++ bns ++ bc ++ bclist ++ bcend ++ bfa ++ bb ++ bp ++ bln ++ bs ++ bls ++ bnn ++ blp ++ bf ++ ble ++ blmax ++ blimax ++ blstr ++ bretlevel ++ bretexpr ++ bret
variable [XHost]

omit [XHost] in
set_option maxRecDepth 100000 in
set_option maxRecDepth 8192 in
theorem code_eq_text2 : code = ConLecheX86.Text.F2.fn.pn_entry := by rfl

/-! ## The line facts of the cuts -/

/-- **The tag text `["X",` at the front of the bytes `L`** (`n = |X| + 4` bytes): none of the `n` bytes is a LF,
the last is the comma, and M6's entry reader starts as the tag's: `[` stripped, the string `X` read, the rest of
the line from the comma on. -/
def TagAt (L : List (BitVec 8)) (tag : String) (n : Nat) : Prop :=
  n ≤ L.length ∧ 0x0A#8 ∉ L.take n ∧ L[n - 1]? = some 0x2C#8 ∧
    ∃ xs, strip (lit "[") (line L) = some xs ∧ rdStr xs = some (tag, (line L).drop (n - 1))

/-- M6's reader of a NONEMPTY reference list from its first REF on: the REF, then `,REF`* and `]` (`rdRefs`
after its `[`, when no `]` follows the `[`). -/
def refsFrom (ys : List UInt8) : Option (List PRef × List UInt8) := do
  let (r, ys) ← rdRef ys
  let (rs, zs) ← rdRefsTailF (ys.length + 1) ys
  pure (r :: rs, zs)

/-! ## The registers at the cuts -/

/-- The entry: the call's facts (System V), the cursor `rdi = p`, the entry's number `rsi = i`, the stack of the
reservation `G + 56` accessible. -/
def EntryPre (G : Nat) (x : EntArgs) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ s.regs.rdi.toBitVec = x.p ∧ s.regs.rsi.toBitVec.toNat = x.i ∧
    StackAt (G + 56) s.regs.rsp.toBitVec

/-- **The frame after the prologue** (`rsp` = the entry's `rsp - 56`, 16-aligned): `r14`, `r15`, DF and the
machine constants as at the call; the 64 bytes of the frame (24 bytes of locals, the four pushed words, the
return cell) and the callees' room of `G` bytes below `rsp` accessible. -/
def FrameRegs (G : Nat) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    X86WP.RdOK s.regs.rsp.toBitVec 64 ∧ X86WP.WrOK s.regs.rsp.toBitVec 64 ∧
    X86WP.RdOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 G) G ∧
    X86WP.WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 G) G

/-- At an arm's label: the frame, `rbx = p`, `rbp = i`. -/
def ArmPre (G : Nat) (x : EntArgs) (t s : MachineData) : Prop :=
  FrameRegs G t s ∧ s.regs.rbx.toBitVec = x.p ∧ s.regs.rbp.toBitVec.toNat = x.i

/-- **The loop head of the `c` arm** (`pn_entry__clist`), after the level REFs `us` (`k = |us|` in `r13`,
`k ≤ 4096`), the image `w'` and the reader's cells `e'` as they stand: the cursor `rbx = p + m` at the next REF,
no LF before it; the name REF `nr` read, its handle `hn` in `r12`; the handles `hs` of `us` in PNLL's first `k`
cells; and M6's entry reader gives `.c nr (us ++ rs)` whenever the rest of the line reads as the REFs `rs`
(`refsFrom`) and then `]`. The images: `w'` stands for the call's store (the REF lookups change no node),
grown from `x.w`; `e'` is `x.e` but for PNLL. -/
def CListPre (G : Nat) (x : EntArgs) (t : MachineData) (w' : WholeImg2) (e' : Env) (us : List PRef)
    (s : MachineData) : Prop :=
  FrameRegs G t s ∧ s.regs.rbp.toBitVec.toNat = x.i ∧ s.regs.r13.toBitVec.toNat = us.length ∧
    us.length ≤ 4096 ∧
    (∃ (m : Nat) (nr : PRef) (hn : Handle) (hs : List Handle),
      s.regs.rbx.toBitVec = x.p + BitVec.ofNat 64 m ∧ m ≤ x.L.length ∧ 0x0A#8 ∉ x.L.take m ∧
      getNH x.anonH x.tab nr = some hn ∧ s.regs.r12.toBitVec.toNat = hn ∧
      us.mapM (getLH x.lzH x.tab) = some hs ∧
      (∀ j (hj : j < hs.length), e'.scr.ll.getD j 0 = BitVec.ofNat 32 hs[j]) ∧
      ∀ rs zs, refsFrom (line (x.L.drop m)) = some (rs, zs) →
        rdEntry (line x.L) = (strip (lit "]") zs).map fun ws => (PEnt.c nr (us ++ rs), ws)) ∧
    StoreOK x.st w' x.anonH x.lzH ∧ StoreEnvOK x.st w' e' ∧ WGrow2 x.w w' ∧
    WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∧ EnvOK e' ∧ EnvKeep x.e e' ∧ e'.slot = x.e.slot ∧
    WGeo x.w w' ∧ (ConLecheX86.Model.Store.PadsOK2 x.st x.w.img.us → ConLecheX86.Model.Store.PadsOK2 x.st w'.img.us)

/-! ## The cut table -/

/-- The cuts: the entry, the 17 arm labels, and the `c` arm's loop head with its ghosts. -/
inductive Cut
  | entry | a | lam | ns | c | fa | b | p | ln | s | ls | nn | lp | f | le | lmax | limax | lstr
  | clist (w' : WholeImg2) (e' : Env) (us : List PRef)

/-- The cut table of `pn_entry` with the callees' room `G` (the contract's reservation is `G + 56`). At every cut
after the prologue the memory is the frame (the return cell at `rsp + 56`, the four pushed words, the locals as
8 + 16 bytes, the room of `G` bytes below `rsp`), the contract's cells (at the arms as at the call; at the loop
head at the ghosts `w'`, `e'`) and the caller's frame `R`. Measures: entry `2^66`, arms `2^65`, loop head the
bytes left after the cursor (`< 2^64`). -/
def cuts (G : Nat) (x : EntArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "pn_entry" | .a => "pn_entry__a" | .lam => "pn_entry__lam" | .ns => "pn_entry__ns"
    | .c => "pn_entry__c" | .fa => "pn_entry__fa" | .b => "pn_entry__b" | .p => "pn_entry__p"
    | .ln => "pn_entry__ln" | .s => "pn_entry__s" | .ls => "pn_entry__ls" | .nn => "pn_entry__nn"
    | .lp => "pn_entry__lp" | .f => "pn_entry__f" | .le => "pn_entry__le" | .lmax => "pn_entry__lmax"
    | .limax => "pn_entry__limax" | .lstr => "pn_entry__lstr" | .clist _ _ _ => "pn_entry__clist"
  pre
    | .entry => fun s => EntryPre G x t s
    | .a => fun s => ArmPre G x t s ∧ TagAt x.L "a" 5
    | .lam => fun s => ArmPre G x t s ∧ TagAt x.L "lam" 7
    | .ns => fun s => ArmPre G x t s ∧ TagAt x.L "ns" 6
    | .c => fun s => ArmPre G x t s ∧ TagAt x.L "c" 5
    | .fa => fun s => ArmPre G x t s ∧ TagAt x.L "fa" 6
    | .b => fun s => ArmPre G x t s ∧ TagAt x.L "b" 5
    | .p => fun s => ArmPre G x t s ∧ TagAt x.L "p" 5
    | .ln => fun s => ArmPre G x t s ∧ TagAt x.L "ln" 6
    | .s => fun s => ArmPre G x t s ∧ TagAt x.L "s" 5
    | .ls => fun s => ArmPre G x t s ∧ TagAt x.L "ls" 6
    | .nn => fun s => ArmPre G x t s ∧ TagAt x.L "nn" 6
    | .lp => fun s => ArmPre G x t s ∧ TagAt x.L "lp" 6
    | .f => fun s => ArmPre G x t s ∧ TagAt x.L "f" 5
    | .le => fun s => ArmPre G x t s ∧ TagAt x.L "le" 6
    | .lmax => fun s => ArmPre G x t s ∧ TagAt x.L "lM" 6
    | .limax => fun s => ArmPre G x t s ∧ TagAt x.L "lI" 6
    | .lstr => fun s => ArmPre G x t s ∧ TagAt x.L "lstr" 8
    | .clist w' e' us => fun s => CListPre G x t w' e' us s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (G + 56)) (G + 56) ∗ (pnEntryC.pre x t.noMem ∗ R))
    | .clist w' e' _ => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        memRegion s.regs.rsp.toBitVec 8 ∗ memRegion (s.regs.rsp.toBitVec + 8#64) 16 ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 G) G ∗
        (((x.p ↦ᵣ x.L) ∗ WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∗
          EnvCells t.regs.r14.toBitVec e') ∗ R))
    | _ => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        memRegion s.regs.rsp.toBitVec 8 ∗ memRegion (s.regs.rsp.toBitVec + 8#64) 16 ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 G) G ∗
        (((x.p ↦ᵣ x.L) ∗ WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.w ∗
          EnvCells t.regs.r14.toBitVec x.e) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 66
    | .clist _ _ _ => fun s => x.L.length - (s.regs.rbx.toBitVec - x.p).toNat
    | _ => fun _ => 2 ^ 65

/-! ## Lines -/

omit [XHost] in
/-- No LF among the first `n` bytes, as a fact about each of them. -/
theorem noLF_get {L : List (BitVec 8)} {n : Nat} (h : 0x0A#8 ∉ L.take n) (hn : n ≤ L.length) :
    ∀ j (hj : j < n), L[j]'(by omega) ≠ 0x0A#8 := by
  intro j hj he
  apply h
  rw [List.mem_iff_getElem]
  exact ⟨j, by rw [List.length_take]; omega, by rw [List.getElem_take]; exact he⟩

omit [XHost] in
/-- The line from the front is the first `n` bytes and the line after them, when none of them is a LF. -/
theorem line_take_drop {L : List (BitVec 8)} {n : Nat} (h : 0x0A#8 ∉ L.take n) (hn : n ≤ L.length) :
    line L = bytesU (L.take n) ++ line (L.drop n) :=
  line_drop hn (noLF_get h hn)

omit [XHost] in
/-- The line invariant after `n` bytes that hold no LF. -/
theorem lineInv_drop {L : List (BitVec 8)} {n : Nat} (hL : LineInv L) (h : 0x0A#8 ∉ L.take n) :
    LineInv (L.drop n) := by
  obtain ⟨⟨e, he, he8⟩, hlen⟩ := hL
  have hel : e < L.length := by omega
  have hne : n ≤ e := by
    rcases Nat.lt_or_ge e n with h1 | h1
    · exfalso
      apply h
      rw [List.mem_iff_getElem]
      refine ⟨e, by rw [List.length_take]; omega, ?_⟩
      rw [List.getElem_take]
      rw [List.getElem?_eq_getElem hel] at he
      exact Option.some.inj he
    · exact h1
  refine ⟨⟨e - n, ?_, by rw [List.length_drop]; omega⟩, by rw [List.length_drop]; omega⟩
  rw [List.getElem?_drop, show n + (e - n) = e by omega]
  exact he

omit [XHost] in
/-- The rest of the line after the tag's string: the comma, then the line from byte `n` on. -/
theorem TagAt.rest {L : List (BitVec 8)} {tag : String} {n : Nat} (h : TagAt L tag n) (hn : 1 ≤ n) :
    (line L).drop (n - 1) = 44 :: line (L.drop n) := by
  obtain ⟨hl, hlf, hc, -⟩ := h
  rw [line_take_drop hlf hl, List.drop_append]
  have hlen : (bytesU (L.take n)).length = n := by rw [bytesU_length, List.length_take]; omega
  rw [hlen, show n - 1 - n = 0 by omega, List.drop_zero]
  have hlt : n - 1 < L.length := by omega
  have e1 : (bytesU (L.take n)).drop (n - 1) = [UInt8.ofBitVec L[n - 1]] := by
    have hl2 : n - 1 < (bytesU (L.take n)).length := by omega
    rw [List.drop_eq_getElem_cons hl2]
    have : (bytesU (L.take n)).drop (n - 1 + 1) = [] := by
      rw [List.drop_eq_nil_iff]; omega
    rw [this]
    simp [bytesU]
  rw [e1]
  rw [List.getElem?_eq_getElem hlt] at hc
  rw [Option.some.inj hc]
  rfl

omit [XHost] in
/-- M6's entry reader at a tag: the tag's argument reader on the rest of the line from the comma on. -/
theorem TagAt.entry {L : List (BitVec 8)} {tag : String} {n : Nat} (h : TagAt L tag n) (hn : 1 ≤ n) :
    rdEntry (line L) = rdArgs tag (44 :: line (L.drop n)) := by
  have hr := h.rest hn
  obtain ⟨-, -, -, xs, hs, hd⟩ := h
  rw [← hr]
  simp only [ConLecheX86.Prove.Pins.rdEntry, hs, hd, Option.bind_eq_bind, Option.bind_some]

/-! ## The two ways out -/

omit [XHost] in
/-- The function's grant of `G + 56` bytes below its entry `rsp` (`r + 56`, `r` the frame's `rsp`), as the frame
holds it: the callees' room, the 24 bytes of locals (8 + 16), the four pushed words. -/
theorem grant_frame (r : BitVec 64) (G : Nat) (hG : G + 56 < 2 ^ 64) :
    memRegion (r + 56#64 - BitVec.ofNat 64 (G + 56)) (G + 56) =
      memRegion (r - BitVec.ofNat 64 G) G ∗ (memRegion r 8 ∗ (memRegion (r + 8#64) 16 ∗
        (memRegion (r + 24#64) 8 ∗ (memRegion (r + 32#64) 8 ∗ (memRegion (r + 40#64) 8 ∗
          memRegion (r + 48#64) 8))))) := by
  have e0 : r + 56#64 - BitVec.ofNat 64 (G + 56) = r - BitVec.ofNat 64 G := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 G = g; bv_omega
  rw [e0, memRegion_split _ G 56 (by omega),
    show r - BitVec.ofNat 64 G + BitVec.ofNat 64 G = r by bv_omega]
  congr 1
  rw [show (56 : Nat) = 8 + 48 from rfl, memRegion_split r 8 48 (by decide),
    show (48 : Nat) = 16 + 32 from rfl, memRegion_split (r + BitVec.ofNat 64 8) 16 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split (r + BitVec.ofNat 64 8 + BitVec.ofNat 64 16) 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl,
    memRegion_split (r + BitVec.ofNat 64 8 + BitVec.ofNat 64 16 + BitVec.ofNat 64 8) 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl,
    memRegion_split (r + BitVec.ofNat 64 8 + BitVec.ofNat 64 16 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) 8 8
      (by decide)]
  have a1 : r + BitVec.ofNat 64 8 = r + 8#64 := rfl
  have a2 : r + BitVec.ofNat 64 8 + BitVec.ofNat 64 16 = r + 24#64 := by bv_omega
  have a3 : r + BitVec.ofNat 64 8 + BitVec.ofNat 64 16 + BitVec.ofNat 64 8 = r + 32#64 := by bv_omega
  have a4 : r + BitVec.ofNat 64 8 + BitVec.ofNat 64 16 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = r + 40#64 := by
    bv_omega
  have a5 : r + BitVec.ofNat 64 8 + BitVec.ofNat 64 16 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 +
      BitVec.ofNat 64 8 = r + 48#64 := by bv_omega
  rw [a5, a4, a3, a2, a1]

theorem ent_ret {G : Nat} {x : EntArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {r : BitVec 64}
    (hG : G + 56 < 2 ^ 64) (hr : t.regs.rsp.toBitVec = r + 56#64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (st' : Store) (w' : WholeImg2) (e' : Env)
    (hφ : EntRes x st' st.regs.rax.toBitVec st.regs.rdx.toBitVec ∧ StoreOK st' w' x.anonH x.lzH ∧
      StoreEnvOK st' w' e' ∧ WGrow2 x.w w' ∧ WholeAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∧
      EnvOK e' ∧ EnvKeep x.e e' ∧ Store.Ext x.st st' ∧ F2.Compose.Bridge.FreshFrom x.st st' w'.img ∧ WGeo x.w w' ∧
      (ConLecheX86.Model.Store.PadsOK2 x.st x.w.img.us → ConLecheX86.Model.Store.PadsOK2 st' w'.img.us))
    (hm : st.dmem ⊨ ((r + 56#64) ↦₆₄ ra.toBitVec) ∗ ((r + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((r + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((r + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion r 8 ∗ memRegion (r + 8#64) 16 ∗
        memRegion (r - BitVec.ofNat 64 G) G ∗
        (((x.p ↦ᵣ x.L) ∗ WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∗
          EnvCells t.regs.r14.toBitVec e') ∗ R)) :
    pnEntryC.Outcome (G + 56) x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, sysv_ret_mem (by omega) ?_⟩, hkept, trivial⟩
  rw [hr, grant_frame r G hG]
  have hpost : ((x.p ↦ᵣ x.L) ∗ WholeCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec w' ∗
      EnvCells t.regs.r14.toBitVec e') ⊢ pnEntryC.post x t.noMem st.noMem := by
    refine Entails.sepExists_right st' (Entails.sepExists_right w' (Entails.sepExists_right e' ?_))
    exact SepProp.pure_intro hφ
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.entails_trans ?_ (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
    (SepProp.sepConj_mono_left hpost)))
  xent

omit [XHost] in
/-- At a give-up: any heap, the caller's frame `R` kept. -/
theorem any_of {P Q R : SepProp} {m : DataMem} (h : P ⊢ R ∗ Q) (hm : m ⊨ P) : m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono h hm
  rw [SepProp.sepConj_comm] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

/-- **An end of `pn_entry`** at a give-up `a` (its own jump to `cl_exhausted`, or a callee's end): `r14`, `r15`,
DF and the machine constants as at the call, the caller's frame `R` kept. -/
theorem ent_end {G : Nat} {x : EntArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (hg : GiveUp a) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    pnEntryC.Outcome (G + 56) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hg, h14, h15, hdf, hkept⟩, hm⟩

/-- `ent_end` at the function's own jump to `cl_exhausted`. -/
theorem ent_exh {G : Nat} {x : EntArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    pnEntryC.Outcome (G + 56) x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ :=
  ent_end (Or.inr (Or.inr rfl)) h14 h15 hdf hkept hm

omit [XHost] in
/-- The machine constants kept across a callee's run (`Kept` of the call's entry, which has the caller's). -/
theorem kept_trans {t s s' : MachineData} (h1 : Kept t s) (h2 : Kept s s') : Kept t s' :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

end ConLecheX86.F2.Prove.PinsC16.Entry
