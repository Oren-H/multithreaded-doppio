import ConLecheX86.F2.Prove.F1.PsLines2RunMade
import ConLecheX86.F2.Prove.F1.PsLines2AppFn
import ConLecheX86.F2.Prove.F1.PsLines2AppMk
import ConLecheX86.F2.Prove.F1.PsLines3Num

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off Win)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- The words of the loop at `S + 2425088`: `w` the ids' digits less 8 (99: none), `v` the word to xor a number with. -/
def LpWords (S : BitVec 64) (w : BitVec 32) (v : BitVec 64) : SepProp :=
  ((S + 2425088#64) ↦₃₂ w) ∗ memRegion (S + 2425092#64) 4 ∗ ((S + 2425096#64) ↦₆₄ 72057594037927936#64) ∗ ((S + 2425104#64) ↦₆₄ 4179340454199820288#64) ∗
    ((S + 2425112#64) ↦₆₄ 17726449608306982912#64) ∗ ((S + 2425120#64) ↦₆₄ v) ∗ ((S + 2425128#64) ↦₆₄ 8536140394893047414#64) ∗
    ((S + 2425136#64) ↦₆₄ 9259542123273814144#64) ∗ ((S + 2425144#64) ↦₆₄ 71777214294589695#64) ∗ ((S + 2425152#64) ↦₆₄ 281470681808895#64) ∗
    ((S + 2425160#64) ↦₆₄ 42949672960001#64) ∗ ((S + 2425168#64) ↦₆₄ 2481606957173770877#64) ∗ ((S + 2425176#64) ↦₆₄ 4189024344361564986#64) ∗
    ((S + 2425184#64) ↦₆₄* [tailW 2, tailW 3, tailW 4, tailW 5, tailW 6, tailW 7, tailW 8])

/-- The words set for ids of `n` digits. -/
abbrev LpCells (S : BitVec 64) (n : Nat) : SepProp := LpWords S (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n)

/-- What the words say between the loops: set for no number of digits, or for six, seven or eight. -/
def LpInv (S : BitVec 64) : SepProp :=
  ∃∗ w : BitVec 32, ∃∗ v : BitVec 64, ⌜w = 99#32 ∨ ∃ n : Nat, 6 ≤ n ∧ n ≤ 8 ∧ w = BitVec.ofInt 32 ((n : Int) - 8) ∧ v = tailW n⌝ ∗ LpWords S w v

/-- The image as the memory has it while the count's word is stale. -/
abbrev qNe (q : PImg V (withTab W)) (c0 : Nat) : PImg V (withTab W) := { q with ids := { q.ids with ne := c0 } }

/-- Byte `i` of line `j`. -/
abbrev lpAt (x : LsArgs V (withTab W)) (j i : Nat) : BitVec 64 := x.base + BitVec.ofNat 64 (off x.ls j + i)

/-- What is safe to make: the counter and the lines still set aside. -/
def lpCnt (g : Rd) (N : Nat) : BitVec 64 := g.cnt + BitVec.ofNat 64 (10 - N % 10)

/-- **What the loop holds before and inside line `j`.** -/
structure LpSt (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W))
    (t : MachineData) (n j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (s : MachineData) : Prop where
  core : LoopCore LG room dc x t j p q g s
  lt : j < x.ls.length
  win : Win (bytesU x.L) (off x.ls j) kApp0
  rbx : s.regs.rbx.toBitVec = lpAt x j 0
  r8 : s.regs.r8.toBitVec = q.ids.ex.base
  r9 : s.regs.r9.toBitVec = BitVec.ofNat 64 p.exprs.size
  r10 : s.regs.r10.toBitVec = g.off.signExtend 64
  r11 : 0 < p.exprs.size ∧ s.regs.r11.toBitVec = (exAt q.ids (p.exprs.size - 1)).setWidth 64
  due : LiveN n p.exprs.size s.regs.r13.toBitVec g
  last : Due n (p.exprs.size - 1) s.regs.r12.toBitVec ∧ (n = 9 → ∃ d1, g.ie = ieW d1 ∧ d1 = first9 (p.exprs.size - 1))
  low : 0 ≤ g.cnt.toInt ∧ g.cnt.toInt + 10 < 2 ^ 63
  cnt : CntOK x.ls j q.img.top q.img.limit (q.img.tapp.limit - q.img.tapp.count) q.ids.ne q.ids.cap (lpCnt g p.exprs.size)

/-- The argument `a` is read. -/
def LpArg (x : LsArgs V (withTab W)) (j : Nat) (p : PState) (q : PImg V (withTab W)) (P : List UInt8) (a : Nat) (s : MachineData) : Prop :=
  ArgOK P a ∧ Win (bytesU x.L) (off x.ls j) P ∧ a < p.exprs.size ∧ s.regs.rsi.toBitVec = (exAt q.ids a).setWidth 64 ∧
    s.regs.rdx.toBitVec = lpAt x j P.length

/-- The function `f` is read too; `rdx` stands `n + 6` bytes before its end. -/
def LpFn (x : LsArgs V (withTab W)) (n j : Nat) (p : PState) (q : PImg V (withTab W)) (P : List UInt8) (a f : Nat) (s : MachineData) : Prop :=
  FnOK P a f ∧ Win (bytesU x.L) (off x.ls j) P ∧ a < p.exprs.size ∧ f < p.exprs.size ∧ s.regs.rsi.toBitVec = (exAt q.ids a).setWidth 64 ∧
    s.regs.rdi.toBitVec = (exAt q.ids f).setWidth 64 ∧ s.regs.rdx.toBitVec + BitVec.ofNat 64 (n + 6) = lpAt x j P.length

/-- The marks of the bytes that are no digits in the window that ends where a number of `n` digits at `o` would. -/
def LpMark (x : LsArgs V (withTab W)) (n o : Nat) (s : MachineData) : Prop :=
  (n = 9 → ConLecheX86.Prove.F1.Swar.IsD ((x.L[o]?).getD 0#8)) ∧ (x.L[o]?).getD 0#8 ≠ 0x30#8 ∧ s.regs.rcx.toBitVec ≠ 0#64 ∧
    s.regs.rcx.toBitVec = ConLecheX86.Prove.F1.Swar.mk (padB (min n 8) (x.L.drop (o + n - min n 8)))

/-- **Line `j` is whole**: con-leche's application of `f` to `a` with the next id; line `j + 1` begins like an application line. -/
structure LpLine (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W))
    (t : MachineData) (n j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (a f : Nat) (s : MachineData) : Prop where
  core : LoopCore LG room dc x t j p q g s
  step : ∀ hj : j < x.ls.length, lineStep room p x.ls[j] = exprEntryF2 p p.exprs.size (.app f a)
  len : ∃ hj : j < x.ls.length, 12 ≤ (x.ls[j]'(hj)).length + 1 ∧ (x.ls[j]'(hj)).length + 1 ≤ 64
  next : j + 1 < x.ls.length ∧ Win (bytesU x.L) (off x.ls (j + 1)) kApp0
  a_lt : a < p.exprs.size
  f_lt : f < p.exprs.size
  rsi : s.regs.rsi.toBitVec = (exAt q.ids a).setWidth 64
  rdi : s.regs.rdi.toBitVec = (exAt q.ids f).setWidth 64
  rbx : s.regs.rbx.toBitVec = lpAt x (j + 1) 0
  r10 : s.regs.r10.toBitVec = g.off.signExtend 64
  due : LiveN n p.exprs.size s.regs.r13.toBitVec g
  low : 0 ≤ g.cnt.toInt ∧ g.cnt.toInt + 10 < 2 ^ 63
  cnt : CntOK x.ls j q.img.top q.img.limit (q.img.tapp.limit - q.img.tapp.count) q.ids.ne q.ids.cap (lpCnt g p.exprs.size)

/-- What holds behind a line when the ids go one on (`StepRegs` with the loop's registers). -/
def LpStep (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W))
    (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (s : MachineData) : Prop :=
  LoopCore LG room dc x t j p q g s ∧ j < x.ls.length ∧ Win (bytesU x.L) (off x.ls j) kApp0 ∧ s.regs.rbx.toBitVec = lpAt x j 0 ∧
    s.regs.r8.toBitVec = q.ids.ex.base ∧ s.regs.r9.toBitVec = BitVec.ofNat 64 p.exprs.size ∧ s.regs.r10.toBitVec = g.off.signExtend 64 ∧
    0 < p.exprs.size ∧ s.regs.r11.toBitVec = (exAt q.ids (p.exprs.size - 1)).setWidth 64

inductive XCut (V : Tables2) (W : RestView) where
  /-- line `j` begins with `{"app":{"arg":`, room for the lines up to the next id that ends in 0 is set aside -/
  | on (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat)
  /-- the argument is not the last id -/
  | arg (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat)
  /-- the argument has not as many digits as the ids: asked in the table of number texts -/
  | tab (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat)
  /-- the argument `a` is read, `P` is the line up to its end; the function is another id than the last -/
  | fnum2 (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat) (P : List UInt8) (a : Nat)
  /-- the argument or (`b`) the function is the last id, both are read; `rdx` as if the function had `n` digits -/
  | ie1 (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat) (P : List UInt8) (a f : Nat)
  | ie2 (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat) (P : List UInt8) (a f : Nat)
  /-- a function of fewer digits: `rcx` marks the bytes that are no digits -/
  | fshort1 (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat) (P : List UInt8) (a : Nat)
  | fshort2 (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat) (P : List UInt8) (a : Nat)
  /-- line `j` is whole, line `j + 1` begins like an application line: the node is to be made -/
  | any (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 a f : Nat)
  /-- the younger child is not the last node: the look-up (`PsLines3OldX`, `Z`, with cut tables of their own) -/
  | nold (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 a f : Nat)
  /-- the node of line `j` stands (`p'`, `q'`), its handle in `rax`; the map does not have it yet -/
  | nmade (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (e : ExprRec) (h : Handle) (p' : PState) (q' : PImg V (withTab W))
  /-- the due id ends in 0: its image has the byte behind `9` for its last digit -/
  | wrap (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat)
  | carry (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat)
  | noroom (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd)
  | ffar (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat) (P : List UInt8) (a : Nat)
  | out (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat) (P : List UInt8) (a f : Nat)
  | fin (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat) (P : List UInt8) (a f : Nat)
  | gen (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat)
  | slow (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat)

/-- **The cut table of the loop for six to eight digits (`n`)**, over the words of the loop (`LpCells`) in front of the caller's frame `R`. -/
def xcuts (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (n : Nat) : Cuts (XCut V W) where
  lab
    | .on .. => "ps_lines__x_on"
    | .arg .. => "ps_lines__x_arg"
    | .tab .. => "ps_lines__x_tab"
    | .fnum2 .. => "ps_lines__x_fnum2"
    | .ie1 .. => "ps_lines__x_ie1"
    | .ie2 .. => "ps_lines__x_ie2"
    | .fshort1 .. => "ps_lines__x_fshort1"
    | .fshort2 .. => "ps_lines__x_fshort2"
    | .any .. => "ps_lines__x_any"
    | .nold .. => "ps_lines__x_nold"
    | .nmade .. => "ps_lines__x_nmade"
    | .wrap .. => "ps_lines__x_wrap"
    | .carry .. => "ps_lines__x_carry"
    | .noroom .. => "ps_lines__x_noroom"
    | .ffar .. => "ps_lines__x_ffar"
    | .out .. => "ps_lines__x_out"
    | .fin .. => "ps_lines__x_end"
    | .gen .. => "ps_lines__x_gen"
    | .slow .. => "ps_lines__x_slow"
  pre
    | .on j p q g _ | .tab j p q g _ | .gen j p q g _ | .slow j p q g _ => LpSt LG room dc x t n j p q g
    | .arg j p q g _ => fun s => LpSt LG room dc x t n j p q g s ∧ s.regs.rdx.toBitVec = lpAt x j (14 + n)
    | .fnum2 j p q g _ P a => fun s => LpSt LG room dc x t n j p q g s ∧ LpArg x j p q P a s
    | .ffar j p q g _ P a => fun s => LpSt LG room dc x t n j p q g s ∧ LpArg x j p q P a s
    | .ie1 j p q g _ P a f => fun s => LpSt LG room dc x t n j p q g s ∧ LpFn x n j p q P a f s ∧ (a = p.exprs.size - 1 ∨ f = p.exprs.size - 1)
    | .ie2 j p q g _ P a f | .out j p q g _ P a f => fun s => LpSt LG room dc x t n j p q g s ∧ LpFn x n j p q P a f s
    | .fin j p q g _ P a f => fun s => LpSt LG room dc x t n j p q g s ∧ LpFn x n j p q P a f s ∧
        Win (bytesU x.L) (off x.ls j + P.length) (kIe ++ ConLecheX86.Hand.Prove.F1.PsLinesPredict.digitsN n p.exprs.size)
    | .fshort1 j p q g _ P a => fun s => a = p.exprs.size - 1 ∧ LpSt LG room dc x t n j p q g s ∧ LpArg x j p q P a s ∧
        Win (bytesU x.L) (off x.ls j + P.length) kApp1 ∧ LpMark x n (off x.ls j + P.length + 6) s
    | .fshort2 j p q g _ P a => fun s => LpSt LG room dc x t n j p q g s ∧ LpArg x j p q P a s ∧
        Win (bytesU x.L) (off x.ls j + P.length) kApp1 ∧ LpMark x n (off x.ls j + P.length + 6) s
    | .any j p q g _ a f => fun s => LpLine LG room dc x t n j p q g a f s ∧
        s.regs.r9.toBitVec = BitVec.ofNat 64 p.exprs.size ∧ s.regs.r8.toBitVec = q.ids.ex.base
    | .nold j p q g _ a f => fun s => LpLine LG room dc x t n j p q g a f s ∧ s.regs.r9.toBitVec = BitVec.ofNat 64 p.exprs.size ∧
        s.regs.rax.toBitVec.toNat = max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 ∧ s.regs.rax.toBitVec.toNat ≠ q.img.top
    | .nmade j p q g e h p' q' => fun s => LoopCore (fun _ => LG p') room dc x t j p q g s ∧ MadeOK room x t.regs.r14.toBitVec j p q e h p' q' ∧
        p.exprs.size < q.ids.cap ∧ j + 1 < x.ls.length ∧ Win (bytesU x.L) (off x.ls (j + 1)) kApp0 ∧
        s.regs.rbx.toBitVec = lpAt x (j + 1) 0 ∧ s.regs.rax.toBitVec.toNat = h ∧ s.regs.r10.toBitVec = g.off.signExtend 64 ∧
        LiveN n p.exprs.size s.regs.r13.toBitVec g ∧ 0 ≤ g.cnt.toInt ∧ g.cnt.toInt + 10 < 2 ^ 63 ∧
        CntOK x.ls (j + 1) q'.img.top q'.img.limit (q'.img.tapp.limit - q'.img.tapp.count) (q.ids.ne + 1) q.ids.cap (lpCnt g p.exprs.size - 1#64)
    | .wrap j p q g _ => fun s => LpStep LG room dc x t j p q g s ∧ LiveN n (p.exprs.size - 1) s.regs.r12.toBitVec g ∧
        s.regs.r13.toBitVec = s.regs.r12.toBitVec + cOne ∧ byteAt s.regs.r12.toBitVec 7 = 57 ∧ 0 ≤ g.cnt.toInt ∧ g.cnt.toInt + 10 < 2 ^ 63 ∧ LoopCnt x j q g
    | .carry j p q g _ => fun s => LpStep LG room dc x t j p q g s ∧ LiveN n (p.exprs.size - 1) s.regs.r12.toBitVec g ∧
        s.regs.r13.toBitVec = s.regs.r12.toBitVec + cOne ∧ byteAt s.regs.r12.toBitVec 7 = 57 ∧ LoopCnt x j q g
    | .noroom j p q g => fun s => LoopRegs LG room dc x t j p q g s ∧ j < x.ls.length ∧ Win (bytesU x.L) (off x.ls j) kApp0 ∧
        s.regs.r10.toBitVec = g.off.signExtend 64
  mem
    | .on _ _ q g c0 | .arg _ _ q g c0 | .tab _ _ q g c0 | .fnum2 _ _ q g c0 .. | .ie1 _ _ q g c0 .. | .ie2 _ _ q g c0 .. | .fshort1 _ _ q g c0 ..
    | .fshort2 _ _ q g c0 .. | .any _ _ q g c0 .. | .nold _ _ q g c0 .. | .wrap _ _ q g c0 | .carry _ _ q g c0 | .ffar _ _ q g c0 .. | .out _ _ q g c0 ..
    | .fin _ _ q g c0 .. | .gen _ _ q g c0 | .slow _ _ q g c0 =>
        fun s => Satisfies (LoopMem dc x (LpCells t.regs.r14.toBitVec n ∗ R) ra t (qNe q c0) g s.regs.rsp.toBitVec)
    | .noroom _ _ q g | .nmade _ _ _ g _ _ _ q =>
        fun s => Satisfies (LoopMem dc x (LpCells t.regs.r14.toBitVec n ∗ R) ra t q g s.regs.rsp.toBitVec)
  meas
    | .on j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 20
    | .wrap j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 22
    | .carry j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 21
    | .arg j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 19
    | .tab j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 18
    | .fnum2 j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 17
    | .fshort1 j .. | .fshort2 j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 16
    | .ie1 j .. | .ie2 j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 15
    | .fin j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 14
    | .ffar j .. | .out j .. | .gen j .. | .slow j .. | .noroom j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 13
    | .any j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 12
    | .nold j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 11
    | .nmade j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) - 2 ^ 33 - 2

inductive ZCut (V : Tables2) (W : RestView) where
  /-- line `j` begins with `{"app":{"arg":`, room for the lines up to the next id that ends in 0 is set aside -/
  | on (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat)
  /-- the argument is not the last id -/
  | arg (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat)
  /-- the argument has not as many digits as the ids: asked in the table of number texts -/
  | tab (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat)
  /-- the argument `a` is read, `P` is the line up to its end; the function is another id than the last -/
  | fnum2 (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat) (P : List UInt8) (a : Nat)
  /-- the argument or (`b`) the function is the last id, both are read; `rdx` as if the function had `n` digits -/
  | ie1 (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat) (P : List UInt8) (a f : Nat)
  | ie2 (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat) (P : List UInt8) (a f : Nat)
  /-- a function of fewer digits: `rcx` marks the bytes that are no digits -/
  | fshort1 (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat) (P : List UInt8) (a : Nat)
  | fshort2 (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat) (P : List UInt8) (a : Nat)
  /-- line `j` is whole, line `j + 1` begins like an application line: the node is to be made -/
  | any (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 a f : Nat)
  /-- the younger child is not the last node: the look-up (`PsLines3OldX`, `Z`, with cut tables of their own) -/
  | nold (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 a f : Nat)
  /-- the node of line `j` stands (`p'`, `q'`), its handle in `rax`; the map does not have it yet -/
  | nmade (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (e : ExprRec) (h : Handle) (p' : PState) (q' : PImg V (withTab W))
  /-- the due id ends in 0: its image has the byte behind `9` for its last digit -/
  | wrap (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat)
  | carry (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat)
  | noroom (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd)
  | ffar (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat) (P : List UInt8) (a : Nat)
  | out (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat) (P : List UInt8) (a f : Nat)
  | fin (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat) (P : List UInt8) (a f : Nat)
  | gen (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat)
  | slow (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat)

/-- **The cut table of the loop for nine digits**, over the words of the loop (`LpCells`) in front of the caller's frame `R`. -/
def zcuts (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64) : Cuts (ZCut V W) where
  lab
    | .on .. => "ps_lines__z_on"
    | .arg .. => "ps_lines__z_arg"
    | .tab .. => "ps_lines__z_tab"
    | .fnum2 .. => "ps_lines__z_fnum2"
    | .ie1 .. => "ps_lines__z_ie1"
    | .ie2 .. => "ps_lines__z_ie2"
    | .fshort1 .. => "ps_lines__z_fshort1"
    | .fshort2 .. => "ps_lines__z_fshort2"
    | .any .. => "ps_lines__z_any"
    | .nold .. => "ps_lines__z_nold"
    | .nmade .. => "ps_lines__z_nmade"
    | .wrap .. => "ps_lines__z_wrap"
    | .carry .. => "ps_lines__z_carry"
    | .noroom .. => "ps_lines__z_noroom"
    | .ffar .. => "ps_lines__z_ffar"
    | .out .. => "ps_lines__z_out"
    | .fin .. => "ps_lines__z_end"
    | .gen .. => "ps_lines__z_gen"
    | .slow .. => "ps_lines__z_slow"
  pre
    | .on j p q g _ | .tab j p q g _ | .gen j p q g _ | .slow j p q g _ => LpSt LG room dc x t 9 j p q g
    | .arg j p q g _ => fun s => LpSt LG room dc x t 9 j p q g s ∧ s.regs.rdx.toBitVec = lpAt x j (14 + 9)
    | .fnum2 j p q g _ P a => fun s => LpSt LG room dc x t 9 j p q g s ∧ LpArg x j p q P a s
    | .ffar j p q g _ P a => fun s => LpSt LG room dc x t 9 j p q g s ∧ LpArg x j p q P a s
    | .ie1 j p q g _ P a f => fun s => LpSt LG room dc x t 9 j p q g s ∧ LpFn x 9 j p q P a f s ∧ (a = p.exprs.size - 1 ∨ f = p.exprs.size - 1)
    | .ie2 j p q g _ P a f | .out j p q g _ P a f => fun s => LpSt LG room dc x t 9 j p q g s ∧ LpFn x 9 j p q P a f s
    | .fin j p q g _ P a f => fun s => LpSt LG room dc x t 9 j p q g s ∧ LpFn x 9 j p q P a f s ∧
        Win (bytesU x.L) (off x.ls j + P.length) (kIe ++ ConLecheX86.Hand.Prove.F1.PsLinesPredict.digitsN 9 p.exprs.size)
    | .fshort1 j p q g _ P a => fun s => a = p.exprs.size - 1 ∧ LpSt LG room dc x t 9 j p q g s ∧ LpArg x j p q P a s ∧
        Win (bytesU x.L) (off x.ls j + P.length) kApp1 ∧ LpMark x 9 (off x.ls j + P.length + 6) s
    | .fshort2 j p q g _ P a => fun s => LpSt LG room dc x t 9 j p q g s ∧ LpArg x j p q P a s ∧
        Win (bytesU x.L) (off x.ls j + P.length) kApp1 ∧ LpMark x 9 (off x.ls j + P.length + 6) s
    | .any j p q g _ a f => fun s => LpLine LG room dc x t 9 j p q g a f s ∧
        s.regs.r9.toBitVec = BitVec.ofNat 64 p.exprs.size ∧ s.regs.r8.toBitVec = q.ids.ex.base
    | .nold j p q g _ a f => fun s => LpLine LG room dc x t 9 j p q g a f s ∧ s.regs.r9.toBitVec = BitVec.ofNat 64 p.exprs.size ∧
        s.regs.rax.toBitVec.toNat = max (exAt q.ids f).toNat (exAt q.ids a).toNat + 3 ∧ s.regs.rax.toBitVec.toNat ≠ q.img.top
    | .nmade j p q g e h p' q' => fun s => LoopCore (fun _ => LG p') room dc x t j p q g s ∧ MadeOK room x t.regs.r14.toBitVec j p q e h p' q' ∧
        p.exprs.size < q.ids.cap ∧ j + 1 < x.ls.length ∧ Win (bytesU x.L) (off x.ls (j + 1)) kApp0 ∧
        s.regs.rbx.toBitVec = lpAt x (j + 1) 0 ∧ s.regs.rax.toBitVec.toNat = h ∧ s.regs.r10.toBitVec = g.off.signExtend 64 ∧
        LiveN 9 p.exprs.size s.regs.r13.toBitVec g ∧ 0 ≤ g.cnt.toInt ∧ g.cnt.toInt + 10 < 2 ^ 63 ∧
        CntOK x.ls (j + 1) q'.img.top q'.img.limit (q'.img.tapp.limit - q'.img.tapp.count) (q.ids.ne + 1) q.ids.cap (lpCnt g p.exprs.size - 1#64)
    | .wrap j p q g _ => fun s => LpStep LG room dc x t j p q g s ∧ LiveN 9 (p.exprs.size - 1) s.regs.r12.toBitVec g ∧
        s.regs.r13.toBitVec = s.regs.r12.toBitVec + cOne ∧ byteAt s.regs.r12.toBitVec 7 = 57 ∧ 0 ≤ g.cnt.toInt ∧ g.cnt.toInt + 10 < 2 ^ 63 ∧ LoopCnt x j q g
    | .carry j p q g _ => fun s => LpStep LG room dc x t j p q g s ∧ LiveN 9 (p.exprs.size - 1) s.regs.r12.toBitVec g ∧
        s.regs.r13.toBitVec = s.regs.r12.toBitVec + cOne ∧ byteAt s.regs.r12.toBitVec 7 = 57 ∧ LoopCnt x j q g
    | .noroom j p q g => fun s => LoopRegs LG room dc x t j p q g s ∧ j < x.ls.length ∧ Win (bytesU x.L) (off x.ls j) kApp0 ∧
        s.regs.r10.toBitVec = g.off.signExtend 64
  mem
    | .on _ _ q g c0 | .arg _ _ q g c0 | .tab _ _ q g c0 | .fnum2 _ _ q g c0 .. | .ie1 _ _ q g c0 .. | .ie2 _ _ q g c0 .. | .fshort1 _ _ q g c0 ..
    | .fshort2 _ _ q g c0 .. | .any _ _ q g c0 .. | .nold _ _ q g c0 .. | .wrap _ _ q g c0 | .carry _ _ q g c0 | .ffar _ _ q g c0 .. | .out _ _ q g c0 ..
    | .fin _ _ q g c0 .. | .gen _ _ q g c0 | .slow _ _ q g c0 =>
        fun s => Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qNe q c0) g s.regs.rsp.toBitVec)
    | .noroom _ _ q g | .nmade _ _ _ g _ _ _ q =>
        fun s => Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t q g s.regs.rsp.toBitVec)
  meas
    | .on j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 20
    | .wrap j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 22
    | .carry j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 21
    | .arg j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 19
    | .tab j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 18
    | .fnum2 j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 17
    | .fshort1 j .. | .fshort2 j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 16
    | .ie1 j .. | .ie2 j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 15
    | .fin j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 14
    | .ffar j .. | .out j .. | .gen j .. | .slow j .. | .noroom j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 13
    | .any j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 12
    | .nold j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) + 11
    | .nmade j .. => fun _ => (2 ^ 33 + 40) * (x.ls.length - j) - 2 ^ 33 - 2

/-! ## Where the loop is entered and left -/

section
variable (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
  (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (T : MachineState → Prop)

/-- The first form at `ps_lines__fnread`: the argument `a` is read, `rax` the eight bytes behind it, which are not `,"fn":` with the last id. -/
def FnreadH : Prop := ∀ (g : Rd) (P : List UInt8) (a : Nat) (s : MachineData), ArF false LG room dc x t j p q g P a s →
  s.regs.rax.toBitVec = win x.L (off x.ls j + P.length) → Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem →
  Runs (Kraken.Labels.label! "ps_lines__fnread") s T

end

def LoopStatement (V : Tables2) (W : RestView) : Prop :=
  ∀ (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (_ : LGKeep LG) (_ : TablesKeep2 V) (room : Room) (dc : Nat) (x : LsArgs V (withTab W))
    (R : SepProp) (ra : Int64) (t : MachineData) (T : MachineState → Prop) (j0 : Nat) (_ : WrOK (t.regs.r14.toBitVec + 2425088#64) 152),
    (∀ j p q, j0 ≤ j → j < x.ls.length → GenH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T) →
    (∀ j p q, j0 ≤ j → j < x.ls.length → OnH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T) →
    (∀ j p q, j0 ≤ j → j < x.ls.length → FnreadH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T) →
    (∀ j p q, j0 ≤ j → j < x.ls.length → IeH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T) →
    (∀ j p q, j0 ≤ j → j < x.ls.length → AppMkH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T) →
    (∀ j p q, j0 < j → j < x.ls.length → CarryH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T) →
    GiveH (LpInv t.regs.r14.toBitVec ∗ R) t T →
    ∀ p q, ReH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j0 p q T

end ConLecheX86.F2.Prove.F1.PsLines2
