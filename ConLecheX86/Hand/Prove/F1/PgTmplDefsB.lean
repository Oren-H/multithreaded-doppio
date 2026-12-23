import ConLecheX86.Hand.Prove.F1.PgTmplCode
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16B
import ConLecheX86.Prove.F1.SkipWs
import ConLecheX86.Prove.F1.PsNat
import ConLecheX86.Prove.F1.PsStrC16
import ConLecheX86.Prove.F1.NatList
import ConLecheX86.Prove.F1.PiBool
import ConLecheX86.Prove.F1.PsLinesFast
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PgViewC
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F1.PgViewCB

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText)
open ConLecheX86.Prove.F1 (line bytesU)

open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC LKeepCB.toC lineFcB lineFcB_ro lineFcB_cells lineFcB_ok lineFcB_acc lineFcB_keep)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LOKc.toLOK LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (Win)

variable (V : Tables2) (cap : Nat) (pre : Array DeclH) [XHost]

/-! ## The reader's cells at the head -/

/-- LREC's 12 words, all zero. -/
def lr0 : List (BitVec 64) :=
  [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]

/-- The reader's cells `wi` after `pg_line__zero`'s writes: LREC zeroed, LISTBUF's top at its base. -/
def wiZ (wi : LImg) : LImg :=
  { wi with lr := lr0, c := { wi.c with LA := { wi.c.LA with n := 0 } } }

/-- The image facts of the reader's cells `wi` at a head cut: the parse state's image with `wi` stands, its access
facts, and `wi` keeps what the general path keeps of the call's cells. -/
def ZImg (x : RArgs V cap pre) (t : MachineData) (wi : LImg) : Prop :=
  POK V (W cap pre) x.p (qw V cap pre x wi) ∧
    PAcc V (W cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec (qw V cap pre x wi) ∧ LKeepCB x.q.wi wi

/-- At a template's head: the frame, the image facts of `wi`, `first` false, rbx at the line's first byte,
r12 = r13 = 0, rbp = LREC. -/
def TBase (dc : Nat) (x : RArgs V cap pre) (t : MachineData) (wi : LImg) (s : MachineData) : Prop :=
  FRegs V cap pre dc x t s ∧ ZImg V cap pre x t wi ∧ x.fl = 0 ∧ s.regs.rbx.toBitVec = x.base ∧
    s.regs.r12.toBitVec = 0#64 ∧ s.regs.r13.toBitVec = 0#64 ∧
    s.regs.rbp.toBitVec = s.regs.r14.toBitVec + 1280#64

/-- The memory of a head cut: `FMem` with slot 32 holding `w32` (the saved fuel word). -/
def FMem32 (dc : Nat) (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (q : PImg V (W cap pre))
    (s16 s24 w32 : BitVec 64) (r : BitVec 64) : SepProp :=
  ((r + 72#64) ↦₆₄ ra.toBitVec) ∗ ((r + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
  ((r + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
  ((r + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 32#64) ↦₆₄ w32) ∗ ((r + 24#64) ↦₆₄ s24) ∗
  ((r + 16#64) ↦₆₄ s16) ∗ memRegion r 16 ∗ memRegion (r - 8#64) 8 ∗
  memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc ∗
  (((x.base ↦ᵣ x.L) ∗ (W cap pre).ro ∗ PCells V (W cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec q) ∗ R)

/-! ## The cut table of the head -/

/-- The head's cuts. `wi` is the reader's cells, `w16`, `w24` the slot words 16 and 24. `zero b`: at
`pg_line__zero`, `r13 = b`; `gen`: at `pg_line__general`, the cells `wiZ wi`; the template
heads `tin`, `tconst`, `tthm`, `tdef`, `tie` with the cells `wiZ wi`; `tnum wi .. i n`: at `pg_line__t_num`, the line
`{"in":` and the `n` digits of `i`, LREC word 1 = `i`; `rzf .. f0`: at `pg_line__rezero_f`, slot 32 = the fuel word
`f0` to restore; `rz`: at `pg_line__rezero`. -/
inductive ZCut where
  | zero (b : Bool) (wi : LImg) (w16 w24 : BitVec 64)
  | gen (wi : LImg) (w16 w24 : BitVec 64)
  | tin (wi : LImg) (w16 w24 : BitVec 64)
  | tnum (wi : LImg) (w16 w24 : BitVec 64) (i n : Nat)
  | tconst (wi : LImg) (w16 w24 : BitVec 64)
  | tthm (wi : LImg) (w16 w24 : BitVec 64)
  | tdef (wi : LImg) (w16 w24 : BitVec 64)
  | tie (wi : LImg) (w16 w24 : BitVec 64)
  | rzf (wi : LImg) (w16 w24 f0 : BitVec 64)
  | rz (wi : LImg) (w16 w24 : BitVec 64)

def lr1 (i : Nat) : List (BitVec 64) := lr0.set 1 (BitVec.ofNat 64 i)

/-- The cells `wiZ wi` with LREC word 1 = `i`. -/
def wiI (wi : LImg) (i : Nat) : LImg := { wiZ wi with lr := lr1 i }

/-- The cut table of `pg_line`'s head, for the outer table's ghosts (`room`, `dc`, `x`, `R`, `ra`, `t`). -/
def zcuts (_room : Room) (dc : Nat) (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts ZCut where
  lab
    | .zero .. => "pg_line__zero"
    | .gen .. => "pg_line__general"
    | .tin .. => "pg_line__t_in"
    | .tnum .. => "pg_line__t_num"
    | .tconst .. => "pg_line__t_const"
    | .tthm .. => "pg_line__t_thm"
    | .tdef .. => "pg_line__t_def"
    | .tie .. => "pg_line__t_ie"
    | .rzf .. => "pg_line__rezero_f"
    | .rz .. => "pg_line__rezero"
  pre
    | .zero b wi _ _ => fun s => FRegs V cap pre dc x t s ∧ ZImg V cap pre x t wi ∧
        s.regs.rbx.toBitVec = x.base ∧ s.regs.r12.toBitVec = BitVec.ofNat 64 (256 * x.fl) ∧
        s.regs.r13.toBitVec = BitVec.ofNat 64 b.toNat ∧ (b = true → x.fl = 0)
    | .gen wi _ _ => fun s => FRegs V cap pre dc x t s ∧ ZImg V cap pre x t (wiZ wi) ∧
        s.regs.rbx.toBitVec = x.base ∧ s.regs.r12.toBitVec = BitVec.ofNat 64 (256 * x.fl)
    | .tin wi _ _ => fun s => TBase V cap pre dc x t (wiZ wi) s ∧ Win (bytesU x.L) 0 [123, 34, 105, 110]
    | .tnum wi _ _ i n => fun s => TBase V cap pre dc x t (wiI wi i) s ∧
        Win (bytesU x.L) 0 [123, 34, 105, 110, 34, 58] ∧
        s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (6 + n) ∧ i < 10 ^ 19 ∧ 6 + n ≤ x.L.length ∧
        0x0A#8 ∉ x.L.take (6 + n) ∧
        ConLeche.Json.parseNumber (line (x.L.drop 6)) = some ((i : Int), (line (x.L.drop 6)).drop n)
    | .tconst wi _ _ => fun s => TBase V cap pre dc x t (wiZ wi) s ∧
        Win (bytesU x.L) 0 [123, 34, 99, 111, 110, 115, 116, 34]
    | .tthm wi _ _ => fun s => TBase V cap pre dc x t (wiZ wi) s ∧
        Win (bytesU x.L) 0 [123, 34, 116, 104, 109, 34, 58, 123]
    | .tdef wi _ _ => fun s => TBase V cap pre dc x t (wiZ wi) s ∧
        Win (bytesU x.L) 0 [123, 34, 100, 101, 102, 34, 58, 123]
    | .tie wi _ _ => fun s => TBase V cap pre dc x t (wiZ wi) s ∧ Win (bytesU x.L) 0 [123, 34, 105, 101]
    | .rzf wi _ _ f0 => fun s => FRegs V cap pre dc x t s ∧
        ZImg V cap pre x t { wi with c := { wi.c with fuel := f0 } } ∧ x.fl = 0 ∧
        s.regs.rbx.toBitVec = x.base ∧ s.regs.r12.toBitVec = 0#64
    | .rz wi _ _ => fun s => FRegs V cap pre dc x t s ∧ ZImg V cap pre x t wi ∧ x.fl = 0 ∧
        s.regs.rbx.toBitVec = x.base ∧ s.regs.r12.toBitVec = 0#64
  mem
    | .zero _ wi w16 w24 | .rz wi w16 w24 => fun s =>
        Satisfies (FMem V cap pre dc x R ra t (qw V cap pre x wi) w16 w24 s.regs.rsp.toBitVec)
    | .gen wi w16 w24 | .tin wi w16 w24 | .tconst wi w16 w24 | .tthm wi w16 w24 | .tdef wi w16 w24 | .tie wi w16 w24 => fun s =>
        Satisfies (FMem V cap pre dc x R ra t (qw V cap pre x (wiZ wi)) w16 w24 s.regs.rsp.toBitVec)
    | .tnum wi w16 w24 i _ => fun s =>
        Satisfies (FMem V cap pre dc x R ra t (qw V cap pre x (wiI wi i)) w16 w24 s.regs.rsp.toBitVec)
    | .rzf wi w16 w24 f0 => fun s =>
        Satisfies (FMem32 V cap pre dc x R ra t (qw V cap pre x wi) w16 w24 f0 s.regs.rsp.toBitVec)
  meas
    | .zero b .. => fun _ => if b then 10 else 100
    | .gen .. => fun _ => 5
    | .tin .. | .tconst .. | .tthm .. | .tdef .. | .tie .. => fun _ => 90
    | .tnum .. => fun _ => 80
    | .rzf .. => fun _ => 30
    | .rz .. => fun _ => 20

/-! ## Where the head ends: the hypotheses of its regions -/

/-- A run from `pg_line__member` at a line state `g` with the outer cut `member`'s precondition and memory reaches
`T`. -/
def MemH (dc : Nat) (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData)
    (T : MachineState → Prop) : Prop :=
  ∀ (g : LS) (s : MachineData),
    (LAll V cap pre dc x t g s ∧ LCont x.L g.kvs g.c ∧ s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 g.c) →
    Satisfies (FMem V cap pre dc x R ra t (qw V cap pre x g.wi) g.s16 g.s24 s.regs.rsp.toBitVec) s.dmem →
    Runs (Kraken.Labels.label! "pg_line__member") s T

/-- A run from `pg_line__end` at a line state `g` and the line's `}` at `c1`, with the outer cut `lend`'s
precondition and memory, reaches `T`. -/
def LendH (dc : Nat) (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData)
    (T : MachineState → Prop) : Prop :=
  ∀ (g : LS) (c1 : Nat) (s : MachineData),
    (LAll V cap pre dc x t g s ∧ LContA x.L g.kvs g.c ∧
      skipWs (line (x.L.drop g.c)) = line (x.L.drop c1) ∧ g.c ≤ c1 ∧ c1 < x.L.length ∧
      0x0A#8 ∉ x.L.take c1 ∧ s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 c1) →
    Satisfies (FMem V cap pre dc x R ra t (qw V cap pre x g.wi) g.s16 g.s24 s.regs.rsp.toBitVec) s.dmem →
    Runs (Kraken.Labels.label! "pg_line__end") s T

/-- A give-up (`r14`, `r15`, DF and `Kept` as at the entry `t`, the caller's frame `R` in memory) is in `T`. -/
def EndH (R : SepProp) (t : MachineData) (T : MachineState → Prop) : Prop :=
  ∀ (a : Int64) (s : MachineData), ConLecheX86.Prove.Exit.GiveUpAt t a s → s.dmem ⊨ anyHeap ∗ R → Runs a s T

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
