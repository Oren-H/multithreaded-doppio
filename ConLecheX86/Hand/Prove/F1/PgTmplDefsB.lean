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

open ConLecheX86.Prove.F1.PgLine hiding W

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAcc LAcc.toC LAccC LAccC.rd_strbytes LCells LCellsC LCellsC_def LCellsC_noRO LCells_def LCells_noRO LImg LImg.xcap LKeep LKeep.refl LKeep.trans LKeepC LKeepC.refl LKeepC.trans LOK LOK.toC LOKc LRo LRo_def LRo_plain append_push declCells_noRO litResOK_of_flags)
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

/-! ## Where the head ends: the hypotheses of its regions -/

/-- A give-up (`r14`, `r15`, DF and `Kept` as at the entry `t`, the caller's frame `R` in memory) is in `T`. -/
def EndH (R : SepProp) (t : MachineData) (T : MachineState → Prop) : Prop :=
  ∀ (a : Int64) (s : MachineData), ConLecheX86.Prove.Exit.GiveUpAt t a s → s.dmem ⊨ anyHeap ∗ R → Runs a s T

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
