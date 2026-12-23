import ConLecheX86.F2.Prove.F1.Rn.ParseC
import ConLecheX86.F2.Prove.F1.Rn.PgApply.Code
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR9C16B
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR9LentC16TB
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLecheX86.Prove.F1 (line bytesU)
open ConLecheX86.Prove.Twin (IdKeep)
open ConLecheX86.F2.Prove.Twin (applyCT applyBCT applyBICT)
open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts aLab wn

namespace ConLecheX86.F2.Prove.F1.Rn.PgApply
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (LKeepCB LKeepCB.refl lineFcB)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LAccC LCells LCellsC LCellsC_def LCells_def LImg LImg.xcap LOKc append_push)
open ConLecheX86.Prove.F1.Rn (RecAt)
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl

variable (V : Tables2) (cap : Nat) (pre : Array DeclH) [XHost]

variable {V cap pre} in
/-- The reader's image of the call. -/
def xwi (x : ApArgs V cap pre) : LImg := x.q.wi

variable {V cap pre} in
/-- The parse state's image of the call. -/
def xq (x : ApArgs V cap pre) : PImg V (W cap pre) := ⟨x.q.img, x.q.vi, x.q.ids, xwi x⟩

/-- **The frame** at every cut but the entry (`rsp` 8 below the entry's), the call's facts, the registers that the
caller keeps, DF and the machine constants. -/
def FRegs (dc : Nat) (x : ApArgs V cap pre) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  Kraken.X64.SysV.SavedRegs t s ∧ RdOK x.base x.L.length ∧ StackAt (dc + 16) t.regs.rsp.toBitVec ∧ dc + 16 < 2 ^ 64

/-- **The memory at every cut but the entry**, relative to the cut's `rsp` `r`: the return cell, the padding word, the
call's return slot and the callees' grant `dc`, the line's bytes, the parse state's cells with image `q`, the
caller's frame. -/
def FMem (dc : Nat) (x : ApArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (q : PImg V (W cap pre))
    (r : BitVec 64) : SepProp :=
  ((r + 8#64) ↦₆₄ ra.toBitVec) ∗ memRegion r 8 ∗ memRegion (r - 8#64) 8 ∗
  memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc ∗
  (((x.base ↦ᵣ x.L) ∗ PCells V (W cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec q) ∗ R)

def LAll (dc : Nat) (x : ApArgs V cap pre) (t s : MachineData) : Prop :=
  FRegs V cap pre dc x t s ∧ RecAt x.base x.L (xwi x) x.pl x.idx ∧ POK V (W cap pre) x.p (xq x) ∧
  PAcc V (W cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec (xq x)

/-- The label of the applier call of kind `kc`. -/
def aLab (kc : Nat) : String :=
  if kc = 10 then "pg_apply__a_app" else if kc = 12 then "pg_apply__a_pi" else if kc = 11 then "pg_apply__a_lam"
  else if kc = 9 then "pg_apply__a_const" else if kc = 1 then "pg_apply__a_nstr"
  else if kc = 2 then "pg_apply__a_nnum" else if kc = 3 then "pg_apply__a_lsucc"
  else if kc = 4 then "pg_apply__a_lmax" else if kc = 5 then "pg_apply__a_limax"
  else if kc = 6 then "pg_apply__a_lparam" else if kc = 7 then "pg_apply__a_bvar"
  else if kc = 8 then "pg_apply__a_sort" else if kc = 13 then "pg_apply__a_let"
  else if kc = 14 then "pg_apply__a_proj" else "pg_apply__a_natval"

/-- The cuts of `pg_apply`. -/
inductive Cut (V : Tables2) (cap : Nat) (pre : Array DeclH) where
  | entry
  | expr
  | acall (kc : Nat)
  | abyte
  | aind
  | ret (q : PImg V (W cap pre)) (p' : PState)

/-- The cut table of `pg_apply`, for the room, the callees' grant `dc`, the ghost `x`, the caller's frame `R`, the
return address `ra` and the entry state `t`. -/
def cuts (room : Room) (dc : Nat) (x : ApArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut V cap pre) where
  lab
    | .entry => "pg_apply"
    | .expr => "pg_apply__expr"
    | .acall kc => aLab kc
    | .abyte => "pg_apply__a_byteval"
    | .aind => "pg_apply__aind"
    | .ret .. => "pg_apply__ret"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (pgApplyCT V cap pre room).args x s ∧
        (pgApplyCT V cap pre room).acc x s ∧ StackAt (dc + 16) s.regs.rsp.toBitVec ∧ dc + 16 < 2 ^ 64
    | .expr => fun s => LAll V cap pre dc x t s ∧ (wn (xwi x).lr 0 < 17 ∨ wn (xwi x).lr 0 = 24) ∧
        s.regs.rsi.toBitVec = s.regs.r14.toBitVec + 1280#64 ∧ s.regs.rax.toBitVec = wd (xwi x).lr 0
    | .acall kc => fun s => LAll V cap pre dc x t s ∧ wn (xwi x).lr 0 = kc ∧ kc < 16 ∧
        s.regs.rdi.toBitVec = wd (xwi x).lr 1 ∧ s.regs.rsi.toBitVec = wd (xwi x).lr 2 ∧
        s.regs.rdx.toBitVec = wd (xwi x).lr 3 ∧ s.regs.rcx.toBitVec = wd (xwi x).lr 4 ∧
        s.regs.r8.toBitVec = wd (xwi x).lr 5 ∧ s.regs.r9.toBitVec = wd (xwi x).lr 6
    | .abyte => fun s => LAll V cap pre dc x t s ∧ wn (xwi x).lr 0 = 24 ∧
        s.regs.rdi.toBitVec = wd (xwi x).lr 1 ∧ s.regs.rsi.toBitVec = wd (xwi x).lr 2 ∧
        s.regs.rdx.toBitVec = wd (xwi x).lr 3
    | .aind => fun s => LAll V cap pre dc x t s ∧ wn (xwi x).lr 0 = 22 ∧
        s.regs.rdi.toBitVec = s.regs.r14.toBitVec + 1280#64
    | .ret q p' => fun s => FRegs V cap pre dc x t s ∧
        applyLineMF2 room x.p (recOf x.pl x.idx) 1 = .ok p' ∧ POK V (W cap pre) p' q ∧
        PAcc V (W cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec q ∧ Grow2 x.q.img q.img ∧
        LKeepCB x.q.wi q.wi ∧ IdKeep x.q.ids q.ids
  mem
    | .entry => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dc + 16)) (dc + 16) ∗
        ((pgApplyCT V cap pre room).pre x t.noMem ∗ R))
    | .expr | .acall _ | .abyte | .aind =>
        fun s => Satisfies (FMem V cap pre dc x R ra t (xq x) s.regs.rsp.toBitVec)
    | .ret q _ => fun s => Satisfies (FMem V cap pre dc x R ra t q s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 40
    | .expr => fun _ => 20
    | .acall _ | .abyte | .aind => fun _ => 15
    | .ret .. => fun _ => 5

variable {V cap pre}

omit [XHost] in
/-- The grant below the entry's `rsp` `r + 8`: the padding word, the call's return slot, the callees' grant. -/
theorem grant_frame (r : BitVec 64) (dc : Nat) (hd : dc + 16 < 2 ^ 64) :
    memRegion (r + 8#64 - BitVec.ofNat 64 (dc + 16)) (dc + 16) =
      memRegion r 8 ∗ (memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc) := by
  rw [region_top_split (n := 8) (by omega) hd, show dc + 16 - 8 = dc + 8 by omega,
    show r + 8#64 - BitVec.ofNat 64 8 = r by bv_omega,
    region_top_split (r := r) (n := 8) (by omega) (by omega), show dc + 8 - 8 = dc by omega]

/-- The callee's stack at a call from a cut (`rsp` = `r`, the entry's `rsp` `r + 8`). -/
theorem stk_call {dc : Nat} {r tr : BitVec 64} (hsp : tr = r + 8#64) (hstk : StackAt (dc + 16) tr) :
    StackAt dc (r - 8) := by
  subst hsp
  have e : r - 8 - BitVec.ofNat 64 dc = r + 8#64 - BitVec.ofNat 64 (dc + 16) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dc = D; bv_omega
  refine ⟨hstk.1.within ?_, hstk.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> omega

/-- A give-up of a callee called at `s` (`r14`, `r15` there as at the entry `t`): `pg_apply`'s end. -/
theorem ap_end {room : Room} {dc : Nat} {x : ApArgs V cap pre} {R : SepProp} {ra : Int64}
    {t s st : MachineData} {a : Int64} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hkept : Kept t s) (hends : ConLecheX86.Prove.Exit.GiveUpAt s a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (pgApplyCT V cap pre room).Outcome (dc + 16) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨hends.trans h14 h15 hkept, hm⟩

/-- The step of an expression record. -/
theorem step_expr {room : Room} {x : ApArgs V cap pre} {r : ExprRec} {p' : PState} (hpl : x.pl = .expr r)
    (he : exprEntryF2 x.p (idxVal x.idx) r = .ok p') : applyLineMF2 room x.p (recOf x.pl x.idx) 1 = .ok p' := by
  have h1 : recOf x.pl x.idx = .expr (idxVal x.idx) r := by rw [hpl]; rfl
  simp only [h1, applyLineMF2, LineRec.placed]
  simpa using he

/-- The step of a name record. -/
theorem step_name {room : Room} {x : ApArgs V cap pre} {r : NameRec} {p' : PState} (hpl : x.pl = .name r)
    (he : nameEntryMkF2 x.p (idxVal x.idx) r = .ok p') : applyLineMF2 room x.p (recOf x.pl x.idx) 1 = .ok p' := by
  have h1 : recOf x.pl x.idx = .name (idxVal x.idx) r := by rw [hpl]; rfl
  simp only [h1, applyLineMF2, LineRec.placed]
  simpa using he

/-- The step of a level record. -/
theorem step_level {room : Room} {x : ApArgs V cap pre} {r : LevelRec} {p' : PState} (hpl : x.pl = .level r)
    (he : levelEntryF2 x.p (idxVal x.idx) r = .ok p') : applyLineMF2 room x.p (recOf x.pl x.idx) 1 = .ok p' := by
  have h1 : recOf x.pl x.idx = .level (idxVal x.idx) r := by rw [hpl]; rfl
  simp only [h1, applyLineMF2, LineRec.placed]
  simpa using he

/-- The step of a declaration record, when the room is unbounded. -/
theorem step_decl {room : Room} {x : ApArgs V cap pre} {d : DeclRec} {dh : DeclH} (hpl : x.pl = .decl d)
    (hd : declOfH x.p d = .ok dh) (hroom : ∀ ds dh, room ds dh = true) :
    applyLineMF2 room x.p (recOf x.pl x.idx) 1 = .ok { x.p with decls := x.p.decls.push dh } := by
  have h1 : recOf x.pl x.idx = .decl d := by rw [hpl]; rfl
  simp [h1, applyLineMF2, LineRec.placed, hd, hroom, bind, Except.bind]
  try rfl

end ConLecheX86.F2.Prove.F1.Rn.PgApply
