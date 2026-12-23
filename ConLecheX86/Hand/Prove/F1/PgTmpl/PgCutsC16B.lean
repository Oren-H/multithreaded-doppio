import ConLecheX86.Prove.F1.PgCuts
import ConLecheX86.F2.Prove.F1.PgViewC
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F1.PgViewCB
import ConLecheX86.F2.Prove.F10.PartTwinC
import ConLecheX86.Hand.Prove.F1.PgTmplCode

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
open_if_ns ConLecheX86.F2.Prove.F1.PgLine

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC LKeepCB.toC lineFcB lineFcB_ro lineFcB_cells lineFcB_ok lineFcB_acc lineFcB_keep)  
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LImg LKeepC)
open ConLecheX86.Prove.F1.PsView (LineAt)

variable (V : Tables2) (cap : Nat) (pre : Array DeclH) [XHost]

/-- The view `pg_line` is proved for in the capped binary: STRBUF of `cap` bytes. -/
abbrev W : RestView := (lineFcB cap).view pre

/-- The ghost values of a call of `pg_line`: a line reader's, and whether the call only reads (`ro`: the line's record
stays in LREC and no applier is called). -/
structure RArgs (V : Tables2) (cap : Nat) (pre : Array DeclH) extends PgArgs V (W cap pre) where
  ro : Bool

/-- The call's two flags as `esi` holds them: bit 0 `first`, bit 1 `ro`. -/
def RArgs.fl {V : Tables2} {cap : Nat} {pre : Array DeclH} (x : RArgs V cap pre) : Nat := x.first.toNat + 2 * x.ro.toNat

theorem RArgs.fl_lt {V : Tables2} {cap : Nat} {pre : Array DeclH} (x : RArgs V cap pre) : x.fl < 4 := by
  unfold RArgs.fl; cases x.first <;> cases x.ro <;> decide

theorem RArgs.fl_zero {V : Tables2} {cap : Nat} {pre : Array DeclH} {x : RArgs V cap pre} (h : x.fl = 0) :
    x.first = false ∧ x.ro = false := by
  unfold RArgs.fl at h; revert h; cases x.first <;> cases x.ro <;> decide

/-- The line is applied (the call is not one that only reads), with the state `p'`. -/
def StepR {V : Tables2} {cap : Nat} {pre : Array DeclH} (room : Room) (x : RArgs V cap pre) (p' : PState) : Prop :=
  x.ro = false ∧ stepOf room x.first x.p (line x.L) = .ok p'

/-- What a call that only reads leaves: the line's record `(pl, idx)`, placed where the line stands, in LREC and the
reader's cells `wi`. -/
def ReadR (x : RArgs V cap pre) (B S : BitVec 64) (wi : LImg) (pl : LinePayload) (idx : Option (IdxKey × Nat)) :
    Prop :=
  lineRecord (line x.L) = some (recOf pl idx) ∧ (recOf pl idx).placed x.first = true ∧ PlAt x.base x.L wi wi.lr pl ∧
  (idx.isSome → ConLecheX86.Prove.F1.wn wi.lr 1 = idxVal idx) ∧ idxCode idx = clsOf (plCode pl) ∧ plCode pl ≠ 0 ∧
  POK V (W cap pre) x.p ⟨x.q.img, x.q.vi, x.q.ids, wi⟩ ∧ PAcc V (W cap pre) B S ⟨x.q.img, x.q.vi, x.q.ids, wi⟩ ∧
  LKeepCB x.q.wi wi

/-- **The contract of `pg_line` for both kinds of call** (`rdi` = the line's first byte, `esi` = `x.fl`): when `ro` is
false, what `pgLineCT` says; when it is true, the line is read, checked and placed, its record stands in LREC, and
nothing is applied. -/
def pgLineRT (room : Room) : Contract (RArgs V cap pre) where
  pre x t := (x.base ↦ᵣ x.L) ∗ (W cap pre).ro ∗ PCells V (W cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec x.q
  args x t := t.regs.rdi.toBitVec = x.base ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.fl ∧
    ConLecheX86.Prove.F1.PsView.LineAt x.L ∧ POK V (W cap pre) x.p x.q
  post x t s := match x.ro with
    | false => (ConLecheX86.F2.Prove.Twin.pgLineCT V (W cap pre) room).post x.toPgArgs t s
    | true => ∃∗ wi : LImg, ∃∗ pl : LinePayload, ∃∗ idx : Option (IdxKey × Nat),
        ⌜ReadR V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec wi pl idx⌝ ∗
        ((x.base ↦ᵣ x.L) ∗ (W cap pre).ro ∗ PCells V (W cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec
          ⟨x.q.img, x.q.vi, x.q.ids, wi⟩)
  res x _ s := s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 ((line x.L).length + 1)
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK x.base x.L.length ∧ PAcc V (W cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec x.q

/-- The parse state's image with the reader's cells `wi` (the store, tables and maps of the call). -/
def qw (x : RArgs V cap pre) (wi : LImg) : PImg V (W cap pre) := ⟨x.q.img, x.q.vi, x.q.ids, wi⟩

/-- The cut table's measure unit (above every rank: `qdig`'s rank is 32 + the digits left). -/
def K (x : RArgs V cap pre) : Nat := x.L.length + 2 ^ 29

/-- The measure at cursor `pos` with rank `rk` (rk < K). -/
def pm (x : RArgs V cap pre) (pos rk : Nat) : Nat := (x.L.length + 1 - pos) * K V cap pre x + rk

/-- **The frame** at every cut but the entry (`rsp` 72 below the entry's: four saved words and 40 bytes of
locals), the call's facts, r14, r15, DF and the machine constants kept. -/
def FRegs (dc : Nat) (x : RArgs V cap pre) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  LineAt x.L ∧ RdOK x.base x.L.length ∧ StackAt (dc + 80) t.regs.rsp.toBitVec ∧ dc + 88 < 2 ^ 64

/-- **The memory at every cut but the entry**, relative to the cut's `rsp` `r`: the return cell, the four saved
words, slot 32 (unused), the slot words `s24`, `s16`, the result pair's 16 bytes, the call's return slot and
the callees' grant `dc`, the line's lend, the read-only data, the parse state's cells with image `q`, the
caller's frame. -/
def FMem (dc : Nat) (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) (q : PImg V (W cap pre))
    (s16 s24 : BitVec 64) (r : BitVec 64) : SepProp :=
  ((r + 72#64) ↦₆₄ ra.toBitVec) ∗ ((r + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
  ((r + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
  ((r + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (r + 32#64) 8 ∗ ((r + 24#64) ↦₆₄ s24) ∗
  ((r + 16#64) ↦₆₄ s16) ∗ memRegion r 16 ∗ memRegion (r - 8#64) 8 ∗
  memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc ∗
  (((x.base ↦ᵣ x.L) ∗ (W cap pre).ro ∗ PCells V (W cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec q) ∗ R)

/-- **The line state `g` stands**: the image of the call's parse state with the reader's cells `g.wi`, its
access facts; the members' decoding; LREC word 1 holds the index; the cursor before the LF. -/
def LInv (x : RArgs V cap pre) (B S : BitVec 64) (g : LS) : Prop :=
  POK V (W cap pre) x.p (qw V cap pre x g.wi) ∧ PAcc V (W cap pre) B S (qw V cap pre x g.wi) ∧
  decodeLineMembers g.kvs none .absent = .ok (g.idx, g.pl) ∧
  ((g.idx.isSome → plCode g.pl ≠ 22 → ConLecheX86.Prove.F1.wn g.wi.lr 1 = idxVal g.idx) ∧ (g.idx = none → wd g.wi.lr 1 = 0#64)) ∧
  g.c < x.L.length ∧ 0x0A#8 ∉ x.L.take g.c ∧ LKeepCB x.q.wi g.wi

/-- r12 holds the index key's code and the call's flags `x.fl` from bit 8 on (bit 8 `first`, bit 9 `ro`). -/
def R12 (x : RArgs V cap pre) (g : LS) (s : MachineData) : Prop :=
  s.regs.r12.toBitVec = BitVec.ofNat 64 (idxCode g.idx + 256 * x.fl)

/-- Where the line's object stands between members: `LCont` at a key (`member`) or `LContA` after a value. -/
def LAll (dc : Nat) (x : RArgs V cap pre) (t : MachineData) (g : LS) (s : MachineData) : Prop :=
  FRegs V cap pre dc x t s ∧ LInv V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧
  PlAt x.base x.L g.wi g.wi.lr g.pl ∧ R12 V cap pre x g s

def PayPre (dc : Nat) (x : RArgs V cap pre) (t : MachineData) (g : LS) (r cv : Nat) (s : MachineData) : Prop :=
  FRegs V cap pre dc x t s ∧ LInv V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧ R12 V cap pre x g s ∧
  g.pl = .absent ∧ ConLecheX86.Prove.F1.wn g.wi.lr 0 = keyCode r ∧ (∀ j, 2 ≤ j → j < 12 → wd g.wi.lr j = 0#64) ∧
  r < 27 ∧ LMem x.L g.kvs (keySpell r) cv ∧ g.c < cv ∧ At x.L cv ∧
  s.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 cv ∧ s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 cv ∧
  s.regs.rbp.toBitVec = PgTables.keysAddr + BitVec.ofNat 64 (32 * r)

def OBase (x : RArgs V cap pre) (g : LS) (o : OS) (s : MachineData) : Prop :=
  g.pl = .absent ∧ o.r < 27 ∧ keyAct o.r = 4 ∧ keyCode o.r = o.k ∧ IsObjKind o.k ∧
  LMem x.L g.kvs (keySpell o.r) o.cv ∧ x.L[o.cv]? = some 0x7B#8 ∧ At x.L o.cv ∧ o.cv < o.c ∧
  o.c < x.L.length ∧ 0x0A#8 ∉ x.L.take o.c ∧
  ConLecheX86.Prove.F1.wn g.wi.lr 0 = o.k ∧ OEnc o.k x.base x.L g.wi g.wi.lr o.st o.seen o.fresh ∧
  decodeMembers (okind o.k).fields o.okvs 0 (okind o.k).init = .ok (UInt32.ofNat o.seen, o.st) ∧
  o.seen < 2 ^ nrows o.k ∧
  (∀ j < nrows o.k, o.seen.testBit j = true → drowVk o.k j = 4 →
    ∃ sb str rest, g.s24 = x.base + BitVec.ofNat 64 sb ∧ (okind o.k).get o.st j = .str str ∧ sb ≤ x.L.length ∧
      0x0A#8 ∉ x.L.take sb ∧ parseStringRest (line (x.L.drop sb)) = some (str, rest)) ∧
  s.regs.rbp.toBitVec = PgTables.descAddr + BitVec.ofNat 64 (kdesc o.k)

def OVal (x : RArgs V cap pre) (g : LS) (o : OS) (j cv' : Nat) (s : MachineData) : Prop :=
  j < nrows o.k ∧ o.seen.testBit j = false ∧ OMem x.L o.cv o.okvs (descSpell o.k j) cv' ∧ o.c < cv' ∧
  At x.L cv' ∧ s.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 cv' ∧
  s.regs.rsi.toBitVec = s.regs.r14.toBitVec + 1280#64 + BitVec.ofNat 64 (drowOff o.k j) ∧
  g.s16 = PgTables.descAddr + BitVec.ofNat 64 (kdesc o.k + 16 + 32 * j)

/-- The record a matched line is, and the next line's first byte in slot 16 (after `pg_line__class`). -/
def LDone (x : RArgs V cap pre) (g : LS) : Prop :=
  lineRecord (line x.L) = some (recOf g.pl g.idx) ∧
  g.s16 = x.base + BitVec.ofNat 64 ((line x.L).length + 1) ∧ plCode g.pl ≠ 0 ∧
  idxCode g.idx = clsOf (plCode g.pl)

/-! ## The cut table -/

/-- The cuts of `pg_line`, one per label but `pg_line__payload`'s targets' common entry. `oval vk` is the object
loop's value dispatch target of value kind `vk` (1 onat, 2 obool, 3 olist, 4 ostr, 5 obinfo, 6 ohints);
`acall kc` the applier call of LREC kind `kc`. -/
inductive Cut (V : Tables2) (cap : Nat) (pre : Array DeclH) where
  | entry
  | member (g : LS)
  | payload (g : LS) (r cv : Nat)
  | ind (g : LS) (r cv : Nat)
  | nat (g : LS) (r cv : Nat)
  | pair (g : LS) (r cv : Nat)
  | qnat (g : LS) (r cv : Nat)
  | strv (g : LS) (r cv : Nat)
  /-- a byte array literal's value: a string of hexadecimal digit pairs -/
  | bytev (g : LS) (r cv : Nat)
  | obj (g : LS) (r cv : Nat)
  /-- the digit loop: `s` the string (its `n` bytes at LREC word 2), `e` the value's end, `i` digits checked -/
  | qdig (g : LS) (r cv : Nat) (s : String) (e i : Nat)
  | rdx (g : LS)
  | after (g : LS)
  | omem (g : LS) (o : OS)
  | oval (vk : Nat) (g : LS) (o : OS) (j cv' : Nat)
  | ohobj (g : LS) (o : OS) (j cv' : Nat)
  /-- a NAT / BOOL / BINFO value `v` read to `e`, its row value `rv` in rax -/
  | ostore (g : LS) (o : OS) (j cv' e : Nat) (v : Json) (rv : RV)
  | oafter (g : LS) (o : OS)
  | oend (g : LS) (o : OS) (c2 : Nat)
  /-- `def`'s safety string `str` read again from slot 24 (after a `hints` row) -/
  | redo (g : LS) (str : String)
  | lend (g : LS) (c1 : Nat)
  | cls (g : LS)
  /-- a line that is not the header, with `first` or `ro` set -/
  | bits (g : LS)
  | hdr (g : LS)
  | expr (g : LS)
  | acall (kc : Nat) (g : LS)
  /-- the call of `pa_byteval` (LREC kind 24) -/
  | abyte (g : LS)
  | aind (g : LS)
  | ret (q : PImg V (W cap pre)) (p' : PState) (nx s24 : BitVec 64)
  /-- the return of a call that only reads -/
  | retR (g : LS)

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
