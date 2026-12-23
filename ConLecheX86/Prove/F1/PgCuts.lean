import ConLecheX86.Prove.F1.PgKeys
import ConLecheX86.Prove.F1.PgJson
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import AsmRead

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines ConLecheX86.Prove.F1.PsView ConLecheX86.Prove.F1.PgView
open ConLeche ConLeche.Frontend
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText)
open ConLecheX86.Prove.F1 (line bytesU)

namespace ConLecheX86.Prove.F1.PgLine

/-! ## The code -/

/-! ## The ghost states -/

structure LS where
  c : Nat
  kvs : List (String × Json)
  idx : Option (IdxKey × Nat)
  pl : LinePayload
  wi : LImg
  s16 : BitVec 64
  s24 : BitVec 64

structure OS where
  k : Nat
  r : Nat
  cv : Nat
  c : Nat
  okvs : List (String × Json)
  seen : Nat
  st : (okind k).σ
  fresh : Bool

variable (V : Tables) (pre : Array DeclH) [XHost]

/-- The view `pg_line` is proved for. -/
abbrev W : RestView := lineF.view pre

/-- The parse state's image with the reader's cells `wi` (the store, tables and maps of the call). -/
def qw (x : PgArgs V (W pre)) (wi : LImg) : PImg V (W pre) := ⟨x.q.img, x.q.vi, x.q.ids, wi⟩

/-- The cut table's measure unit (above every rank: `qdig`'s rank is 32 + the digits left). -/
def K (x : PgArgs V (W pre)) : Nat := x.L.length + 2 ^ 29

/-- The measure at cursor `pos` with rank `rk` (rk < K). -/
def pm (x : PgArgs V (W pre)) (pos rk : Nat) : Nat := (x.L.length + 1 - pos) * K V pre x + rk

/-- A position of the line before its LF, whitespace skipped there. -/
def At (L : List (BitVec 8)) (c : Nat) : Prop :=
  c < L.length ∧ 0x0A#8 ∉ L.take c ∧ skipWs (line (L.drop c)) = line (L.drop c)

/-- **The frame** at every cut but the entry (`rsp` 72 below the entry's: four saved words and 40 bytes of
locals), the call's facts, r14, r15, DF and the machine constants kept. -/
def FRegs (dc : Nat) (x : PgArgs V (W pre)) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  LineAt x.L ∧ RdOK x.base x.L.length ∧ StackAt (dc + 80) t.regs.rsp.toBitVec ∧ dc + 88 < 2 ^ 64

/-- **The memory at every cut but the entry**, relative to the cut's `rsp` `r`: the return cell, the four saved
words, slot 32 (unused), the slot words `s24`, `s16`, the result pair's 16 bytes, the call's return slot and
the callees' grant `dc`, the line's lend, the read-only data, the parse state's cells with image `q`, the
caller's frame. -/
def FMem (dc : Nat) (x : PgArgs V (W pre)) (R : SepProp) (ra : Int64) (t : MachineData) (q : PImg V (W pre))
    (s16 s24 : BitVec 64) (r : BitVec 64) : SepProp :=
  ((r + 72#64) ↦₆₄ ra.toBitVec) ∗ ((r + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
  ((r + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
  ((r + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (r + 32#64) 8 ∗ ((r + 24#64) ↦₆₄ s24) ∗
  ((r + 16#64) ↦₆₄ s16) ∗ memRegion r 16 ∗ memRegion (r - 8#64) 8 ∗
  memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc ∗
  (((x.base ↦ᵣ x.L) ∗ (W pre).ro ∗ PCells V (W pre) t.regs.r15.toBitVec t.regs.r14.toBitVec q) ∗ R)

/-- **The line state `g` stands**: the image of the call's parse state with the reader's cells `g.wi`, its
access facts; the members' decoding; LREC word 1 holds the index; the cursor before the LF. -/
def LInv (x : PgArgs V (W pre)) (B S : BitVec 64) (g : LS) : Prop :=
  POK V (W pre) x.p (qw V pre x g.wi) ∧ PAcc V (W pre) B S (qw V pre x g.wi) ∧
  decodeLineMembers g.kvs none .absent = .ok (g.idx, g.pl) ∧
  ((g.idx.isSome → plCode g.pl ≠ 22 → wn g.wi.lr 1 = idxVal g.idx) ∧ (g.idx = none → wd g.wi.lr 1 = 0#64)) ∧
  g.c < x.L.length ∧ 0x0A#8 ∉ x.L.take g.c ∧ LKeep x.q.wi g.wi

/-- r12 holds the index key's code and `first` (bit 8). -/
def R12 (x : PgArgs V (W pre)) (g : LS) (s : MachineData) : Prop :=
  s.regs.r12.toBitVec = BitVec.ofNat 64 (idxCode g.idx + 256 * x.first.toNat)

/-- Where the line's object stands between members: `LCont` at a key (`member`) or `LContA` after a value. -/
def LAll (dc : Nat) (x : PgArgs V (W pre)) (t : MachineData) (g : LS) (s : MachineData) : Prop :=
  FRegs V pre dc x t s ∧ LInv V pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧
  PlAt x.base x.L g.wi g.wi.lr g.pl ∧ R12 V pre x g s

def PayPre (dc : Nat) (x : PgArgs V (W pre)) (t : MachineData) (g : LS) (r cv : Nat) (s : MachineData) : Prop :=
  FRegs V pre dc x t s ∧ LInv V pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧ R12 V pre x g s ∧
  g.pl = .absent ∧ wn g.wi.lr 0 = keyCode r ∧ (∀ j, 2 ≤ j → j < 12 → wd g.wi.lr j = 0#64) ∧
  r < 26 ∧ LMem x.L g.kvs (keySpell r) cv ∧ g.c < cv ∧ At x.L cv ∧
  s.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 cv ∧ s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 cv ∧
  s.regs.rbp.toBitVec = PgTables.keysAddr + BitVec.ofNat 64 (32 * r)

def OBase (x : PgArgs V (W pre)) (g : LS) (o : OS) (s : MachineData) : Prop :=
  g.pl = .absent ∧ o.r < 26 ∧ keyAct o.r = 4 ∧ keyCode o.r = o.k ∧ IsObjKind o.k ∧
  LMem x.L g.kvs (keySpell o.r) o.cv ∧ x.L[o.cv]? = some 0x7B#8 ∧ At x.L o.cv ∧ o.cv < o.c ∧
  o.c < x.L.length ∧ 0x0A#8 ∉ x.L.take o.c ∧
  wn g.wi.lr 0 = o.k ∧ OEnc o.k x.base x.L g.wi g.wi.lr o.st o.seen o.fresh ∧
  decodeMembers (okind o.k).fields o.okvs 0 (okind o.k).init = .ok (UInt32.ofNat o.seen, o.st) ∧
  o.seen < 2 ^ nrows o.k ∧
  (∀ j < nrows o.k, o.seen.testBit j = true → drowVk o.k j = 4 →
    ∃ sb str rest, g.s24 = x.base + BitVec.ofNat 64 sb ∧ (okind o.k).get o.st j = .str str ∧ sb ≤ x.L.length ∧
      0x0A#8 ∉ x.L.take sb ∧ parseStringRest (line (x.L.drop sb)) = some (str, rest)) ∧
  s.regs.rbp.toBitVec = PgTables.descAddr + BitVec.ofNat 64 (kdesc o.k)

def OVal (x : PgArgs V (W pre)) (g : LS) (o : OS) (j cv' : Nat) (s : MachineData) : Prop :=
  j < nrows o.k ∧ o.seen.testBit j = false ∧ OMem x.L o.cv o.okvs (descSpell o.k j) cv' ∧ o.c < cv' ∧
  At x.L cv' ∧ s.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 cv' ∧
  s.regs.rsi.toBitVec = s.regs.r14.toBitVec + 1280#64 + BitVec.ofNat 64 (drowOff o.k j) ∧
  g.s16 = PgTables.descAddr + BitVec.ofNat 64 (kdesc o.k + 16 + 32 * j)

/-- The word a NAT / BOOL / BINFO row's value is stored as. -/
def rvWord : RV → BitVec 64
  | .nat n => BitVec.ofNat 64 n
  | .bool b => BitVec.ofNat 64 b.toNat
  | .binfo b => BitVec.ofNat 64 (biCode b)
  | _ => 0#64

/-- The record a matched line is, and the next line's first byte in slot 16 (after `pg_line__class`). -/
def LDone (x : PgArgs V (W pre)) (g : LS) : Prop :=
  lineRecord (line x.L) = some (recOf g.pl g.idx) ∧
  g.s16 = x.base + BitVec.ofNat 64 ((line x.L).length + 1) ∧ plCode g.pl ≠ 0 ∧
  idxCode g.idx = clsOf (plCode g.pl)

/-- The applier's label of LREC kind `kc` (`pg_line__a_*`; `pa_strval` is called from `pg_line__expr`). -/
def aLab (kc : Nat) : String :=
  if kc = 10 then "pg_line__a_app" else if kc = 12 then "pg_line__a_pi" else if kc = 11 then "pg_line__a_lam"
  else if kc = 9 then "pg_line__a_const" else if kc = 1 then "pg_line__a_nstr"
  else if kc = 2 then "pg_line__a_nnum" else if kc = 3 then "pg_line__a_lsucc"
  else if kc = 4 then "pg_line__a_lmax" else if kc = 5 then "pg_line__a_limax"
  else if kc = 6 then "pg_line__a_lparam" else if kc = 7 then "pg_line__a_bvar"
  else if kc = 8 then "pg_line__a_sort" else if kc = 13 then "pg_line__a_let"
  else if kc = 14 then "pg_line__a_proj" else "pg_line__a_natval"

/-- The value-kind cut labels of the object loop (`pg_line__o*`). -/
def oLab (vk : Nat) : String :=
  if vk = 1 then "pg_line__onat" else if vk = 2 then "pg_line__obool" else if vk = 3 then "pg_line__olist"
  else if vk = 4 then "pg_line__ostr" else if vk = 5 then "pg_line__obinfo" else "pg_line__ohints"

/-! ## The cut table -/

/-- The cuts of `pg_line`, one per label but `pg_line__payload`'s targets' common entry. `oval vk` is the object
loop's value dispatch target of value kind `vk` (1 onat, 2 obool, 3 olist, 4 ostr, 5 obinfo, 6 ohints);
`acall kc` the applier call of LREC kind `kc`. -/
inductive Cut (V : Tables) (pre : Array DeclH) where
  | entry
  | member (g : LS)
  | payload (g : LS) (r cv : Nat)
  | ind (g : LS) (r cv : Nat)
  | nat (g : LS) (r cv : Nat)
  | pair (g : LS) (r cv : Nat)
  | qnat (g : LS) (r cv : Nat)
  | strv (g : LS) (r cv : Nat)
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
  | hdr (g : LS)
  | expr (g : LS)
  | acall (kc : Nat) (g : LS)
  | aind (g : LS)
  | ret (q : PImg V (W pre)) (p' : PState) (nx s24 : BitVec 64)

/-- The cut table of `pg_line`, for the view's records before the stream `pre`, the room, the callees' grant
`dc`, the ghost `x`, the caller's frame `R`, the return address `ra` and the entry state `t`. -/
def cuts (room : Room) (dc : Nat) (x : PgArgs V (W pre)) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut V pre) where
  lab
    | .entry => "pg_line"
    | .member .. => "pg_line__member"
    | .payload .. => "pg_line__payload"
    | .ind .. => "pg_line__ind"
    | .nat .. => "pg_line__nat"
    | .pair .. => "pg_line__pair"
    | .qnat .. => "pg_line__qnat"
    | .strv .. => "pg_line__strv"
    | .obj .. => "pg_line__obj"
    | .qdig .. => "pg_line__qdig"
    | .rdx .. => "pg_line__rdx"
    | .after .. => "pg_line__after"
    | .omem .. => "pg_line__omem"
    | .oval vk .. => oLab vk
    | .ohobj .. => "pg_line__ohobj"
    | .ostore .. => "pg_line__ostore"
    | .oafter .. => "pg_line__oafter"
    | .oend .. => "pg_line__oend"
    | .redo .. => "pg_line__redo"
    | .lend .. => "pg_line__end"
    | .cls .. => "pg_line__class"
    | .hdr .. => "pg_line__hdr"
    | .expr .. => "pg_line__expr"
    | .acall kc .. => aLab kc
    | .aind .. => "pg_line__aind"
    | .ret .. => "pg_line__ret"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (pgLineC V (W pre) room).args x s ∧
        (pgLineC V (W pre) room).acc x s ∧ StackAt (dc + 80) s.regs.rsp.toBitVec ∧ dc + 88 < 2 ^ 64
    | .member g => fun s => LAll V pre dc x t g s ∧ LCont x.L g.kvs g.c ∧
        s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 g.c
    | .payload g r cv => fun s => LAll V pre dc x t g s ∧ r < 26 ∧ keyAct r ≠ 1 ∧
        LMem x.L g.kvs (keySpell r) cv ∧ g.c < cv ∧ At x.L cv ∧
        s.regs.rax.toBitVec = BitVec.ofNat 64 (keyAct r) ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 (keyCode r) ∧
        s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 cv ∧
        s.regs.rbp.toBitVec = PgTables.keysAddr + BitVec.ofNat 64 (32 * r)
    | .ind g r cv => fun s => PayPre V pre dc x t g r cv s ∧ keyAct r = 7
    | .nat g r cv => fun s => PayPre V pre dc x t g r cv s ∧ keyAct r = 2
    | .pair g r cv => fun s => PayPre V pre dc x t g r cv s ∧ keyAct r = 3
    | .qnat g r cv => fun s => PayPre V pre dc x t g r cv s ∧ keyAct r = 5
    | .strv g r cv => fun s => PayPre V pre dc x t g r cv s ∧ keyAct r = 6
    | .obj g r cv => fun s => PayPre V pre dc x t g r cv s ∧ keyAct r = 4
    | .qdig g r cv str e i => fun s =>
        FRegs V pre dc x t s ∧ LInv V pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧ R12 V pre x g s ∧
        g.pl = .absent ∧ r < 26 ∧ keyAct r = 5 ∧ LMem x.L g.kvs (keySpell r) cv ∧ g.c < cv ∧ At x.L cv ∧
        wn g.wi.lr 0 = 15 ∧ wn g.wi.lr 3 = str.utf8ByteSize ∧ StrAt x.base x.L g.wi (wd g.wi.lr 2) str ∧
        (∀ j, 4 ≤ j → j < 12 → wd g.wi.lr j = 0#64) ∧
        parseValue (line (x.L.drop cv)) = some (.str str, line (x.L.drop e)) ∧ cv < e ∧ e ≤ x.L.length ∧
        0x0A#8 ∉ x.L.take e ∧ i < str.utf8ByteSize ∧
        (∀ b ∈ str.toUTF8.toList.take i, 0x30 ≤ b ∧ b ≤ 0x39) ∧
        s.regs.rcx.toBitVec = wd g.wi.lr 2 + BitVec.ofNat 64 i ∧
        s.regs.rax.toBitVec = BitVec.ofNat 64 (str.utf8ByteSize - i) ∧
        s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 e
    | .rdx g => fun s => LAll V pre dc x t g s ∧ LContA x.L g.kvs g.c ∧
        s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 g.c
    | .after g => fun s => LAll V pre dc x t g s ∧ LContA x.L g.kvs g.c ∧
        s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 g.c
    | .omem g o => fun s =>
        FRegs V pre dc x t s ∧ LInv V pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧ R12 V pre x g s ∧
        OBase V pre x g o s ∧ s.regs.r13.toBitVec = BitVec.ofNat 64 o.seen ∧
        OCont x.L o.cv o.okvs o.c ∧ s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 o.c
    | .oval vk g o j cv' => fun s =>
        FRegs V pre dc x t s ∧ LInv V pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧ R12 V pre x g s ∧
        OBase V pre x g o s ∧ OVal V pre x g o j cv' s ∧ drowVk o.k j = vk ∧ 1 ≤ vk ∧ vk ≤ 6 ∧
        s.regs.r13.toBitVec = BitVec.ofNat 64 (o.seen ||| 2 ^ j)
    | .ohobj g o j cv' => fun s =>
        FRegs V pre dc x t s ∧ LInv V pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧ R12 V pre x g s ∧
        OBase V pre x g o s ∧ OVal V pre x g o j cv' s ∧ drowVk o.k j = 6 ∧
        s.regs.r13.toBitVec = BitVec.ofNat 64 (o.seen ||| 2 ^ j)
    | .ostore g o j cv' e v rv => fun s =>
        FRegs V pre dc x t s ∧ LInv V pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧ R12 V pre x g s ∧
        OBase V pre x g o s ∧ j < nrows o.k ∧ o.seen.testBit j = false ∧
        (drowVk o.k j = 1 ∨ drowVk o.k j = 2 ∨ drowVk o.k j = 5) ∧
        OMem x.L o.cv o.okvs (descSpell o.k j) cv' ∧ o.c < cv' ∧ At x.L cv' ∧
        parseValue (line (x.L.drop cv')) = some (v, line (x.L.drop e)) ∧ cv' < e ∧ e ≤ x.L.length ∧
        0x0A#8 ∉ x.L.take e ∧ rvOf (drowVk o.k j) v = some rv ∧ (∀ n, rv = .nat n → n < 2 ^ 64) ∧
        s.regs.rax.toBitVec = rvWord rv ∧ s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 e ∧
        g.s16 = PgTables.descAddr + BitVec.ofNat 64 (kdesc o.k + 16 + 32 * j) ∧
        s.regs.r13.toBitVec = BitVec.ofNat 64 (o.seen ||| 2 ^ j)
    | .oafter g o => fun s =>
        FRegs V pre dc x t s ∧ LInv V pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧ R12 V pre x g s ∧
        OBase V pre x g o s ∧ s.regs.r13.toBitVec = BitVec.ofNat 64 o.seen ∧
        OContA x.L o.cv o.okvs o.c ∧ s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 o.c
    | .oend g o c2 => fun s =>
        FRegs V pre dc x t s ∧ LInv V pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧ R12 V pre x g s ∧
        OBase V pre x g o s ∧ s.regs.r13.toBitVec = BitVec.ofNat 64 o.seen ∧ OContA x.L o.cv o.okvs o.c ∧
        skipWs (line (x.L.drop o.c)) = line (x.L.drop c2) ∧ o.c ≤ c2 ∧ c2 < x.L.length ∧
        0x0A#8 ∉ x.L.take c2 ∧ s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 c2
    | .redo g str => fun s =>
        FRegs V pre dc x t s ∧ LInv V pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧ R12 V pre x g s ∧
        LContA x.L g.kvs g.c ∧ s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 g.c ∧
        s.regs.rsi.toBitVec = s.regs.r14.toBitVec + 1280#64 ∧
        (∃ cv v h, g.pl = .decl (.defn cv v h str) ∧ wn g.wi.lr 0 = 18 ∧ CVAt g.wi g.wi.lr cv ∧
          wn g.wi.lr 6 = v ∧ wn g.wi.lr 7 = hCode h ∧ wn g.wi.lr 8 = hHeight h) ∧
        ∃ sb rest, g.s24 = x.base + BitVec.ofNat 64 sb ∧ sb ≤ x.L.length ∧ 0x0A#8 ∉ x.L.take sb ∧
          parseStringRest (line (x.L.drop sb)) = some (str, rest)
    | .lend g c1 => fun s => LAll V pre dc x t g s ∧ LContA x.L g.kvs g.c ∧
        skipWs (line (x.L.drop g.c)) = line (x.L.drop c1) ∧ g.c ≤ c1 ∧ c1 < x.L.length ∧
        0x0A#8 ∉ x.L.take c1 ∧ s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 c1
    | .cls g => fun s => LAll V pre dc x t g s ∧ x.L[g.c]? = some 0x7D#8 ∧
        parseValue (skipWs (line x.L)) = some (.obj g.kvs, line (x.L.drop (g.c + 1))) ∧
        wn g.wi.lr 0 ≠ 0 ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 (clsOf (wn g.wi.lr 0)) ∧
        s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 g.c
    | .hdr g => fun s => LAll V pre dc x t g s ∧ LDone V pre x g ∧ wn g.wi.lr 0 = 23
    | .expr g => fun s => LAll V pre dc x t g s ∧ LDone V pre x g ∧ wn g.wi.lr 0 < 17 ∧ x.first = false ∧
        s.regs.rsi.toBitVec = s.regs.r14.toBitVec + 1280#64 ∧
        s.regs.rax.toBitVec = wd g.wi.lr 0
    | .acall kc g => fun s => LAll V pre dc x t g s ∧ LDone V pre x g ∧ wn g.wi.lr 0 = kc ∧ kc < 16 ∧ x.first = false ∧
        s.regs.rdi.toBitVec = wd g.wi.lr 1 ∧ s.regs.rsi.toBitVec = wd g.wi.lr 2 ∧
        s.regs.rdx.toBitVec = wd g.wi.lr 3 ∧ s.regs.rcx.toBitVec = wd g.wi.lr 4 ∧
        s.regs.r8.toBitVec = wd g.wi.lr 5 ∧ s.regs.r9.toBitVec = wd g.wi.lr 6
    | .aind g => fun s => LAll V pre dc x t g s ∧ LDone V pre x g ∧ wn g.wi.lr 0 = 22 ∧ x.first = false ∧
        s.regs.rdi.toBitVec = s.regs.r14.toBitVec + 1280#64
    | .ret q p' nx _ => fun s => FRegs V pre dc x t s ∧ nx = x.base + BitVec.ofNat 64 ((line x.L).length + 1) ∧
        stepOf room x.first x.p (line x.L) = .ok p' ∧ POK V (W pre) p' q ∧
        PAcc V (W pre) t.regs.r15.toBitVec t.regs.r14.toBitVec q ∧ Grow x.q.img q.img ∧ LKeep x.q.wi q.wi
  mem
    | .entry => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dc + 80)) (dc + 80) ∗
        ((pgLineC V (W pre) room).pre x t.noMem ∗ R))
    | .member g | .payload g .. | .ind g .. | .nat g .. | .pair g .. | .qnat g .. | .strv g .. | .obj g ..
    | .qdig g .. | .rdx g | .after g | .omem g _ | .oval _ g .. | .ohobj g .. | .ostore g .. | .oafter g _
    | .oend g .. | .redo g _ | .lend g _ | .cls g | .hdr g | .expr g | .acall _ g | .aind g =>
        fun s => Satisfies (FMem V pre dc x R ra t (qw V pre x g.wi) g.s16 g.s24 s.regs.rsp.toBitVec)
    | .ret q _ nx s24 => fun s => Satisfies (FMem V pre dc x R ra t q nx s24 s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => pm V pre x 0 (2 * K V pre x)
    | .member g => fun _ => pm V pre x g.c 60
    | .payload _ _ cv => fun _ => pm V pre x cv 58
    | .ind _ _ cv | .nat _ _ cv | .pair _ _ cv | .qnat _ _ cv | .strv _ _ cv | .obj _ _ cv =>
        fun _ => pm V pre x cv 56
    | .qdig _ _ _ str e i => fun _ => pm V pre x e (32 + (str.utf8ByteSize - i))
    | .rdx g => fun _ => pm V pre x g.c 30
    | .after g => fun _ => pm V pre x g.c 28
    | .omem _ o => fun _ => pm V pre x o.c 50
    | .oval _ _ _ _ cv' => fun _ => pm V pre x cv' 48
    | .ohobj _ _ _ cv' => fun _ => pm V pre x cv' 47
    | .ostore _ _ _ _ e _ _ => fun _ => pm V pre x e 46
    | .oafter _ o => fun _ => pm V pre x o.c 44
    | .oend _ _ c2 => fun _ => pm V pre x c2 42
    | .redo g _ => fun _ => pm V pre x g.c 40
    | .lend _ c1 => fun _ => pm V pre x c1 26
    | .cls g => fun _ => pm V pre x g.c 24
    | .expr _ => fun _ => 20
    | .hdr _ | .acall .. | .aind _ => fun _ => 15
    | .ret .. => fun _ => 5

end ConLecheX86.Prove.F1.PgLine
