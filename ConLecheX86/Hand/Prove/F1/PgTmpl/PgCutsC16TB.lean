import ConLecheX86.Hand.Prove.F1.PgTmpl.PgCutsC16B
import ConLecheX86.F2.Prove.F10.PartTwinC
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.FrViewC16
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.F1.PgTmplCode

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open_if_ns ConLecheX86.Prove.F1.Lines
open ConLecheX86.F2.Prove.F1.PsView
open_if_ns ConLecheX86.Prove.F1.PgView
open ConLeche
open ConLeche.Frontend hiding Field Field.of Field.check appFields axiomFields binderFields closeLine constFields cvFields decodeApp decodeAxiom decodeConst decodeDef decodeForall decodeIndCtor decodeIndRec decodeIndType decodeInductive decodeLam decodeLet decodeLine decodeLineMember decodeLineMembers decodeList decodeNumName decodeObject decodeOpaque decodeProj decodeQuot decodeRule decodeStrName decodeThm defFields indCtorFields indFields indRecFields indTypeFields letFields lineRecord_eq_some_iff numNameFields opaqueFields projFields quotFields ruleFields strNameFields thmFields
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs parseText)
open ConLecheX86.Prove.F1 (line bytesU)
open ConLecheX86.Prove.F1.PgLine hiding W qw K pm FRegs FMem LInv R12 LAll PayPre OBase OVal LDone Cut cuts

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC LKeepCB.toC lineFcB lineFcB_ro lineFcB_cells lineFcB_ok lineFcB_acc lineFcB_keep)  
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable (V : Tables2) (cap : Nat) (pre : Array DeclH) [XHost]

/-- **The cut table of `pg_line`** under the contract `pgLineRT`, for the view's records before the stream `pre`, the room, the
callees' grant `dc`, the ghost `x`, the caller's frame `R`, the return address `ra` and the entry state `t`. `ret` is the
return of a call that applied its line, `retR` that of a call that only read it. -/
def cutsT (room : Room) (dc : Nat) (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut V cap pre) where
  lab
    | .entry => "pg_line"
    | .member .. => "pg_line__member"
    | .payload .. => "pg_line__payload"
    | .ind .. => "pg_line__ind"
    | .nat .. => "pg_line__nat"
    | .pair .. => "pg_line__pair"
    | .qnat .. => "pg_line__qnat"
    | .strv .. => "pg_line__strv"
    | .bytev .. => "pg_line__bytev"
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
    | .bits .. => "pg_line__bits"
    | .hdr .. => "pg_line__hdr"
    | .expr .. => "pg_line__expr"
    | .acall kc .. => aLab kc
    | .abyte .. => "pg_line__a_byteval"
    | .aind .. => "pg_line__aind"
    | .ret .. => "pg_line__ret"
    | .retR .. => "pg_line__ret"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (pgLineRT V cap pre room).args x s ∧
        (pgLineRT V cap pre room).acc x s ∧ StackAt (dc + 80) s.regs.rsp.toBitVec ∧ dc + 88 < 2 ^ 64
    | .member g => fun s => LAll V cap pre dc x t g s ∧ LCont x.L g.kvs g.c ∧
        s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 g.c
    | .payload g r cvF2 => fun s => LAll V cap pre dc x t g s ∧ r < 27 ∧ keyAct r ≠ 1 ∧
        LMem x.L g.kvs (keySpell r) cvF2 ∧ g.c < cvF2 ∧ At x.L cvF2 ∧
        s.regs.rax.toBitVec = BitVec.ofNat 64 (keyAct r) ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 (keyCode r) ∧
        s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 cvF2 ∧
        s.regs.rbp.toBitVec = PgTables.keysAddr + BitVec.ofNat 64 (32 * r)
    | .ind g r cvF2 => fun s => PayPre V cap pre dc x t g r cvF2 s ∧ keyAct r = 7
    | .nat g r cvF2 => fun s => PayPre V cap pre dc x t g r cvF2 s ∧ keyAct r = 2
    | .pair g r cvF2 => fun s => PayPre V cap pre dc x t g r cvF2 s ∧ keyAct r = 3
    | .qnat g r cvF2 => fun s => PayPre V cap pre dc x t g r cvF2 s ∧ keyAct r = 5
    | .strv g r cvF2 => fun s => PayPre V cap pre dc x t g r cvF2 s ∧ keyAct r = 6
    | .bytev g r cvF2 => fun s => PayPre V cap pre dc x t g r cvF2 s ∧ keyAct r = 9
    | .obj g r cvF2 => fun s => PayPre V cap pre dc x t g r cvF2 s ∧ keyAct r = 4
    | .qdig g r cvF2 str e i => fun s =>
        FRegs V cap pre dc x t s ∧ LInv V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧ R12 V cap pre x g s ∧
        g.pl = .absent ∧ r < 27 ∧ keyAct r = 5 ∧ LMem x.L g.kvs (keySpell r) cvF2 ∧ g.c < cvF2 ∧ At x.L cvF2 ∧
        ConLecheX86.Prove.F1.wn g.wi.lr 0 = 15 ∧ ConLecheX86.Prove.F1.wn g.wi.lr 3 = str.utf8ByteSize ∧ StrAt x.base x.L g.wi (wd g.wi.lr 2) str ∧
        (∀ j, 4 ≤ j → j < 12 → wd g.wi.lr j = 0#64) ∧
        parseValue (line (x.L.drop cvF2)) = some (.str str, line (x.L.drop e)) ∧ cvF2 < e ∧ e ≤ x.L.length ∧
        0x0A#8 ∉ x.L.take e ∧ i < str.utf8ByteSize ∧
        (∀ b ∈ str.toUTF8.toList.take i, 0x30 ≤ b ∧ b ≤ 0x39) ∧
        s.regs.rcx.toBitVec = wd g.wi.lr 2 + BitVec.ofNat 64 i ∧
        s.regs.rax.toBitVec = BitVec.ofNat 64 (str.utf8ByteSize - i) ∧
        s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 e
    | .rdx g => fun s => LAll V cap pre dc x t g s ∧ LContA x.L g.kvs g.c ∧
        s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 g.c
    | .after g => fun s => LAll V cap pre dc x t g s ∧ LContA x.L g.kvs g.c ∧
        s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 g.c
    | .omem g o => fun s =>
        FRegs V cap pre dc x t s ∧ LInv V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧ R12 V cap pre x g s ∧
        OBase V cap pre x g o s ∧ s.regs.r13.toBitVec = BitVec.ofNat 64 o.seen ∧
        OCont x.L o.cv o.okvs o.c ∧ s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 o.c
    | .oval vk g o j cv' => fun s =>
        FRegs V cap pre dc x t s ∧ LInv V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧ R12 V cap pre x g s ∧
        OBase V cap pre x g o s ∧ OVal V cap pre x g o j cv' s ∧ drowVk o.k j = vk ∧ 1 ≤ vk ∧ vk ≤ 6 ∧
        s.regs.r13.toBitVec = BitVec.ofNat 64 (o.seen ||| 2 ^ j)
    | .ohobj g o j cv' => fun s =>
        FRegs V cap pre dc x t s ∧ LInv V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧ R12 V cap pre x g s ∧
        OBase V cap pre x g o s ∧ OVal V cap pre x g o j cv' s ∧ drowVk o.k j = 6 ∧
        s.regs.r13.toBitVec = BitVec.ofNat 64 (o.seen ||| 2 ^ j)
    | .ostore g o j cv' e v rv => fun s =>
        FRegs V cap pre dc x t s ∧ LInv V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧ R12 V cap pre x g s ∧
        OBase V cap pre x g o s ∧ j < nrows o.k ∧ o.seen.testBit j = false ∧
        (drowVk o.k j = 1 ∨ drowVk o.k j = 2 ∨ drowVk o.k j = 5) ∧
        OMem x.L o.cv o.okvs (descSpell o.k j) cv' ∧ o.c < cv' ∧ At x.L cv' ∧
        parseValue (line (x.L.drop cv')) = some (v, line (x.L.drop e)) ∧ cv' < e ∧ e ≤ x.L.length ∧
        0x0A#8 ∉ x.L.take e ∧ rvOf (drowVk o.k j) v = some rv ∧ (∀ n, rv = .nat n → n < 2 ^ 64) ∧
        s.regs.rax.toBitVec = rvWord rv ∧ s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 e ∧
        g.s16 = PgTables.descAddr + BitVec.ofNat 64 (kdesc o.k + 16 + 32 * j) ∧
        s.regs.r13.toBitVec = BitVec.ofNat 64 (o.seen ||| 2 ^ j)
    | .oafter g o => fun s =>
        FRegs V cap pre dc x t s ∧ LInv V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧ R12 V cap pre x g s ∧
        OBase V cap pre x g o s ∧ s.regs.r13.toBitVec = BitVec.ofNat 64 o.seen ∧
        OContA x.L o.cv o.okvs o.c ∧ s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 o.c
    | .oend g o c22 => fun s =>
        FRegs V cap pre dc x t s ∧ LInv V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧ R12 V cap pre x g s ∧
        OBase V cap pre x g o s ∧ s.regs.r13.toBitVec = BitVec.ofNat 64 o.seen ∧ OContA x.L o.cv o.okvs o.c ∧
        skipWs (line (x.L.drop o.c)) = line (x.L.drop c22) ∧ o.c ≤ c22 ∧ c22 < x.L.length ∧
        0x0A#8 ∉ x.L.take c22 ∧ s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 c22
    | .redo g str => fun s =>
        FRegs V cap pre dc x t s ∧ LInv V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g ∧ R12 V cap pre x g s ∧
        LContA x.L g.kvs g.c ∧ s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 g.c ∧
        s.regs.rsi.toBitVec = s.regs.r14.toBitVec + 1280#64 ∧
        (∃ cvF2 v h, g.pl = .decl (.defn cvF2 v h str) ∧ ConLecheX86.Prove.F1.wn g.wi.lr 0 = 18 ∧ CVAt g.wi g.wi.lr cvF2 ∧
          ConLecheX86.Prove.F1.wn g.wi.lr 6 = v ∧ ConLecheX86.Prove.F1.wn g.wi.lr 7 = hCode h ∧ ConLecheX86.Prove.F1.wn g.wi.lr 8 = hHeight h) ∧
        ∃ sb rest, g.s24 = x.base + BitVec.ofNat 64 sb ∧ sb ≤ x.L.length ∧ 0x0A#8 ∉ x.L.take sb ∧
          parseStringRest (line (x.L.drop sb)) = some (str, rest)
    | .lend g c12 => fun s => LAll V cap pre dc x t g s ∧ LContA x.L g.kvs g.c ∧
        skipWs (line (x.L.drop g.c)) = line (x.L.drop c12) ∧ g.c ≤ c12 ∧ c12 < x.L.length ∧
        0x0A#8 ∉ x.L.take c12 ∧ s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 c12
    | .cls g => fun s => LAll V cap pre dc x t g s ∧ x.L[g.c]? = some 0x7D#8 ∧
        parseValue (skipWs (line x.L)) = some (.obj g.kvs, line (x.L.drop (g.c + 1))) ∧
        ConLecheX86.Prove.F1.wn g.wi.lr 0 ≠ 0 ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 (clsOf (ConLecheX86.Prove.F1.wn g.wi.lr 0)) ∧
        s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 g.c
    | .bits g => fun s => LAll V cap pre dc x t g s ∧ LDone V cap pre x g ∧ plCode g.pl ≠ 23 ∧ x.fl ≠ 0
    | .hdr g => fun s => LAll V cap pre dc x t g s ∧ LDone V cap pre x g ∧ ConLecheX86.Prove.F1.wn g.wi.lr 0 = 23
    | .expr g => fun s => LAll V cap pre dc x t g s ∧ LDone V cap pre x g ∧ (ConLecheX86.Prove.F1.wn g.wi.lr 0 < 17 ∨ ConLecheX86.Prove.F1.wn g.wi.lr 0 = 24) ∧ x.fl = 0 ∧
        s.regs.rsi.toBitVec = s.regs.r14.toBitVec + 1280#64 ∧
        s.regs.rax.toBitVec = wd g.wi.lr 0
    | .acall kc g => fun s => LAll V cap pre dc x t g s ∧ LDone V cap pre x g ∧ ConLecheX86.Prove.F1.wn g.wi.lr 0 = kc ∧ kc < 16 ∧ x.fl = 0 ∧
        s.regs.rdi.toBitVec = wd g.wi.lr 1 ∧ s.regs.rsi.toBitVec = wd g.wi.lr 2 ∧
        s.regs.rdx.toBitVec = wd g.wi.lr 3 ∧ s.regs.rcx.toBitVec = wd g.wi.lr 4 ∧
        s.regs.r8.toBitVec = wd g.wi.lr 5 ∧ s.regs.r9.toBitVec = wd g.wi.lr 6
    | .abyte g => fun s => LAll V cap pre dc x t g s ∧ LDone V cap pre x g ∧ ConLecheX86.Prove.F1.wn g.wi.lr 0 = 24 ∧ x.fl = 0 ∧
        s.regs.rdi.toBitVec = wd g.wi.lr 1 ∧ s.regs.rsi.toBitVec = wd g.wi.lr 2 ∧
        s.regs.rdx.toBitVec = wd g.wi.lr 3
    | .aind g => fun s => LAll V cap pre dc x t g s ∧ LDone V cap pre x g ∧ ConLecheX86.Prove.F1.wn g.wi.lr 0 = 22 ∧ x.fl = 0 ∧
        s.regs.rdi.toBitVec = s.regs.r14.toBitVec + 1280#64
    | .ret q p' nx _ => fun s => FRegs V cap pre dc x t s ∧ nx = x.base + BitVec.ofNat 64 ((line x.L).length + 1) ∧
        StepR room x p' ∧ POK V (W cap pre) p' q ∧
        PAcc V (W cap pre) t.regs.r15.toBitVec t.regs.r14.toBitVec q ∧ Grow2 x.q.img q.img ∧ LKeepCB x.q.wi q.wi ∧
        ConLecheX86.Prove.Twin.IdKeep x.q.ids q.ids
    | .retR g => fun s => FRegs V cap pre dc x t s ∧ g.s16 = x.base + BitVec.ofNat 64 ((line x.L).length + 1) ∧
        x.ro = true ∧ ReadR V cap pre x t.regs.r15.toBitVec t.regs.r14.toBitVec g.wi g.pl g.idx
  mem
    | .entry => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dc + 80)) (dc + 80) ∗
        ((pgLineRT V cap pre room).pre x t.noMem ∗ R))
    | .member g | .payload g .. | .ind g .. | .nat g .. | .pair g .. | .qnat g .. | .strv g .. | .bytev g .. | .obj g ..
    | .qdig g .. | .rdx g | .after g | .omem g _ | .oval _ g .. | .ohobj g .. | .ostore g .. | .oafter g _
    | .oend g .. | .redo g _ | .lend g _ | .cls g | .bits g | .hdr g | .retR g | .expr g | .acall _ g | .abyte g | .aind g =>
        fun s => Satisfies (FMem V cap pre dc x R ra t (qw V cap pre x g.wi) g.s16 g.s24 s.regs.rsp.toBitVec)
    | .ret q _ nx s24 => fun s => Satisfies (FMem V cap pre dc x R ra t q nx s24 s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => pm V cap pre x 0 (2 * K V cap pre x)
    | .member g => fun _ => pm V cap pre x g.c 60
    | .payload _ _ cvF2 => fun _ => pm V cap pre x cvF2 58
    | .ind _ _ cvF2 | .nat _ _ cvF2 | .pair _ _ cvF2 | .qnat _ _ cvF2 | .strv _ _ cvF2 | .bytev _ _ cvF2 | .obj _ _ cvF2 =>
        fun _ => pm V cap pre x cvF2 56
    | .qdig _ _ _ str e i => fun _ => pm V cap pre x e (32 + (str.utf8ByteSize - i))
    | .rdx g => fun _ => pm V cap pre x g.c 30
    | .after g => fun _ => pm V cap pre x g.c 28
    | .omem _ o => fun _ => pm V cap pre x o.c 50
    | .oval _ _ _ _ cv' => fun _ => pm V cap pre x cv' 48
    | .ohobj _ _ _ cv' => fun _ => pm V cap pre x cv' 47
    | .ostore _ _ _ _ e _ _ => fun _ => pm V cap pre x e 46
    | .oafter _ o => fun _ => pm V cap pre x o.c 44
    | .oend _ _ c22 => fun _ => pm V cap pre x c22 42
    | .redo g _ => fun _ => pm V cap pre x g.c 40
    | .lend _ c12 => fun _ => pm V cap pre x c12 26
    | .cls g => fun _ => pm V cap pre x g.c 24
    | .expr _ => fun _ => 20
    | .bits _ | .hdr _ | .acall .. | .abyte _ | .aind _ => fun _ => 15
    | .ret .. | .retR _ => fun _ => 5

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
