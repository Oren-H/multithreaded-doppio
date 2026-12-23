import ConLecheX86.Hand.Prove.F1.PgTmplDefsB
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR8C16B
import ConLecheX86.Hand.Prove.F1.PgTmpl.PgR3C16TB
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
open_if_ns ConLecheX86.F2.Prove.F1.PgLine

namespace ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC LKeepCB.toC lineFcB lineFcB_ro lineFcB_cells lineFcB_ok lineFcB_acc lineFcB_keep)
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LImg LKeepC)

/-! ## The calls -/

/-- `pa_nstr`'s call and the jump to `pg_line__ret`. -/
def cNStr : Program := ⸨prog|
  callq pa_nstr
  jmp pg_line__ret⸩

/-- `pa_nnum`'s call and the jump to `pg_line__ret`. -/
def cNNum : Program := ⸨prog|
  callq pa_nnum
  jmp pg_line__ret⸩

/-- `pa_const`'s call and the jump to `pg_line__ret`. -/
def cConst : Program := ⸨prog|
  callq pa_const
  jmp pg_line__ret⸩

/-- The byte the tail's `cmpb $10` compared, at `c1 + 1`, is the LF. -/
theorem lf_of_cmp {L : List (BitVec 8)} {a o c1 : Nat} (ho : a + o = c1 + 1) (hn : c1 + 1 < L.length)
    (hc : wordOfBytes .W8 (List.take 1 (List.drop o (L.drop a))) = 10#8) : L[c1 + 1] = 0x0A#8 := by
  have h1 := byte_eq_r3 (L := L.drop a) (o := o) (by simp only [List.length_drop]; omega) hc
  rw [List.getElem?_drop, ho, List.getElem?_eq_getElem hn] at h1
  exact Option.some.inj h1

/-- `lf_of_cmp` on the whole line. -/
theorem lf_of_cmp0 {L : List (BitVec 8)} {o c1 : Nat} (ho : o = c1 + 1) (hn : c1 + 1 < L.length)
    (hc : wordOfBytes .W8 (List.take 1 (List.drop o L)) = 10#8) : L[c1 + 1] = 0x0A#8 := by
  subst ho
  have h1 := byte_eq_r3 (L := L) (o := c1 + 1) hn hc
  rw [List.getElem?_eq_getElem hn] at h1
  exact Option.some.inj h1

variable (V : Tables2) (cap : Nat) (pre : Array DeclH) [XHost]

/-! ## The precondition of the call -/

/-- Before an applier call of three arguments: the line state `g` stands, the line is done, LREC word 0 is the
kind `kc`, `first` false, rdi, rsi, rdx = LREC words 1, 2, 3. -/
def AcPre3 (dc : Nat) (x : RArgs V cap pre) (t : MachineData) (kc : Nat) (g : LS) (s : MachineData) : Prop :=
  LAll V cap pre dc x t g s ∧ LDone V cap pre x g ∧ ConLecheX86.Prove.F1.wn g.wi.lr 0 = kc ∧ kc < 16 ∧
    x.fl = 0 ∧ s.regs.rdi.toBitVec = wd g.wi.lr 1 ∧ s.regs.rsi.toBitVec = wd g.wi.lr 2 ∧
    s.regs.rdx.toBitVec = wd g.wi.lr 3

/-- `AcPre3`, and rcx = LREC word 4. -/
def AcPre4 (dc : Nat) (x : RArgs V cap pre) (t : MachineData) (kc : Nat) (g : LS) (s : MachineData) : Prop :=
  AcPre3 V cap pre dc x t kc g s ∧ s.regs.rcx.toBitVec = wd g.wi.lr 4

/-- The call `c` (with its jump) from every line state with `P` and the memory of the outer cut `acall` reaches
`T`. -/
def CallH (dc : Nat) (x : RArgs V cap pre) (R : SepProp) (ra : Int64) (t : MachineData)
    (P : LS → MachineData → Prop) (c : Program) (T : MachineState → Prop) : Prop :=
  ∀ (g : LS) (s : MachineData) (Q : MachineData → Prop), P g s →
    wpS c Q (fun a s' => Runs a s' T) s
      (Satisfies (FMem V cap pre dc x R ra t (qw V cap pre x g.wi) g.s16 g.s24 s.regs.rsp.toBitVec))

/-- A name for the state of a WP goal. -/
theorem wpS_at {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} (h : ∀ s', s' = s → wpS p Q E s' M) : wpS p Q E s M := h s rfl

/-! ## The line done -/

/-- The line's `}` at `c1` closes the line object after the members of `g`, and the line's LF follows it: the
line's record is `g`'s, and slot 16, `c1 + 2` bytes past the line's base, is the address of the next line's first
byte. -/
theorem done_tail {x : RArgs V cap pre} {g : LS} {c1 : Nat} (hka : LContA x.L g.kvs g.c)
    (hws : skipWs (line (x.L.drop g.c)) = line (x.L.drop c1)) (hb7 : x.L[c1]? = some 0x7D#8)
    (hno : 0x0A#8 ∉ x.L.take c1) (hn : c1 + 1 < x.L.length) (hlf : x.L[c1 + 1] = 0x0A#8)
    (hdec : decodeLineMembers g.kvs none .absent = .ok (g.idx, g.pl)) (hne : plCode g.pl ≠ 0)
    (hic : idxCode g.idx = clsOf (plCode g.pl)) {s16 : BitVec 64}
    (hs : s16 = x.base + BitVec.ofNat 64 (c1 + 2)) : LDone V cap pre x { g with s16 := s16 } := by
  have hpv := lend_close_r8 hka hws hb7
  have hno1 : 0x0A#8 ∉ x.L.take (c1 + 1) := nolf_succ_pj hno hb7 (by decide)
  have hlen : (line x.L).length = c1 + 1 := line_len_r8 hn hno1 hlf
  have hsk : skipWs (line (x.L.drop (c1 + 1))) = line (x.L.drop (c1 + 1)) := by
    rw [ConLecheX86.Prove.F1.line_of_lf hn hlf]; rfl
  have hrec := lineRecord_pj (text_r8 hpv hsk hn hlf) hdec hne hic
  exact ⟨hrec, by rw [hs, hlen], hne, hic⟩

end ConLecheX86.F2.Prove.F1.PgLineC16BTmpl
