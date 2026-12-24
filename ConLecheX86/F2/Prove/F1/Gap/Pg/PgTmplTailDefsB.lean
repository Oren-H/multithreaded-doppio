import ConLecheX86.Hand.Prove.F1.PgTmplTailDefsB
import ConLecheX86.F2.Prove.F1.Gap.PgCuts
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgTmplDefsB
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgR8C16B
import ConLecheX86.F2.Prove.F1.Gap.Pg.PgR3BaseB
import ConLecheX86.F2.Prove.F1.Gap.DecStep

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
open_if_ns ConLecheX86.F2.Prove.F1.PgLine

namespace ConLecheX86.F2.Prove.F1.Gap.PgL
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl ConLecheX86.Hand.Prove.F1.PgTmplCode
open_if_ns ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open ConLecheX86.Model.Renum (RenMap renLine)
open ConLecheX86.F2.Prove.F10.FrMainC16.TwinB (BaseKeep LKeepCB LKeepCB.refl LKeepCB.trans LKeepCB.transC lineFcB lineFcB_ro)
open ConLecheX86.F2.Prove.F1.PgLineC16BTmpl.Twin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PgLineC16
open ConLecheX86.Prove.F1.PgView (LImg LKeepC)
variable (V : Tables2) (cap : Nat) (pre : Array DeclH) [XHost]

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

/-- The line's `}` at `c1` closes the line object after the members of `g`, and the line's LF follows it: the
line's record is `g`'s, and slot 16, `c1 + 2` bytes past the line's base, is the address of the next line's first
byte. -/
theorem done_tail {x : RArgs V cap pre} {g : LS} {c1 : Nat} (hka : LContA x.L g.kvs g.c)
    (hws : skipWs (line (x.L.drop g.c)) = line (x.L.drop c1)) (hb7 : x.L[c1]? = some 0x7D#8)
    (hno : 0x0A#8 ∉ x.L.take c1) (hn : c1 + 1 < x.L.length) (hlf : x.L[c1 + 1] = 0x0A#8)
    (hdec : DecG g.wi.ids g.kvs g.idx g.pl) (hne : plCode g.pl ≠ 0)
    (hic : idxCode g.idx = clsOf (plCode g.pl)) {s16 : BitVec 64}
    (hs : s16 = x.base + BitVec.ofNat 64 (c1 + 2)) : LDone V cap pre x { g with s16 := s16 } := by
  have hpv := lend_close_r8 hka hws hb7
  have hno1 : 0x0A#8 ∉ x.L.take (c1 + 1) := nolf_succ_pj hno hb7 (by decide)
  have hlen : (line x.L).length = c1 + 1 := line_len_r8 hn hno1 hlf
  have hsk : skipWs (line (x.L.drop (c1 + 1))) = line (x.L.drop (c1 + 1)) := by
    rw [ConLecheX86.Prove.F1.line_of_lf hn hlf]; rfl
  have hrec := hdec.record (text_r8 hpv hsk hn hlf) hne hic
  exact ⟨hrec, by rw [hs, hlen], hne, hic⟩

end ConLecheX86.F2.Prove.F1.Gap.PgL
