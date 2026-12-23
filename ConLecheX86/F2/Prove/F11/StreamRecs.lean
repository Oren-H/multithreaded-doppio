import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86Text.F2
import ConLecheX86.M4b.GenRec
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.StreamRecs

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.StreamRecs
open_if_ns ConLecheX86.Prove.F11.StreamRecs
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.StreamRecs

open_if_ns ConLecheX86.F2.Prove.F11

def b12 : Program := ⸨prog|
ib_class_stream_recs__loop:
  testq %rbp, %rbp
  je ib_class_stream_recs__done
  movl 0(%rbx), %edi
  movq 24(%rbx), %rsi
  movl 4(%rbx), %edx
  xorl %ecx, %ecx
  callq check_constant_val
  addq $48, %rbx
  subq $1, %rbp
  jmp ib_class_stream_recs__loop⸩

def code : Program := ConLecheX86.Prove.F11.StreamRecs.b0 ++ b12 ++ ConLecheX86.Prove.F11.StreamRecs.b2

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_class_stream_recs := by rfl

/-! ## The RS entries' common data -/

/-! ## The contract -/

variable [XHost]

variable (T : TierI)

/-- **The contract of `ib_class_stream_recs`**: M4b's `classStreamRecs mode fe p.recs` at the tier's context. -/
def srC (mode : ConLeche.CheckMode) (nc : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.StreamRecs.SRA) :=
  ibC T (ConLecheX86.Prove.F11.StreamRecs.srSig nc) (fun x fe => @classStreamRecs RState T.I mode fe x.p.recs)

/-! ## The model, one recursor at a time -/

/-! ## The cuts -/

/-- The ghost of the loop head after `i` recursors: the model state, the image, the fuel word, the room's top. -/
structure G where
  i : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64

inductive Cut (T : TierI) | entry | loop (g : G T)

/-- The facts of the loop head (registers and ghost) after `g.i` recursors. -/
def LoopRegs (mode : ConLeche.CheckMode) (nc : Nat) (a : IArgs T ConLecheX86.Prove.F11.StreamRecs.SRA) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧
    s.regs.rbx.toBitVec = shRecs a.a.hdr + BitVec.ofNat 64 (48 * g.i) ∧
    s.regs.rbp.toBitVec.toNat = a.a.p.recs.length - g.i ∧ g.i ≤ a.a.p.recs.length ∧
    s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (srC T mode nc).args a s0 ∧ (srC T mode nc).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    ConLecheX86.Prove.F11.StreamRecs.Done T.I mode a.fe a.a.p.recs a.σ g.i g.σ ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    a.rt.toNat ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl

end ConLecheX86.F2.Prove.F11.StreamRecs
