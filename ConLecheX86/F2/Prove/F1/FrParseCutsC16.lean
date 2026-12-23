import ConLecheX86.F2.Prove.F1.FrViewC16
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F1.FrParseCutsC16

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open_if_ns ConLecheX86.Prove.F1.Lines
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.FrViewC16

namespace ConLecheX86.F2.Prove.F1.FrParseC16
open_if_ns ConLecheX86.Prove.F1.FrParseC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.FrParseC16

variable {V : Tables2} {W : RestView}

/-! ## The code -/

theorem code_eq_text : ConLecheX86.Text.F2.fn.fr_parse = ConLecheX86.Prove.F1.FrParseC16.code := by rfl

/-! ## The split of a stream -/

/-! ## The cut table -/

/-- The cut states of `fr_parse`. -/
inductive Cut (V : Tables2) (W : RestView) where
  | entry
  | scan (a : Nat)
  | split (qo : Nat)
  | ctest (qo i : Nat) (T : List (BitVec 8))
  | lf (qo : Nat) (T : List (BitVec 8))
  | done (p' : PState) (q' : PImg V W)

variable [XHost]

/-- The registers and facts at every cut after the prologue's test (`n > 0`), for the entry state `t`: the frame
(`rsp` 40 below the entry's; r14, r15, DF, the machine constants kept), `rbx` = p, `rbp` = p + n, the arguments' and
access facts, the stack room for the calls. -/
def FrRegs (dc : Nat) (x : FrArgs V W) (t : MachineData) (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  s.regs.rbx.toBitVec = x.base ∧ s.regs.rbp.toBitVec = x.base + BitVec.ofNat 64 x.B.length ∧
  0 < x.B.length ∧ x.B.length < 2 ^ 64 ∧ POK V W x.p x.q ∧
  RdOK x.base x.B.length ∧ RdOK (t.regs.r14.toBitVec + 744#64) 8 ∧ RdOK (t.regs.r14.toBitVec + 2168#64) 8 ∧
  RdOK x.tb x.pb ∧ WrOK x.tb x.pb ∧
  RdOK PfNat.nilAddr 16 ∧ PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q ∧
  StackAt (dc + 48) t.regs.rsp.toBitVec ∧ dc + 56 < 2 ^ 64

/-- The memory at every cut after the prologue, relative to the cut's `rsp` `r`: the return cell, the four saved
words, the 8 bytes of padding, the call's return slot and the callee's grant `dc`, the stream's lend, the words
`S_TAIL_BASE` and `S_PBUF_BYTES`, TAIL as `TL`, the 16 nil bytes, the text's read-only data, the parse state's cells (image `q`), the
caller's frame `R`. -/
def FrMem (dc : Nat) (x : FrArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (TL : SepProp) (q : PImg V W)
    (r : BitVec 64) : SepProp :=
  ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
  ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
  ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion r 8 ∗ memRegion (r - 8#64) 8 ∗
  memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc ∗
  (((x.base ↦ᵣ x.B) ∗ ((t.regs.r14.toBitVec + 744#64) ↦₆₄ x.tb) ∗
    ((t.regs.r14.toBitVec + 2168#64) ↦₆₄ BitVec.ofNat 64 x.pb) ∗ TL ∗ (PfNat.nilAddr ↦ᵣ ConLecheX86.Prove.F1.PsView.nilBytes) ∗ W.ro ∗
    PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec q) ∗ R)

end ConLecheX86.F2.Prove.F1.FrParseC16
