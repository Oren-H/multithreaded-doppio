import ConLecheX86.F2.Prove.F9.Lp

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F9.Lp (LpKind LpSpec PsOK names lpKind)
open ConLecheX86.F2.Prove.F9.Lp (LArgs LpCells)

namespace ConLecheX86.Hand.F2.Prove.Kept.LpMark

/-- **No stamp of the number `gen` in the kind.** -/
def Fresh (gen : BitVec 32) (aws : List (BitVec 64)) : Prop := ∀ i, i < kSlots → wGen aws (kslot lpKind i) ≠ gen

/-- It is what a memo says that holds for every meaning (a new number, or every number wiped). -/
theorem fresh_of_memo {gen : BitVec 32} {aws : List (BitVec 64)} (h : ∀ P, MemoOK P lpKind gen aws) : Fresh gen aws := fun i hi hg => h (fun _ _ => False) i hi hg

/-- The facts of a call: `lp_go`'s, with a fresh number in the place of its memo, and a term with a level name. -/
def MkArgs (ans : Handle → Option Bool) (x : LArgs) (t : MachineData) : Prop :=
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rbx.toBitVec = x.A + 6291456#64 ∧ t.regs.r12.toBitVec = x.ps ∧ t.regs.rdi.toBitVec.toNat = x.h ∧
  x.st.WF2 ∧ ArenaOK2 x.st x.us ∧ (∃ v, x.st.node? x.h = some v ∧ LpKind v) ∧ x.st.hasLP x.h = true ∧ PsOK x.pv ∧ LpSpec x.st (names x.pv) ans ∧
  x.aws.length = aWords ∧ Fresh x.gen x.aws ∧ StampsLe x.gen x.aws ∧ x.lo.toNat + 32 ≤ x.lim.toNat ∧ x.A.toNat + 8 * aWords ≤ 2 ^ 64

/-- What the table is behind the walk. -/
def AreaOK (x : LArgs) (aws' : List (BitVec 64)) : Prop :=
  aws'.length = aWords ∧ StampsLe x.gen aws' ∧ ∀ k, k < 16 → k ≠ lpKind → LiveFrom k x.gen x.aws x.gen aws'

/-- The answer: 1 is a yes; 0 says nothing. -/
def MkAns (ans : Handle → Option Bool) (h : Handle) (r : Reg64s) : Prop := (r.rax.toBitVec = 1#64 ∧ ans h = some true) ∨ r.rax.toBitVec = 0#64

variable [XHost]

/-- **The contract of `lp_mark`.** -/
def lpMarkC (ans : Handle → Option Bool) : Contract LArgs where
  pre x t := LpCells x x.aws t.regs.rsp.toBitVec
  args x t := MkArgs ans x t
  post x t _ := ∃∗ aws' : List (BitVec 64), ⌜AreaOK x aws'⌝ ∗ LpCells x aws' t.regs.rsp.toBitVec
  res x _ s := MkAns ans x.h s.regs
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted"
  acc x t := RdOK x.B (4 * x.us.length) ∧ RdOK x.ps (4 * x.pv.length) ∧ RdOK (x.S + 56#64) 8 ∧ RdOK (x.S + 532#64) 4 ∧ WrOK x.A (8 * aWords) ∧ StackArea x.lo t.regs.rsp.toBitVec

end ConLecheX86.Hand.F2.Prove.Kept.LpMark
