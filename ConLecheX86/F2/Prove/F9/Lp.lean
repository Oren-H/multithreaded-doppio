import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.F9.LpSpec
import ConLecheX86.Prove.F9.LpOut
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F9.Lp (andA LpKind allA stepA LpSpec PsOK names lpKind LpP)

namespace ConLecheX86.F2.Prove.F9.Lp

open_if_ns ConLecheX86.Prove.F9.Lp
structure LArgs where
  S : BitVec 64
  B : BitVec 64
  st : Store
  us : List (BitVec 32)
  ps : BitVec 64
  pv : List (BitVec 32)
  A : BitVec 64
  aws : List (BitVec 64)
  gen : BitVec 32
  lo : BitVec 64
  lim : BitVec 64
  h : Handle

def LpCells (x : LArgs) (aws : List (BitVec 64)) (rsp : BitVec 64) : SepProp :=
  (X86WP.Heap.pointsToWords32 x.B x.us) ∗ ConLecheX86.Prove.F9.pointsToWords32RO x.ps x.pv ∗
    ((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 532#64) ↦₃₂ x.gen) ∗ (x.A ↦₆₄* aws) ∗
    memRegion x.lo (rsp.toNat - x.lo.toNat)

def BaseArgs (ans : Handle → Option Bool) (x : LArgs) (t : MachineData) : Prop :=
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧
  t.regs.rbx.toBitVec = x.A + 6291456#64 ∧ t.regs.r12.toBitVec = x.ps ∧
  t.regs.rdi.toBitVec.toNat = x.h ∧
  x.st.WF2 ∧ ArenaOK2 x.st x.us ∧ (∃ v, x.st.node? x.h = some v ∧ LpKind v) ∧
  PsOK x.pv ∧ LpSpec x.st (names x.pv) ans ∧
  x.aws.length = aWords ∧ MemoOK (LpP ans) lpKind x.gen x.aws ∧ StampsLe x.gen x.aws ∧
  x.lo.toNat + 32 ≤ x.lim.toNat ∧ x.A.toNat + 8 * aWords ≤ 2 ^ 64

/-- **What the walk answers**: the node's answer; or nothing is said: the count in `r10` was used up or the stack's limit was reached, and both `r10` and `rax` are 0. -/
def LpAns (ans : Handle → Option Bool) (h : Handle) (r : Reg64s) : Prop :=
  (∃ b, ans h = some b ∧ r.rax.toBitVec = if b then 1#64 else 0#64) ∨ (r.r10.toBitVec = 0#64 ∧ r.rax.toBitVec = 0#64)

/-- The answer 0: the node's answer is no, or nothing is said. -/
def LpNo (ans : Handle → Option Bool) (h : Handle) (r : Reg64s) : Prop :=
  ans h = some false ∨ r.r10.toBitVec = 0#64

theorem LpAns.split {ans : Handle → Option Bool} {h : Handle} {r : Reg64s} (H : LpAns ans h r) :
    (r.rax.toBitVec = 0#64 ∧ LpNo ans h r) ∨ (r.rax.toBitVec = 1#64 ∧ ans h = some true) := by
  rcases H with ⟨b, hb, hr⟩ | ⟨h0, hr⟩
  · cases b
    · exact .inl ⟨hr, .inl hb⟩
    · exact .inr ⟨hr, hb⟩
  · exact .inl ⟨hr, .inr h0⟩

theorem LpNo.ans {ans : Handle → Option Bool} {h : Handle} {r : Reg64s} (H : LpNo ans h r) (hr : r.rax.toBitVec = 0#64) : LpAns ans h r :=
  H.elim (fun h => .inl ⟨false, h, hr⟩) fun h => .inr ⟨h, hr⟩

variable [XHost]

def lpGoQ (ans : Handle → Option Bool) (Rq : LArgs → MachineData → Prop) : Contract LArgs where
  pre x t := LpCells x x.aws t.regs.rsp.toBitVec
  args x t := BaseArgs ans x t ∧ Rq x t
  post x t _ := ∃∗ aws' : List (BitVec 64),
    ⌜aws'.length = aWords ∧ MemoOK (LpP ans) lpKind x.gen aws' ∧ StampsLe x.gen aws' ∧
      ∀ k, k < 16 → k ≠ lpKind → LiveFrom k x.gen x.aws x.gen aws'⌝ ∗ LpCells x aws' t.regs.rsp.toBitVec
  res x _ s := LpAns ans x.h s.regs
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted"
  acc x t := X86WP.RdOK x.B (4 * x.us.length) ∧ X86WP.RdOK x.ps (4 * x.pv.length) ∧
    X86WP.RdOK (x.S + 56#64) 8 ∧ X86WP.WrOK (x.S + 532#64) 4 ∧ X86WP.WrOK x.A (8 * aWords) ∧
    StackArea x.lo t.regs.rsp.toBitVec

abbrev lpGoC (ans : Handle → Option Bool) : Contract LArgs := lpGoQ ans fun _ _ => True

end ConLecheX86.F2.Prove.F9.Lp
