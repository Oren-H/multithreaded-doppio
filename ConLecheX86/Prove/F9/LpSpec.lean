import Kraken.X64.Parser
import X86WP.Core
import AsmRead
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.Prove.Walk.Memo
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Loop.Tactic

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store X86WP.Heap X86WP.Mech X86WP.Loop ConLecheX86.Prove.Walk
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.F9.Lp

/-! ## The answer and its one-level equations -/

/-- "and then" on answers (the model's `seqW`, the result only). -/
def andA (a b : Option Bool) : Option Bool := a.bind fun x => if x then b else some false

/-- The node kinds the walk visits: expressions, levels, level lists. -/
def LpKind : Node → Prop
  | .e _ | .l _ | .ls _ => True
  | _ => False

/-- The answer of a level list from the answers of its elements, left to right. -/
def allA (ans : Handle → Option Bool) : List Handle → Option Bool
  | [] => some true
  | u :: us => andA (ans u) (allA ans us)

/-- One level of the model's walk at a node `v` of handle `h` with `hasLP` set, from the children's answers. -/
def stepA (P : List Handle) (ans : Handle → Option Bool) : Node → Option Bool
  | .e (.bvar _) | .e (.natLit _) | .e (.strLit _) | .l .zero => some true
  | .e (.fvar _ ty) => ans ty
  | .e (.sort u) => ans u
  | .e (.const _ us) => ans us
  | .e (.app f a) => andA (ans f) (ans a)
  | .e (.lam t b) | .e (.forallE t b) => andA (ans t) (ans b)
  | .e (.letE t v b) => andA (ans t) (andA (ans v) (ans b))
  | .e (.proj _ _ e) => ans e
  | .l (.succ u) => ans u
  | .l (.max u v) | .l (.imax u v) => andA (ans u) (ans v)
  | .l (.param n) => some (P.contains n)
  | .ls us => allA ans us
  | _ => none

/-- **The one-level equations of the walk**: at every live node of the three kinds, the cutoff (`hasLP` clear:
`true`) or one level of the walk. -/
def LpSpec (st : Store) (P : List Handle) (ans : Handle → Option Bool) : Prop :=
  ∀ h v, st.node? h = some v → LpKind v → ans h = if st.hasLP h then stepA P ans v else some true

/-! ## The parameter list -/

/-- The u32 cells of the parameter list: the count `k`, then `k` name handles. -/
def PsOK (pv : List (BitVec 32)) : Prop := 1 ≤ pv.length ∧ (pv.getD 0 0#32).toNat + 1 = pv.length

/-- The parameter names (as handles). -/
def names (pv : List (BitVec 32)) : List Handle := (pv.drop 1).map (·.toNat)

/-! ## The memo of kind 6 -/

/-- The T14 kind of `all_lparams_defined` (R0 `WM_OFF_LPD` = 6 * C_WALK_BYTES = 6291456). -/
abbrev lpKind : Nat := 6

/-- **What a live slot of kind 6 holds**: its key's answer is `true` (the result word is not read). -/
def LpP (ans : Handle → Option Bool) (key : BitVec 64) (_res : BitVec 32) : Prop := ans key.toNat = some true

/-! ## The contract -/

/-- The ghost values of a call of `lp_go`. -/
structure LArgs where
  S : BitVec 64
  B : BitVec 64
  st : Store
  ws : List (BitVec 64)
  ps : BitVec 64
  pv : List (BitVec 32)
  A : BitVec 64
  aws : List (BitVec 64)
  gen : BitVec 32
  lo : BitVec 64
  lim : BitVec 64
  h : Handle

/-- The memory of a call: the arena and the parameter list (read only), the limit and generation words, the walk
area, the stack area from `lo` up to the entry's `rsp`. -/
def LpCells (x : LArgs) (aws : List (BitVec 64)) (rsp : BitVec 64) : SepProp :=
  (x.B ↦₆₄* x.ws) ∗ ConLecheX86.Prove.F9.pointsToWords32RO x.ps x.pv ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 532#64) ↦₃₂ x.gen) ∗
    (x.A ↦₆₄* aws) ∗ memRegion x.lo (rsp.toNat - x.lo.toNat)

variable [XHost]

/-- **The contract of `lp_go`** for the answer `ans`, System V, reservation 0. -/
def lpGoC (ans : Handle → Option Bool) : Contract LArgs where
  pre x t := LpCells x x.aws t.regs.rsp.toBitVec
  args x t :=
    t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧
    t.regs.rbx.toBitVec = x.A + 6291456#64 ∧ t.regs.r12.toBitVec = x.ps ∧
    t.regs.rdi.toBitVec.toNat = x.h ∧
    x.st.WF ∧ ArenaOK x.st x.ws ∧ (∃ v, x.st.node? x.h = some v ∧ LpKind v) ∧
    PsOK x.pv ∧ LpSpec x.st (names x.pv) ans ∧
    x.aws.length = aWords ∧ MemoOK (LpP ans) lpKind x.gen x.aws ∧ StampsLe x.gen x.aws ∧
    x.lo.toNat + 32 ≤ x.lim.toNat ∧ x.A.toNat + 8 * aWords ≤ 2 ^ 64
  post x t _ := ∃∗ aws' : List (BitVec 64),
    ⌜aws'.length = aWords ∧ MemoOK (LpP ans) lpKind x.gen aws' ∧ StampsLe x.gen aws' ∧
      ∀ k, k < 16 → k ≠ lpKind → LiveFrom k x.gen x.aws x.gen aws'⌝ ∗ LpCells x aws' t.regs.rsp.toBitVec
  res x _ s := ∃ b, ans x.h = some b ∧ s.regs.rax.toBitVec = if b then 1#64 else 0#64
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted"
  acc x t := X86WP.RdOK x.B (8 * x.ws.length) ∧ X86WP.RdOK x.ps (4 * x.pv.length) ∧
    X86WP.RdOK (x.S + 56#64) 8 ∧ X86WP.WrOK (x.S + 532#64) 4 ∧ X86WP.WrOK x.A (8 * aWords) ∧
    StackArea x.lo t.regs.rsp.toBitVec

/-- The contract for handles below `n` (the induction on the term: every call is on a child, a smaller handle,
`Store.WF`'s decode order). -/
def lpGoBelow (ans : Handle → Option Bool) (n : Nat) : Contract LArgs :=
  { lpGoC ans with args := fun x t => (lpGoC ans).args x t ∧ x.h < n }

end ConLecheX86.Prove.F9.Lp
