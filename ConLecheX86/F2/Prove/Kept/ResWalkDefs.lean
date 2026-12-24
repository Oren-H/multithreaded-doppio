import ConLecheX86.M4a.ResWalk
import ConLecheX86.Prove.Store.Views
import ConLecheX86.Prove.F0.GiveUp
import Kraken.X64.Parser
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Kept.ResWalkDefs

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.F2.Prove.Kept.Fresh
open_if_ns ConLecheX86.Prove.Kept.Fresh
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Kept ConLecheX86.Prove.Kept.Fresh

/-! ## The views -/

def NameOK (st : Store) (V : EnvV) (us : List (BitVec 32)) : Prop :=
  ∀ n : Handle, (st.decodeN n).isSome → ((u64At us (n + 4)).toNat % 2 ^ 32 ≠ 0 ↔ (V.findV st n).isSome)

/-- **What the walk does to the words**: the length is kept; every word is unchanged or is the header of a live
node with bit 10 (F_NRES) cleared. -/
def FreshW (st : Store) (us us' : List (BitVec 32)) : Prop :=
  us'.length = us.length ∧ ∀ j : Nat, us'.getD j 0#32 = us.getD j 0#32 ∨
    ((st.node? j).isSome ∧ us'.getD j 0#32 = us.getD j 0#32 &&& ~~~1024#32)

/-- The ghost of a call of `res_walk`: the store (its nodes and name words; its `res` field is not read), the R set
`vis` at the call, the arena words, the view, the literal flags (`lN` of a `Nat` literal; `lS` of a string and of a
byte array literal), the literal word `S_LIT_RES` (bits 0, 1 and 2 are these flags), the limit word
`S_STACK_LIMIT`, the stack area's lowest byte `lo` and the node `h`. -/
structure RArgs where
  st : Store
  vis : HSet
  us : List (BitVec 32)
  V : EnvV
  lN : Bool
  lS : Bool × Bool
  lit : BitVec 64
  lim : BitVec 64
  lo : BitVec 64
  h : Handle

/-- The memory of a call: the arena words, the limit word, the literal word and the stack area `[lo, r)`. -/
def rwCells (B S : BitVec 64) (x : RArgs) (us : List (BitVec 32)) (r : BitVec 64) : SepProp :=
  (X86WP.Heap.pointsToWords32 B us) ∗ ((S + 56#64) ↦₆₄ x.lim) ∗ ((S + 704#64) ↦₆₄ x.lit) ∗ memRegion x.lo (r.toNat - x.lo.toNat)

/-- The walk's answer: M4a's `crGo` on the store without its R set, `base = {}`, the visited set `vis`. -/
def RwRes (x : RArgs) (b : Bool) (vis' : HSet) : Prop :=
  crGo { x.st with res := {} } x.V x.lN x.lS {} x.h x.vis = some (b, vis')

variable [XHost]

/-- **The contract of `res_walk`**, for entries with `rsp < n` (the proof's induction; `resWalkC` takes
`n = 2^64`). -/
def resWalkCB (n : Nat) : Contract RArgs where
  pre x t := rwCells t.regs.r15.toBitVec t.regs.r14.toBitVec x x.us t.regs.rsp.toBitVec
  args x t := t.regs.rdi.toBitVec.toNat = x.h ∧ x.st.WF2 ∧ ArenaOK2 { x.st with res := x.vis } x.us ∧
    NameOK x.st x.V x.us ∧ x.lit.getLsbD 0 = x.lN ∧ (x.lit.getLsbD 1, x.lit.getLsbD 2) = x.lS ∧ (x.st.decodeE x.h).isSome ∧
    x.lo.toNat + 16 ≤ x.lim.toNat ∧ t.regs.rsp.toBitVec.toNat < n
  post x t s := ∃∗ r : Bool × HSet × List (BitVec 32),
    ⌜RwRes x r.1 r.2.1 ∧ s.regs.rax.toBitVec = (if r.1 then 1#64 else 0#64) ∧
      ArenaOK2 { x.st with res := r.2.1 } r.2.2 ∧ FreshW x.st x.us r.2.2⌝ ∗
    rwCells t.regs.r15.toBitVec t.regs.r14.toBitVec x r.2.2 t.regs.rsp.toBitVec
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK t.regs.r15.toBitVec (4 * x.us.length) ∧ RdOK t.regs.r14.toBitVec 4096 ∧
    StackArea x.lo t.regs.rsp.toBitVec ∧ KeptWr t.regs.r15.toBitVec x.st

/-- The contract of `res_walk`. -/
abbrev resWalkC : Contract RArgs := resWalkCB (2 ^ 64)

end ConLecheX86.F2.Prove.Kept.Fresh
