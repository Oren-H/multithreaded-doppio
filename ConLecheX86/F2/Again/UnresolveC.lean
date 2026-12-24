import ConLecheX86.F2.Compose.FrPost.FrontMarked
import ConLecheX86.F2.Flush.RehashStmt
import ConLecheX86.Prove.Store.BvarView
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Again

/-- **What the fold may write of a node of the reading**, besides byte 1 of an expression's header: the units of the kept halves, by kind. -/
def FoldMay : Node → Nat → Nat → Prop
  | .e n, h, j => ((Node.e n).small = false ∧ (j = h + 4 ∨ j = h + 5)) ∨ ((∃ c us, n = .const c us) ∧ (j = h + 6 ∨ j = h + 7))
  | .l _, h, j => j = h + 4
  | .n _, h, j => j = h + 4
  | _, _, _ => False

/-- Two units that differ in byte 1 at most. -/
def But1 (a b : BitVec 32) : Prop := a &&& 0xFFFF00FF#32 = b &&& 0xFFFF00FF#32

/-- **The units below `P` but for what the fold may write.** -/
structure SameBut (st : Store) (P : Nat) (us0 us : List (BitVec 32)) : Prop where
  len : us.length = us0.length
  /-- an expression's header keeps bytes 0, 2 and 3 -/
  hdr : ∀ (h : Handle) (n : NodeE), st.node? h = some (.e n) → h < P → But1 (us.getD h 0) (us0.getD h 0)
  /-- every unit that is no expression's header and that the fold may not write is as it was -/
  rest : ∀ j, j < P → (∀ (n : NodeE), st.node? j ≠ some (.e n)) → (∀ (h : Handle) (v : Node), st.node? h = some v → ¬ FoldMay v h j) → us.getD j 0 = us0.getD j 0

/-- **Behind the reading the kept halves are 0.** -/
def HalvesZero (st : Store) (us0 : List (BitVec 32)) : Prop :=
  ∀ (h : Handle) (v : Node), st.node? h = some v → ∀ j, FoldMay v h j → us0.getD j 0 = 0

/-- What the caller hands over. -/
structure UrArgs where
  /-- the store behind the reading -/
  st : Store
  /-- the units behind the reading -/
  us0 : List (BitVec 32)
  /-- the units at the call -/
  us : List (BitVec 32)
  /-- the end of the reading, in units: `S + 2104` -/
  P : Nat
  /-- the bound variables' table's place: `S + 384` -/
  tb : BitVec 64

variable [XHost]

/-- **The contract of `cap_unresolve`**: a leaf with no stack of its own; `r14` is the state block, `r15` the arena. -/
def capUnresolveC : Contract UrArgs where
  pre x t := (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.us) ∗ ((t.regs.r14.toBitVec + 2104#64) ↦₆₄ BitVec.ofNat 64 x.P) ∗
    BvarCells t.regs.r14.toBitVec ⟨x.tb, List.replicate 65536 0#32⟩
  args x _ := x.st.WF2 ∧ ArenaOK2 x.st x.us0 ∧ PayloadOK2 x.st x.us0 ∧ TiledTo2 x.st x.us0 x.P ∧ x.P = x.st.top ∧ x.st.top ≤ x.us0.length ∧
    x.us0.length ≤ 2 ^ 32 ∧ ConLecheX86.F2.Compose.FrPost.FrontMarked.FrontMarks x.st ∧ HalvesZero x.st x.us0 ∧ SameBut x.st x.P x.us0 x.us
  acc x t := WrOK t.regs.r15.toBitVec (4 * x.us0.length) ∧ WrOK x.tb 262144 ∧ RdOK t.regs.r14.toBitVec 4096
  post x t _ := ∃∗ us' : List (BitVec 32), ∃∗ bv : List (BitVec 32),
    ⌜us'.length = x.us0.length ∧ (∀ j, j < x.P → us'.getD j 0 = x.us0.getD j 0) ∧ (∀ j, x.P ≤ j → us'.getD j 0 = x.us.getD j 0) ∧ BvarOK x.st ⟨x.tb, bv⟩⌝ ∗
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec us') ∗ ((t.regs.r14.toBitVec + 2104#64) ↦₆₄ BitVec.ofNat 64 x.P) ∗ BvarCells t.regs.r14.toBitVec ⟨x.tb, bv⟩)

end ConLecheX86.F2.Again
