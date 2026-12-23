import ConLecheX86.Prove.F9.LpSpec
import ConLecheX86.Prove.F9.LpModel
import X86WP.Heap.Store
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Loop.Tactic
import X86WP.Mech.CallRoom
import X86WP.Heap.Extra

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk

namespace ConLecheX86.Prove.F9.Lp

def AOK (ans : Handle → Option Bool) (x : LArgs) (aws : List (BitVec 64)) : Prop :=
  aws.length = aWords ∧ MemoOK (LpP ans) lpKind x.gen aws ∧ StampsLe x.gen aws ∧
    ∀ k, k < 16 → k ≠ lpKind → LiveFrom k x.gen x.aws x.gen aws

/-- The child the text reads from the low half of word `h + 1` (its first call). -/
def kid1 : Node → Handle
  | .e (.app f _) => f | .e (.lam t _) => t | .e (.forallE t _) => t | .e (.letE t _ _) => t
  | .e (.sort u) => u | .l (.succ u) => u | .l (.max u _) => u | .l (.imax u _) => u | _ => 0

/-- The child the text reads from the high half of word `h + 1` (`lp_go__second`). -/
def kid2 : Node → Handle
  | .e (.app _ a) => a | .e (.lam _ b) => b | .e (.forallE _ b) => b | .e (.letE _ w _) => w
  | .e (.const _ us) => us | .e (.fvar _ ty) => ty | .e (.proj _ _ e) => e
  | .l (.max _ w) => w | .l (.imax _ w) => w | _ => 0

/-- The child the text reads from the low half of word `h + 3` (a `let`'s body). -/
def kid3 : Node → Handle
  | .e (.letE _ _ b) => b | _ => 0

/-- The answer still to come at `lp_go__second`: a `let`'s value and body, otherwise the second child. -/
def rest2 (ans : Handle → Option Bool) : Node → Option Bool
  | .e (.letE _ w b) => andA (ans w) (ans b)
  | v => ans (kid2 v)

/-- The tags of a compound node (the text's `lp_go__compound` arms). -/
def Compound : Node → Prop
  | .e (.app ..) | .e (.lam ..) | .e (.forallE ..) | .e (.letE ..) | .e (.sort _) | .e (.const ..)
  | .e (.fvar ..) | .e (.proj ..) | .l (.succ _) | .l (.max ..) | .l (.imax ..) | .ls _ => True
  | _ => False

variable [XHost]

/-- The entry's facts, kept at every cut. -/
def Ent (ans : Handle → Option Bool) (x : LArgs) (t : MachineData) : Prop :=
  (lpGoC ans).args x t ∧ (lpGoC ans).acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ RdOK t.regs.rsp.toBitVec 8

/-- The registers at a cut with nothing pushed (`lp_go__scan`, `lp_go__compound`). -/
def Fr0 (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rdi = t.regs.rdi

/-- The registers at a cut with three words pushed: `rbp` = the visited handle, the rest as at the entry. -/
def Fr3 (x : LArgs) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.regs.rbx = t.regs.rbx ∧ s.regs.r12 = t.regs.r12 ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.regs.rbp.toBitVec.toNat = x.h ∧ s.df = false ∧
    Kept t s

/-- The memory at a cut with nothing pushed. -/
def Mem0 (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
    (LpCells x x.aws t.regs.rsp.toBitVec ∗ R)

/-- The memory at a cut with three words pushed (the caller's `rbp`, `r13`, a pad), the area at `aws`. -/
def Mem3 (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (aws : List (BitVec 64)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗
    (LpCells x aws (t.regs.rsp.toBitVec - 24#64) ∗ R)

/-- The cuts. -/
inductive Cut
  | entry
  /-- the parameter scan of a `param nm` node, at element `i` -/
  | scan (nm i : Nat)
  /-- the memo probe of a compound node `v` -/
  | compound (v : Node)
  /-- a compound node `v` not found in the memo (the two ways into `lp_go__miss`) -/
  | miss (v : Node)
  /-- the second child of `v`, the area at `aws` -/
  | second (v : Node) (aws : List (BitVec 64))
  /-- the put of a true answer at `v` -/
  | mark (v : Node) (aws : List (BitVec 64))
  /-- the elements of a level list `us` from `j` -/
  | lloop (us : List Handle) (j : Nat) (aws : List (BitVec 64))

def cuts (ans : Handle → Option Bool) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "lp_go" | .scan .. => "lp_go__scan" | .compound _ => "lp_go__compound" | .miss _ => "lp_go__miss"
    | .second .. => "lp_go__second" | .mark .. => "lp_go__mark" | .lloop .. => "lp_go__lloop"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧
        (lpGoC ans).args x t ∧ (lpGoC ans).acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
        RdOK t.regs.rsp.toBitVec 8
    | .scan nm i => fun s => Fr0 t s ∧ Ent ans x t ∧ x.st.node? x.h = some (.l (.param nm)) ∧
        x.st.hasLP x.h = true ∧ nm < 2 ^ 32 ∧
        s.regs.rdx.toBitVec = BitVec.ofNat 64 nm ∧ s.regs.rcx.toBitVec = (x.pv.getD 0 0#32).setWidth 64 ∧
        s.regs.rsi.toBitVec = BitVec.ofNat 64 i ∧ i ≤ (x.pv.getD 0 0#32).toNat ∧
        ∀ i', i' < i → (x.pv.getD (i' + 1) 0#32).toNat ≠ nm
    | .compound v | .miss v => fun s => Fr0 t s ∧ Ent ans x t ∧ x.st.node? x.h = some v ∧ Compound v ∧
        x.st.hasLP x.h = true ∧ s.regs.rax.toBitVec = x.ws.getD x.h 0#64
    | .second v aws => fun s => Fr3 x t s ∧ Ent ans x t ∧ x.st.node? x.h = some v ∧ Compound v ∧
        tagOf v ≠ 3 ∧ tagOf v ≠ 17 ∧ tagOf v ≠ 21 ∧
        x.st.hasLP x.h = true ∧ ans x.h = rest2 ans v ∧ AOK ans x aws
    | .mark v aws => fun s => Fr3 x t s ∧ Ent ans x t ∧ x.st.node? x.h = some v ∧ ans x.h = some true ∧
        AOK ans x aws
    | .lloop us j aws => fun s => Fr3 x t s ∧ Ent ans x t ∧ x.st.node? x.h = some (.ls us) ∧
        x.st.hasLP x.h = true ∧ s.regs.r13.toBitVec = BitVec.ofNat 64 j ∧ j ≤ us.length ∧
        (∀ i (hi : i < j), ∃ hi' : i < us.length, ans us[i] = some true) ∧ AOK ans x aws
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((lpGoC ans).pre x t.noMem ∗ R))
    | .scan .. | .compound _ | .miss _ => fun _ => SepProp.Satisfies (Mem0 x R ra t)
    | .second _ aws | .mark _ aws | .lloop _ _ aws => fun _ => SepProp.Satisfies (Mem3 x R ra t aws)
  meas
    | .entry => fun _ => 2 ^ 35
    | .compound _ => fun _ => 2 ^ 34
    | .miss _ => fun _ => 2 ^ 33
    | .scan _ i => fun _ => 2 ^ 33 - i
    | .second .. => fun _ => 4
    | .lloop us j _ => fun _ => 4 + (us.length - j)
    | .mark .. => fun _ => 1

end ConLecheX86.Prove.F9.Lp
