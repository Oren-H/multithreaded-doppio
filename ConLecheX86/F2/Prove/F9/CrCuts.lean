import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Prove.F9.CrModel
import ConLecheX86.Prove.F9.LpFacts
import X86WP.Heap.Store
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Loop.Tactic
import X86WP.Mech.CallRoom
import X86WP.Heap.Extra
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Env

namespace ConLecheX86.F2.Prove.F9.Cr
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

open ConLecheX86.Prove.F9.Lp (andA)

def Compound : NodeE → Prop
  | .letE .. | .fvar .. | .proj .. => True
  | _ => False

def Compound3 : NodeE → Prop
  | .app .. | .lam .. | .forallE .. => True
  | _ => False

/-- The first child the text reads: unit `h + 1` of a 12-byte node, unit `h + 2` (the low half of word 1) of a
`letE`; a `proj`'s structure name (unit `h + 2`). -/
def kid1 : NodeE → Handle
  | .app f _ => f | .lam t _ => t | .forallE t _ => t | .letE t _ _ => t | .proj sn _ _ => sn | _ => 0

/-- The second child the text reads: unit `h + 2` of a 12-byte node (`cr_go__m3`), unit `h + 3` (the high half of
word 1) of the others (`cr_go__second`). -/
def kid2 : NodeE → Handle
  | .app _ a => a | .lam _ b => b | .forallE _ b => b | .letE _ w _ => w | .fvar _ ty => ty | .proj _ _ e => e
  | _ => 0

/-- The child the text reads from unit `h + 6` (the low half of word 3: a `let`'s body). -/
def kid3 : NodeE → Handle
  | .letE _ _ b => b | _ => 0

/-- The answer still to come at `cr_go__second`: a `let`'s value and body, otherwise the second child. -/
def rest2 (ans : Handle → Option Bool) : NodeE → Option Bool
  | .letE _ w b => andA (ans w) (ans b)
  | v => ans (kid2 v)

def AOKf (ans : Handle → Option Bool) (x : CArgs) (aws : List (BitVec 64)) (f : Nat) : Prop :=
  AOK ans x aws ∧ f ≤ x.f

variable [XHost]

/-- The entry's facts, kept at every cut. -/
def Ent (ans : Handle → Option Bool) (x : CArgs) (t : MachineData) : Prop :=
  (crGoX ans).args x t ∧ (crGoX ans).acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ RdOK t.regs.rsp.toBitVec 8

/-- The registers at a cut with nothing pushed (`cr_go__compound`, `cr_go__miss`). -/
def Fr0 (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rdi = t.regs.rdi

/-- The registers at a cut with one word pushed: `rbp` = the visited handle, the rest as at the entry. -/
def Fr1 (x : CArgs) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64 ∧ s.regs.rbx = t.regs.rbx ∧ s.regs.r12 = t.regs.r12 ∧
    s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.regs.rbp.toBitVec.toNat = x.h ∧ s.df = false ∧ Kept t s

/-- The memory at a cut with nothing pushed. -/
def Mem0 (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
    (CrCells x x.aws x.f t.regs.rsp.toBitVec ∗ R)

/-- The memory at a cut with one word pushed (the caller's `rbp`), the area at `aws`, the fuel at `f`. -/
def Mem1 (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData) (aws : List (BitVec 64)) (f : Nat) :
    SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    (CrCells x aws f (t.regs.rsp.toBitVec - 8#64) ∗ R)

/-- The cuts. -/
inductive Cut
  | entry
  /-- the memo probe of a compound node `v` that is not 12 bytes -/
  | compound (v : NodeE)
  /-- a compound node `v` not found in the memo (the two ways into `cr_go__miss`) -/
  | miss (v : NodeE)
  /-- the second child of `v`, the area at `aws`, the fuel at `f` -/
  | second (v : NodeE) (aws : List (BitVec 64)) (f : Nat)
  /-- the put of a true answer at `v` -/
  | mark (v : NodeE) (aws : List (BitVec 64)) (f : Nat)
  /-- the memo probe of a 12-byte node `v` -/
  | c3 (v : NodeE)
  /-- a 12-byte node `v` not found in the memo: its two children -/
  | m3 (v : NodeE)
  /-- the entry of `cr_go_set` -/
  | set
  /-- a 12-byte node `v`'s second child, the overlay empty, the first child's answer true, the area at `aws`, the
  fuel at `f` -/
  | k1 (v : NodeE) (aws : List (BitVec 64)) (f : Nat)

def cuts (ans : Handle → Option Bool) (x : CArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "cr_go" | .compound _ => "cr_go__compound" | .miss _ => "cr_go__miss"
    | .second .. => "cr_go__second" | .mark .. => "cr_go__mark"
    | .c3 _ => "cr_go__c3" | .m3 _ => "cr_go__m3" | .set => "cr_go_set" | .k1 .. => "cr_go__k1"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧
        (crGoX ans).args x t ∧ (crGoX ans).acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
        RdOK t.regs.rsp.toBitVec 8
    | .compound v | .miss v => fun s => Fr0 t s ∧ Ent ans x t ∧ x.st.node? x.h = some (.e v) ∧ Compound v ∧
        ans x.h = stepC x.st x.V (litN x.st x.V x.hs) (litS x.st x.V x.hs) ans v ∧
        s.regs.rax.toBitVec = BitVec.setWidth 64 (x.img.us.getD x.h 0#32)
    | .c3 v | .m3 v => fun s => Fr0 t s ∧ Ent ans x t ∧ x.st.node? x.h = some (.e v) ∧ Compound3 v ∧
        ans x.h = stepC x.st x.V (litN x.st x.V x.hs) (litS x.st x.V x.hs) ans v
    | .second v aws f => fun s => Fr1 x t s ∧ Ent ans x t ∧ x.st.node? x.h = some (.e v) ∧ Compound v ∧
        ans x.h = rest2 ans v ∧ AOKf ans x aws f
    | .mark v aws f => fun s => Fr1 x t s ∧ Ent ans x t ∧ x.st.node? x.h = some (.e v) ∧
        ans x.h = some true ∧ AOKf ans x aws f
    | .set => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧
        (crGoX ans).args x t ∧ NotBase x ∧ (crGoX ans).acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
        RdOK t.regs.rsp.toBitVec 8
    | .k1 v aws f => fun s => Fr1 x t s ∧ Ent ans x t ∧ x.st.node? x.h = some (.e v) ∧ Compound3 v ∧
        ans x.h = stepC x.st x.V (litN x.st x.V x.hs) (litS x.st x.V x.hs) ans v ∧ x.V.ovl.isEmpty = true ∧
        ans (kid1 v) = some true ∧ AOKf ans x aws f
  mem
    | .entry | .set => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((crGoX ans).pre x t.noMem ∗ R))
    | .compound _ | .miss _ | .c3 _ | .m3 _ => fun _ => SepProp.Satisfies (Mem0 x R ra t)
    | .second _ aws f | .mark _ aws f | .k1 _ aws f => fun _ => SepProp.Satisfies (Mem1 x R ra t aws f)
  meas
    | .entry => fun _ => 5
    | .compound _ => fun _ => 4
    | .miss _ => fun _ => 3
    | .second .. => fun _ => 2
    | .mark .. => fun _ => 1
    | .c3 _ => fun _ => 4
    | .m3 _ => fun _ => 3
    | .set => fun _ => 5
    | .k1 .. => fun _ => 2

end ConLecheX86.F2.Prove.F9.Cr
