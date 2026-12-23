import ConLecheX86.Prove.F9.UcFacts
import ConLecheX86.Prove.F9.UcShape
import ConLecheX86.F2.Prove.F9.UcShape
import X86WP.Loop.Tactic
import X86WP.Mech.CallRoom
import X86WP.Heap.Extra
import ConLecheX86.F2.Prove.F9.UcCode
import ConLecheX86.F2.Prove.F9.UcSpec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk

namespace ConLecheX86.F2.Prove.F9.Uc
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Uc

def AOK (ans : Handle → Option Bool) (x : UArgs) (aws : List (BitVec 64)) : Prop :=
  aws.length = aWords ∧ MemoOK (UcP ans) ucKind x.gen aws ∧ StampsLe x.gen aws ∧
    ∀ k, k < 16 → k ≠ ucKind → LiveFrom k x.gen x.aws x.gen aws

variable [XHost]

/-- The entry's facts, kept at every cut. -/
def Ent (ans : Handle → Option Bool) (x : UArgs) (t : MachineData) : Prop :=
  (ucGoC ans).args x t ∧ (ucGoC ans).acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ RdOK t.regs.rsp.toBitVec 8

/-- The registers at a cut with nothing pushed (`uc_go__compound`, `uc_go__miss`). -/
def Fr0 (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rdi = t.regs.rdi

def Fr1 (x : UArgs) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64 ∧ s.regs.rbx = t.regs.rbx ∧ s.regs.r12 = t.regs.r12 ∧
    s.regs.r13 = t.regs.r13 ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.regs.rbp.toBitVec.toNat = x.h ∧ s.df = false ∧
    Kept t s

/-- The memory at a cut with nothing pushed. -/
def Mem0 (x : UArgs) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
    (UcCells x x.aws t.regs.rsp.toBitVec ∗ R)

/-- The memory at a cut with one word pushed (the caller's `rbp`), the area at `aws`. -/
def Mem1 (x : UArgs) (R : SepProp) (ra : Int64) (t : MachineData) (aws : List (BitVec 64)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    (UcCells x aws (t.regs.rsp.toBitVec - 8#64) ∗ R)

/-- The cuts. -/
inductive Cut
  | entry
  /-- the memo probe of a compound node `v` -/
  | compound (v : Node)
  /-- a compound node `v` not found in the memo -/
  | miss (v : Node)
  /-- the structure-name test of a `proj` node `v`, the area at `aws` -/
  | prj (v : Node) (aws : List (BitVec 64))
  /-- the second child of `v`, the area at `aws` -/
  | second (v : Node) (aws : List (BitVec 64))
  /-- the put of a true answer at `v` -/
  | mark (v : Node) (aws : List (BitVec 64))
  | c3 (v : Node)
  | m3 (v : Node)

def cuts (ans : Handle → Option Bool) (x : UArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "uc_go" | .compound _ => "uc_go__compound" | .miss _ => "uc_go__miss"
    | .prj .. => "uc_go__proj" | .second .. => "uc_go__second" | .mark .. => "uc_go__mark"
    | .c3 _ => "uc_go__c3" | .m3 _ => "uc_go__m3"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧
        (ucGoC ans).args x t ∧ (ucGoC ans).acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
        RdOK t.regs.rsp.toBitVec 8
    | .compound v | .miss v => fun s => Fr0 t s ∧ Ent ans x t ∧ x.st.node? x.h = some v ∧ Compound2 v ∧
        s.regs.rax.toBitVec = BitVec.setWidth 64 (x.us.getD x.h 0#32)
    | .c3 v | .m3 v => fun s => Fr0 t s ∧ Ent ans x t ∧ x.st.node? x.h = some v ∧ Compound3 v
    | .prj v aws => fun s => Fr1 x t s ∧ Ent ans x t ∧ x.st.node? x.h = some v ∧ tagOf v = 11 ∧ AOK ans x aws
    | .second v aws => fun s => Fr1 x t s ∧ Ent ans x t ∧ x.st.node? x.h = some v ∧ Compound2 v ∧
        ans x.h = rest2 ans v ∧ AOK ans x aws
    | .mark v aws => fun s => Fr1 x t s ∧ Ent ans x t ∧ x.st.node? x.h = some v ∧ ans x.h = some true ∧
        AOK ans x aws
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((ucGoC ans).pre x t.noMem ∗ R))
    | .compound _ | .miss _ | .c3 _ | .m3 _ => fun _ => SepProp.Satisfies (Mem0 x R ra t)
    | .prj _ aws | .second _ aws | .mark _ aws => fun _ => SepProp.Satisfies (Mem1 x R ra t aws)
  meas
    | .entry => fun _ => 2 ^ 35
    | .compound _ => fun _ => 2 ^ 34
    | .miss _ => fun _ => 2 ^ 33
    | .prj .. => fun _ => 2 ^ 32
    | .second .. => fun _ => 4
    | .mark .. => fun _ => 1
    | .c3 _ => fun _ => 2 ^ 34
    | .m3 _ => fun _ => 2 ^ 33

end ConLecheX86.F2.Prove.F9.Uc
