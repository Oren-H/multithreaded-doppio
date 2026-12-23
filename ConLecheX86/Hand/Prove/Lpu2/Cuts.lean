import ConLecheX86.Hand.Prove.Lpu2.Spec
import ConLecheX86.Hand.Prove.Lpu2.Code
import ConLecheX86.F2.Prove.F9.LpShape

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Lp
open ConLecheX86.Prove.F9.Lp (LpKind kid1 kid2 kid3)
open ConLecheX86.F2.Prove.F9.Lp (Compound Compound3)

namespace ConLecheX86.Hand.Prove.Lpu2

open ConLecheX86.Hand.Prove.Lpu2.Code

/-- The second dictionary `D2` (words `dw2`) and the side table `ws2` reached by a run from the ghost `x`. -/
def U2State (x : U2Args) (D2 : List Handle) (dw2 : List (BitVec 32)) (ws2 : List (BitVec 64)) : Prop :=
  x.D2 <+: D2 ∧ DictOK D2 dw2 ∧ ws2.length = sWords ∧ LpInv2 x.st x.U x.D D2 ws2

/-- The arms of `lpu2_go__w1h` (`fvar`, `const`, `proj`: the child at unit `h + 3`). -/
def ArmW1H (v : Node) : Prop := Compound v ∧ ConLecheX86.Prove.F9.Lp.K2 v ∧ kidsU v = [kid2 v]

/-- The arms of `lpu2_go__w1l` (`sort`, `succ`: the child at unit `h + 2`). -/
def ArmW1L (v : Node) : Prop := Compound v ∧ ConLecheX86.Prove.F9.Lp.K1 v ∧ kidsU v = [kid1 v]

/-- The arms of `lpu2_go__two` (`max`, `imax`: the children at units `h + 2`, `h + 3`). -/
def ArmTwo (v : Node) : Prop :=
  Compound v ∧ ConLecheX86.Prove.F9.Lp.K1 v ∧ ConLecheX86.Prove.F9.Lp.K2 v ∧ kidsU v = [kid1 v, kid2 v]

/-- The arm of `lpu2_go__let` (`letE`: the children at units `h + 2`, `h + 3`, `h + 6`). -/
def ArmLet (v : Node) : Prop :=
  Compound v ∧ ConLecheX86.Prove.F9.Lp.K1 v ∧ ConLecheX86.Prove.F9.Lp.K2 v ∧
    ConLecheX86.Prove.F9.Lp.isLet v = true ∧ kidsU v = [kid1 v, kid2 v, kid3 v]

/-- The arms of `lpu2_go__c3` (`app`, `lam`, `forallE`: the children at units `h + 1`, `h + 2`). -/
def ArmC3 (v : Node) : Prop := Compound3 v ∧ kidsU v = [kid1 v, kid2 v]

variable [XHost]

/-- The entry's facts, kept at every cut. -/
def Ent (x : U2Args) (t : MachineData) : Prop :=
  U2ArgsOK x t ∧ lpu2C.acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ RdOK t.regs.rsp.toBitVec 8

/-- The registers at a cut with nothing pushed. -/
def Fr0 (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rdi = t.regs.rdi

/-- The registers at a cut with `n` bytes below the return address (three pushes: 24; with the list's two words:
40): `rbp` = the handle. -/
def FrN (n : Nat) (x : U2Args) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - BitVec.ofNat 64 n ∧ s.regs.rbx = t.regs.rbx ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.regs.rbp.toBitVec.toNat = x.h ∧ s.df = false ∧
    Kept t s

/-- The memory at a cut with nothing pushed (the region as at the entry). -/
def Mem0 (x : U2Args) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
    (U2Cells x x.D2 x.dw2 x.ws2 t.regs.rsp.toBitVec ∗ R)

/-- The memory at a cut with three words pushed (the caller's `rbp`, `r13`, `r12`), the second dictionary and the
side table at `D2`, `dw2`, `ws2`. -/
def Mem3 (x : U2Args) (R : SepProp) (ra : Int64) (t : MachineData) (D2 : List Handle) (dw2 : List (BitVec 32))
    (ws2 : List (BitVec 64)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    (U2Cells x D2 dw2 ws2 (t.regs.rsp.toBitVec - 24#64) ∗ R)

/-- The memory in the list loop: the three pushed words, the list's two words `w1` (at `rsp + 8`) and `w0` (at
`rsp`, the element index across a call), the region at `D2`, `dw2`, `ws2`. -/
def Mem5 (x : U2Args) (R : SepProp) (ra : Int64) (t : MachineData) (D2 : List Handle) (dw2 : List (BitVec 32))
    (ws2 : List (BitVec 64)) (w0 w1 : BitVec 64) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ w1) ∗ ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ w0) ∗
    (U2Cells x D2 dw2 ws2 (t.regs.rsp.toBitVec - 40#64) ∗ R)

/-- The doubled side index of a handle, as `movl`, `andl $262142` and `addq %rcx, %rcx` leave it. -/
def sidx2 (h : BitVec 64) : BitVec 64 := (h &&& 262142#64) + (h &&& 262142#64)

/-- The cuts of `lpu2_go`. -/
inductive U2Cut
  /-- `lpu2_go:` -/
  | entry
  /-- a node `v` found in neither table (`lpu2_go__miss`) -/
  | miss (v : Node)
  /-- the scan of the first dictionary for a level parameter `nm`, at entry `j` -/
  | scan (nm j : Nat)
  /-- the scan of the second dictionary for a level parameter `nm` not in the first, at entry `j` -/
  | scan2 (nm j : Nat)
  /-- the first child of a 12-byte node `v` -/
  | c3 (v : Node)
  /-- the two children of a `max` or `imax` `v` -/
  | two (v : Node)
  /-- the three children of a `letE` `v` -/
  | lett (v : Node)
  /-- the last child `c` of `v`, after the children `pre`, the region at `D2`, `dw2`, `ws2` -/
  | last (v : Node) (pre : List Handle) (c : Handle) (D2 : List Handle) (dw2 : List (BitVec 32))
      (ws2 : List (BitVec 64))
  /-- the elements of a level list `us` from `j`, the region at `D2`, `dw2`, `ws2`, the list's words `w0`, `w1` -/
  | lloop (us : List Handle) (j : Nat) (D2 : List Handle) (dw2 : List (BitVec 32)) (ws2 : List (BitVec 64))
      (w0 w1 : BitVec 64)
  /-- the put of `v`'s mask pair, the region at `D2`, `dw2`, `ws2` -/
  | mark (v : Node) (D2 : List Handle) (dw2 : List (BitVec 32)) (ws2 : List (BitVec 64))

/-- The cut table. -/
def u2cuts (x : U2Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts U2Cut where
  lab
    | .entry => "lpu2_go" | .miss _ => "lpu2_go__miss" | .scan .. => "lpu2_go__scan"
    | .scan2 .. => "lpu2_go__scan2" | .c3 _ => "lpu2_go__c3" | .two _ => "lpu2_go__two"
    | .lett _ => "lpu2_go__let" | .last .. => "lpu2_go__last" | .lloop .. => "lpu2_go__lloop"
    | .mark .. => "lpu2_go__mark"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧ U2ArgsOK x t ∧ lpu2C.acc x t ∧
        t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ RdOK t.regs.rsp.toBitVec 8
    | .miss v => fun s => Fr0 t s ∧ Ent x t ∧ x.st.node? x.h = some v ∧
        s.regs.rax.toBitVec = (x.us.getD x.h 0#32).setWidth 64 ∧
        s.regs.rcx.toBitVec = sidx2 t.regs.rdi.toBitVec
    | .scan nm j => fun s => Fr0 t s ∧ Ent x t ∧ x.st.node? x.h = some (.l (.param nm)) ∧ nm < 2 ^ 32 ∧
        s.regs.r11.toBitVec = sidx2 t.regs.rdi.toBitVec ∧ s.regs.rdx.toBitVec = BitVec.ofNat 64 nm ∧
        s.regs.r8.toBitVec = BitVec.ofNat 64 x.D.length ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 j ∧
        j ≤ x.D.length ∧ ∀ (i : Nat) (hi : i < j), (hi' : i < x.D.length) → x.D[i] ≠ nm
    | .scan2 nm j => fun s => Fr0 t s ∧ Ent x t ∧ x.st.node? x.h = some (.l (.param nm)) ∧ nm < 2 ^ 32 ∧
        s.regs.r11.toBitVec = sidx2 t.regs.rdi.toBitVec ∧ s.regs.rdx.toBitVec = BitVec.ofNat 64 nm ∧
        s.regs.r8.toBitVec = BitVec.ofNat 64 x.D2.length ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 j ∧
        j ≤ x.D2.length ∧ ∀ (i : Nat) (hi : i < j), (hi' : i < x.D2.length) → x.D2[i] ≠ nm
    | .c3 v => fun s => FrN 24 x t s ∧ Ent x t ∧ x.st.node? x.h = some v ∧ ArmC3 v ∧
        s.regs.r13.toBitVec = 0#64 ∧ s.regs.r12.toBitVec = 0#64
    | .two v => fun s => FrN 24 x t s ∧ Ent x t ∧ x.st.node? x.h = some v ∧ ArmTwo v ∧
        s.regs.r13.toBitVec = 0#64 ∧ s.regs.r12.toBitVec = 0#64
    | .lett v => fun s => FrN 24 x t s ∧ Ent x t ∧ x.st.node? x.h = some v ∧ ArmLet v ∧
        s.regs.r13.toBitVec = 0#64 ∧ s.regs.r12.toBitVec = 0#64
    | .last v pre c D2 dw2 ws2 => fun s => FrN 24 x t s ∧ Ent x t ∧ x.st.node? x.h = some v ∧
        (Compound v ∨ Compound3 v) ∧ kidsU v = pre ++ [c] ∧ s.regs.rdi.toBitVec.toNat = c ∧
        U2State x D2 dw2 ws2 ∧ Claim2 x.D D2 (uAll x.U pre) s.regs.r13.toBitVec s.regs.r12.toBitVec
    | .lloop us j D2 dw2 ws2 _ _ => fun s => FrN 40 x t s ∧ Ent x t ∧ x.st.node? x.h = some (.ls us) ∧
        s.regs.rcx.toBitVec = BitVec.ofNat 64 j ∧ j ≤ us.length ∧
        U2State x D2 dw2 ws2 ∧ Claim2 x.D D2 (uAll x.U (us.take j)) s.regs.r13.toBitVec s.regs.r12.toBitVec
    | .mark v D2 dw2 ws2 => fun s => FrN 24 x t s ∧ Ent x t ∧ x.st.node? x.h = some v ∧
        U2State x D2 dw2 ws2 ∧ Claim2 x.D D2 (x.U x.h) s.regs.r13.toBitVec s.regs.r12.toBitVec
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (lpu2C.pre x t.noMem ∗ R))
    | .miss _ | .scan .. | .scan2 .. => fun _ => SepProp.Satisfies (Mem0 x R ra t)
    | .c3 _ | .two _ | .lett _ => fun _ => SepProp.Satisfies (Mem3 x R ra t x.D2 x.dw2 x.ws2)
    | .last _ _ _ D2 dw2 ws2 | .mark _ D2 dw2 ws2 => fun _ => SepProp.Satisfies (Mem3 x R ra t D2 dw2 ws2)
    | .lloop _ _ D2 dw2 ws2 w0 w1 => fun _ => SepProp.Satisfies (Mem5 x R ra t D2 dw2 ws2 w0 w1)
  meas
    | .entry => fun _ => 2 ^ 36
    | .miss _ => fun _ => 2 ^ 35
    | .scan _ j => fun _ => 2 ^ 34 - j
    | .scan2 _ j => fun _ => 2 ^ 33 - j
    | .c3 _ | .two _ | .lett _ => fun _ => 8
    | .last .. => fun _ => 4
    | .lloop us j .. => fun _ => 2 + (us.length - j)
    | .mark .. => fun _ => 1

end ConLecheX86.Hand.Prove.Lpu2
