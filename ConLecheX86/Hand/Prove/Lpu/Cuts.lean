import ConLecheX86.Hand.Prove.Lpu.Spec
import ConLecheX86.Hand.Prove.Lpu.Code
import ConLecheX86.F2.Prove.F9.LpShape

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Lp
open ConLecheX86.Prove.F9.Lp (LpKind kid1 kid2 kid3)
open ConLecheX86.F2.Prove.F9.Lp (Compound Compound3)

namespace ConLecheX86.Hand.Prove.Lpu

open ConLecheX86.Hand.Prove.Lpu.Code

/-- The code of the three entries' regions. -/
abbrev codeL : Program := codeGo ++ codeSet ++ codeM

/-- The dictionary `D` (words `dw`) and the table `ws` reached by a run from the ghost `x`. -/
def UState (x : UArgs) (D : List Handle) (dw : List (BitVec 32)) (ws : List (BitVec 64)) : Prop :=
  x.D <+: D ∧ DictOK D dw ∧ ws.length = tWords ∧ LpInvU x.st x.U D ws

/-- The slot address of the handle `h` in the region `x.R`. -/
def slotA (x : UArgs) (h : BitVec 64) : BitVec 64 := x.R + uoff h

/-- The arms of `lpu_go__w1h` (`const`) and `lpu_go__down` (`fvar`, `proj`): the child at unit `h + 3`. -/
def ArmW1H (v : Node) : Prop := Compound v ∧ ConLecheX86.Prove.F9.Lp.K2 v ∧ kidsU v = [kid2 v]

/-- The arms of `lpu_go__w1l` (`sort`, `succ`: the child at unit `h + 2`). -/
def ArmW1L (v : Node) : Prop := Compound v ∧ ConLecheX86.Prove.F9.Lp.K1 v ∧ kidsU v = [kid1 v]

/-- The arms of `lpu_go__two` (`max`, `imax`: the children at units `h + 2`, `h + 3`). -/
def ArmTwo (v : Node) : Prop :=
  Compound v ∧ ConLecheX86.Prove.F9.Lp.K1 v ∧ ConLecheX86.Prove.F9.Lp.K2 v ∧ kidsU v = [kid1 v, kid2 v]

/-- The arm of `lpu_go__let` (`letE`: the children at units `h + 2`, `h + 3`, `h + 6`). -/
def ArmLet (v : Node) : Prop :=
  Compound v ∧ ConLecheX86.Prove.F9.Lp.K1 v ∧ ConLecheX86.Prove.F9.Lp.K2 v ∧
    ConLecheX86.Prove.F9.Lp.isLet v = true ∧ kidsU v = [kid1 v, kid2 v, kid3 v]

/-- The arms of `lpu_go_m__fr` (`app`, `lam`, `forallE`: the children at units `h + 1`, `h + 2`). -/
def ArmC3 (v : Node) : Prop := Compound3 v ∧ kidsU v = [kid1 v, kid2 v]

variable [XHost]

/-- The entry's facts, kept at every cut. -/
def Ent (x : UArgs) (t : MachineData) : Prop :=
  UArgsOK x t ∧ lpuC.acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ RdOK t.regs.rsp.toBitVec 8

/-- The registers at a cut with nothing pushed. -/
def Fr0 (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rdi = t.regs.rdi

/-- The registers at a cut with three words pushed: `rbp` = the handle. -/
def Fr3 (x : UArgs) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.regs.rbx = t.regs.rbx ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.regs.rbp.toBitVec.toNat = x.h ∧ s.df = false ∧
    Kept t s

/-- The memory at a cut with nothing pushed (the region as at the entry). -/
def Mem0 (x : UArgs) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
    (UCells x x.D x.dw x.ws t.regs.rsp.toBitVec ∗ R)

/-- The memory at a cut with three words pushed (the caller's `rbp`, `r13`, `r12`), the region at `D`, `dw`, `ws`. -/
def Mem3 (x : UArgs) (R : SepProp) (ra : Int64) (t : MachineData) (D : List Handle) (dw : List (BitVec 32))
    (ws : List (BitVec 64)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    (UCells x D dw ws (t.regs.rsp.toBitVec - 24#64) ∗ R)

/-- The registers at a cut with the handle pushed: the callee-saved ones are the caller's. -/
def Fr1 (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64 ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s

/-- The memory at a cut with the handle pushed, the region at `D`, `dw`, `ws`. -/
def Mem1 (x : UArgs) (R : SepProp) (ra : Int64) (t : MachineData) (D : List Handle) (dw : List (BitVec 32))
    (ws : List (BitVec 64)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗
    (UCells x D dw ws (t.regs.rsp.toBitVec - 8#64) ∗ R)

/-- The cuts of `lpu.s`'s three entries. -/
inductive UCut
  /-- `lpu_go:` -/
  | entry
  /-- `lpu_go_set:` -/
  | eset
  /-- `lpu_go_m:` -/
  | em
  /-- the probe of a handle whose `hasLP` bit is set (`lpu_go__t`, also `lpu_go_set`'s jump target) -/
  | t
  /-- a node `v` whose slot does not hold it (`lpu_go_m__miss`, also `lpu_go_m`'s target) -/
  | miss (v : Node)
  /-- the dictionary scan of a level parameter `nm`, at entry `j` -/
  | scan (nm j : Nat)
  /-- the one child at unit `h + 3` of `v` -/
  | w1h (v : Node)
  /-- the one child at unit `h + 3` of an `fvar` or a `proj` `v`, nothing pushed -/
  | down (v : Node)
  /-- the one child at unit `h + 2` of `v` -/
  | w1l (v : Node)
  /-- the two children of a `max` or `imax` `v` -/
  | two (v : Node)
  /-- the three children of a `letE` `v`, nothing pushed -/
  | lett (v : Node)
  /-- a 12-byte node `v`, nothing pushed -/
  | c3 (v : Node)
  /-- the elements of a level list `us` from `j`, the region at `D`, `dw`, `ws` -/
  | lloop (us : List Handle) (j : Nat) (D : List Handle) (dw : List (BitVec 32)) (ws : List (BitVec 64))
  /-- the second child of a 12-byte node `v`, the region at `D`, `dw`, `ws` -/
  | k1 (v : Node) (D : List Handle) (dw : List (BitVec 32)) (ws : List (BitVec 64))
  /-- the put of a 12-byte node `v`'s mask, the region at `D`, `dw`, `ws` -/
  | put (v : Node) (D : List Handle) (dw : List (BitVec 32)) (ws : List (BitVec 64))
  /-- the put of another node `v`'s mask, the region at `D`, `dw`, `ws` -/
  | mark (v : Node) (D : List Handle) (dw : List (BitVec 32)) (ws : List (BitVec 64))

/-- The cut table. -/
def ucuts (x : UArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts UCut where
  lab
    | .entry => "lpu_go" | .eset => "lpu_go_set" | .em => "lpu_go_m" | .t => "lpu_go__t"
    | .miss _ => "lpu_go_m__miss" | .scan .. => "lpu_go__scan"
    | .w1h _ => "lpu_go__w1h" | .down _ => "lpu_go__down" | .w1l _ => "lpu_go__w1l" | .two _ => "lpu_go__two" | .lett _ => "lpu_go__let"
    | .c3 _ => "lpu_go_m__fr" | .lloop .. => "lpu_go__lloop" | .k1 .. => "lpu_go_m__k1" | .put .. => "lpu_go_m__put" | .mark .. => "lpu_go_m__mark"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧ UArgsOK x t ∧ lpuC.acc x t ∧
        t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ RdOK t.regs.rsp.toBitVec 8
    | .eset => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧ UArgsOK x t ∧ lpuC.acc x t ∧
        t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ RdOK t.regs.rsp.toBitVec 8 ∧ x.st.hasLP x.h = true
    | .em => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧ UArgsOK x t ∧ lpuC.acc x t ∧
        t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ RdOK t.regs.rsp.toBitVec 8 ∧ x.st.hasLP x.h = true ∧
        t.regs.rcx.toBitVec = uidx t.regs.rdi.toBitVec
    | .t => fun s => Fr0 t s ∧ Ent x t ∧ x.st.hasLP x.h = true ∧
        s.regs.rax.toBitVec = (x.us.getD x.h 0#32).setWidth 64
    | .miss v => fun s => Fr0 t s ∧ Ent x t ∧ x.st.node? x.h = some v ∧ x.st.hasLP x.h = true ∧
        s.regs.rax.toBitVec = (x.us.getD x.h 0#32).setWidth 64 ∧
        s.regs.rcx.toBitVec = uidx t.regs.rdi.toBitVec
    | .scan nm j => fun s => Fr0 t s ∧ Ent x t ∧ x.st.node? x.h = some (.l (.param nm)) ∧
        x.st.hasLP x.h = true ∧ nm < 2 ^ 32 ∧
        s.regs.rcx.toBitVec = uidx t.regs.rdi.toBitVec ∧ s.regs.rdx.toBitVec = BitVec.ofNat 64 nm ∧
        s.regs.r8.toBitVec = BitVec.ofNat 64 x.D.length ∧ s.regs.r9.toBitVec = BitVec.ofNat 64 j ∧
        j ≤ x.D.length ∧ ∀ (i : Nat) (hi : i < j), (hi' : i < x.D.length) → x.D[i] ≠ nm
    | .w1h v => fun s => Fr3 x t s ∧ Ent x t ∧ x.st.node? x.h = some v ∧ x.st.hasLP x.h = true ∧
        ArmW1H v ∧ s.regs.r12.toBitVec = uidx t.regs.rdi.toBitVec ∧
        s.regs.r13.toBitVec = 0#64
    | .w1l v => fun s => Fr3 x t s ∧ Ent x t ∧ x.st.node? x.h = some v ∧ x.st.hasLP x.h = true ∧
        ArmW1L v ∧ s.regs.r12.toBitVec = uidx t.regs.rdi.toBitVec ∧
        s.regs.r13.toBitVec = 0#64
    | .two v => fun s => Fr3 x t s ∧ Ent x t ∧ x.st.node? x.h = some v ∧ x.st.hasLP x.h = true ∧
        ArmTwo v ∧ s.regs.r12.toBitVec = uidx t.regs.rdi.toBitVec ∧
        s.regs.r13.toBitVec = 0#64
    | .down v => fun s => Fr0 t s ∧ Ent x t ∧ x.st.node? x.h = some v ∧ x.st.hasLP x.h = true ∧ ArmW1H v
    | .lett v => fun s => Fr0 t s ∧ Ent x t ∧ x.st.node? x.h = some v ∧ x.st.hasLP x.h = true ∧ ArmLet v
    | .c3 v => fun s => Fr0 t s ∧ Ent x t ∧ x.st.node? x.h = some v ∧ x.st.hasLP x.h = true ∧ ArmC3 v
    | .lloop us j D dw ws => fun s => Fr3 x t s ∧ Ent x t ∧ x.st.node? x.h = some (.ls us) ∧
        x.st.hasLP x.h = true ∧ s.regs.r12.toBitVec = BitVec.ofNat 64 j ∧ j ≤ us.length ∧
        UState x D dw ws ∧ Claim D (uAll x.U (us.take j)) s.regs.r13.toBitVec
    | .k1 v D dw ws => fun s => Fr1 t s ∧ Ent x t ∧ x.st.node? x.h = some v ∧ x.st.hasLP x.h = true ∧
        ArmC3 v ∧ UState x D dw ws ∧ Claim D (x.U (kid1 v)) s.regs.rax.toBitVec
    | .put v D dw ws => fun s => Fr1 t s ∧ Ent x t ∧ x.st.node? x.h = some v ∧ UState x D dw ws ∧ Claim D (x.U x.h) s.regs.rax.toBitVec
    | .mark v D dw ws => fun s => Fr3 x t s ∧ Ent x t ∧ x.st.node? x.h = some v ∧
        s.regs.r12.toBitVec = uidx t.regs.rdi.toBitVec ∧
        UState x D dw ws ∧ Claim D (x.U x.h) s.regs.r13.toBitVec
  mem
    | .entry | .eset | .em => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (lpuC.pre x t.noMem ∗ R))
    | .t | .miss _ | .scan .. | .c3 _ | .down _ | .lett _ => fun _ => SepProp.Satisfies (Mem0 x R ra t)
    | .w1h _ | .w1l _ | .two _ => fun _ => SepProp.Satisfies (Mem3 x R ra t x.D x.dw x.ws)
    | .lloop _ _ D dw ws | .mark _ D dw ws => fun _ => SepProp.Satisfies (Mem3 x R ra t D dw ws)
    | .k1 _ D dw ws | .put _ D dw ws => fun _ => SepProp.Satisfies (Mem1 x R ra t D dw ws)
  meas
    | .entry | .eset | .em => fun _ => 2 ^ 36
    | .t => fun _ => 2 ^ 35
    | .miss _ => fun _ => 2 ^ 34
    | .scan _ j => fun _ => 2 ^ 33 - j
    | .w1h _ | .w1l _ | .two _ | .lett _ | .down _ | .c3 _ => fun _ => 8
    | .lloop us j .. => fun _ => 2 + (us.length - j)
    | .k1 .. => fun _ => 4
    | .mark .. | .put .. => fun _ => 1

end ConLecheX86.Hand.Prove.Lpu
