import ConLecheX86.F2.Prove.F7.LeafGo
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc Place IsPlace oWn wnWords wnSlots keyP)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Same SeenLE KeepA ParS putK Has)
open ConLecheX86.F2.Prove.F11 (KWalkCells)

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F7.IotaB.LeafGoProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

open ConLecheX86.Prove.F7.IotaB.Leaf
open ConLecheX86.F2.Prove.F7.IotaB.Leaf

/-! ## The cut table -/

inductive Cut2
  | entry
  | enter (c1 : NumSt) (i : Place)
  | over (j : Nat)
  | inq (c1 : NumSt) (i : Place) (j : Nat)
  | two (c1 : NumSt) (f a : Nat)
  | lt (c1 : NumSt) (ty w b : Nat)
  | proj (c1 : NumSt) (e' : Nat)
  | fvar (c1 : NumSt) (i ty : Nat)
  | scan0 (c1 : NumSt) (i ty j : Nat)
  | app (c1 : NumSt) (i ty : Nat)
  | type (c1 : NumSt) (i ty : Nat) (b1 : Blk)
  | out (b' : Blk) (c' : NumSt)

variable [XHost]

structure ToMark (x : GoArgs) (c1 : NumSt) (i : Place) : Prop where
  ok : NumOK c1
  same : Same x.c c1
  seen : SeenLE (DoneAt x.st x.A x.m x.b) x.c.num c1 x.e
  keep : KeepA x.c.num x.c c1 x.e
  place : IsPlace i

omit [XHost] in
theorem ToMark.put {x : GoArgs} {c1 : NumSt} {i : Place} (h : ToMark x c1 i) (h1 : 1 ≤ x.c.num) (he : x.e < 2 ^ 32) (r : BitVec 32) : PSt x x.b (putK c1 i (keyP x.e 0 x.c.num) r) :=
  PSt.put h.ok h.same h.seen h.keep h1 he h.place r

/-- `Static` without the stack guard's fact: what holds at `leaf_go__enter`, whose first step is the guard. -/
abbrev Static0 (N : Nat) (x : GoArgs) (t : MachineData) : Prop :=
  (leafGoC N).args x t.noMem ∧ (leafGoC N).acc x t.noMem ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    x.st.hasFV x.e = true

abbrev AtNode (N : Nat) (x : GoArgs) (t s : MachineData) (c1 : NumSt) (i : Place) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ Static0 N x t ∧ s.regs.rdi.toBitVec.toNat = x.e ∧
    s.regs.rcx.toBitVec = i.off ∧ s.regs.rdx.toBitVec = keyP x.e 0 x.c.num ∧ ToMark x c1 i

def cuts2 (N : Nat) (x : GoArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut2 where
  lab
    | .entry => "leaf_go" | .enter .. => "leaf_go__enter" | .over _ => "leaf_go__over" | .inq .. => "leaf_go__in" | .two .. => "leaf_go__two" | .lt .. => "leaf_go__let"
    | .proj .. => "leaf_go__proj"
    | .fvar .. => "leaf_go__fvar" | .app .. => "leaf_go__append" | .scan0 .. => "leaf_go__scan0"
    | .type .. => "leaf_go__type" | .out .. => "leaf_go__out"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧
        Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (leafGoC N).args x s.noMem ∧ (leafGoC N).acc x s.noMem
    | .enter c1 i => fun s => AtNode N x t s c1 i ∧ s.regs.rax.toBitVec = hdrAt x.img.us x.e
    | .over j => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ Static0 N x t ∧ s.regs.rdi.toBitVec.toNat = x.e ∧
        s.regs.rdx.toBitVec = keyP x.e 0 x.c.num ∧ j < wnSlots ∧ s.regs.rcx.toBitVec = (Place.own j).off
    | .inq c1 i j => fun s => AtNode N x t s c1 i ∧ s.regs.r10.toBitVec = x.wb + BitVec.ofNat 64 (16 * j) ∧
        ∀ k, k < j → qKey x.ws k ≠ 0#64
    | .two c1 f a => fun s => ArmRegs x t s ∧ Static N x t ∧ PSt x x.b c1 ∧
        (∃ v, x.st.viewE? x.e = some v ∧ ConLecheX86.Prove.Kept.Fresh.Bin v f a) ∧ f < x.e ∧ a < x.e ∧
        (x.st.decodeE f).isSome ∧ (x.st.decodeE a).isSome ∧
        (x.img.us.getD (x.e + 1) 0 = BitVec.ofNat 32 f ∧ x.img.us.getD (x.e + 2) 0 = BitVec.ofNat 32 a)
    | .lt c1 ty w b => fun s => ArmRegs x t s ∧ Static N x t ∧ PSt x x.b c1 ∧ x.st.viewE? x.e = some (.letE ty w b) ∧
        ty < x.e ∧ w < x.e ∧ b < x.e ∧ (x.st.decodeE ty).isSome ∧ (x.st.decodeE w).isSome ∧
        (x.st.decodeE b).isSome ∧ u64At x.img.us (x.e + 2) = pack ty w ∧ u64At x.img.us (x.e + 6) = pack b 0
    | .proj c1 e' => fun s => ArmRegs x t s ∧ Static N x t ∧ PSt x x.b c1 ∧ (∃ sn i, x.st.viewE? x.e = some (.proj sn i e') ∧
        u64At x.img.us (x.e + 2) = pack sn e' ∧ sn < 2 ^ 32) ∧ e' < x.e ∧ (x.st.decodeE e').isSome
    | .fvar c1 i ty => fun s => ArmRegs x t s ∧ Static N x t ∧ PSt x x.b c1 ∧ FvarFacts x i ty
    | .scan0 c1 i ty j => fun s => ArmRegs x t s ∧ Static N x t ∧ PSt x x.b c1 ∧ FvarFacts x i ty ∧ x.m = false ∧
        s.regs.rcx.toBitVec.toNat = j ∧ s.regs.r8.toBitVec.toNat = x.b.c ∧ j < x.b.c ∧
        ∀ k, k < j → (x.b.F.getD k 0#32).toNat ≠ x.e
    | .app c1 i ty => fun s => ArmRegs x t s ∧ Static N x t ∧ PSt x x.b c1 ∧ FvarFacts x i ty ∧ x.m = false ∧
        s.regs.r8.toBitVec.toNat = x.b.c ∧ ∀ k, k < x.b.c → (x.b.F.getD k 0#32).toNat ≠ x.e
    | .type c1 i ty b1 => fun s => ArmRegs x t s ∧ Static N x t ∧ PSt x b1 c1 ∧ FvarFacts x i ty ∧ BlkOK x.m b1 ∧
        ConLecheX86.Prove.F7.IotaB.Leaf.Grows x.m x.b b1 [x.e] ∧ Done x.A x.m b1 [x.e]
    | .out b' c' => fun s => ArmRegs x t s ∧ Static N x t ∧ GoPost x b' c'
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((leafGoC N).pre x t.noMem ∗ R))
    | .over _ => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec x.c x.b ∗ FrQ x t R))
    | .enter c1 _ | .inq c1 _ _ => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (GoMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rsp.toBitVec c1 x.b ∗ FrQ x t R))
    | .type c1 _ _ b1 => fun _ => SepProp.Satisfies (ArmMem x (FrQ x t R) ra t b1 c1)
    | .out b' c' => fun _ => SepProp.Satisfies (ArmMem x (FrQ x t R) ra t b' c')
    | .two c1 _ _ | .lt c1 _ _ _ | .proj c1 _ | .fvar c1 _ _ | .scan0 c1 _ _ _ | .app c1 _ _ => fun _ => SepProp.Satisfies (ArmMem x (FrQ x t R) ra t x.b c1)
  meas
    | .entry => fun _ => 6000
    | .enter .. => fun _ => 5000
    | .over _ => fun _ => 5500
    | .inq _ _ j => fun _ => 5100 - j
    | .fvar .. => fun _ => 4000
    | .scan0 _ _ _ j => fun _ => 2000 + (1024 - j)
    | .app .. => fun _ => 1900
    | .out .. => fun _ => 1
    | _ => fun _ => 100

end ConLecheX86.F2.Prove.F7.IotaB.LeafGoProof
