import ConLecheX86.F2.Prove.F11.Blk.CGCode
import ConLecheX86.F2.Prove.F11.Blk.CGModel
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Blk.CGCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 ibAllocC AllocArgs)
open_if_ns ConLecheX86.Prove.F11.G0
open_if_ns ConLecheX86.F2.Prove.F11.G0

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove.F11.Blk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk

variable {σ : Type} [IndCtx σ]

/-- The W_IB top after the member array. -/
abbrev top2 (x : CGArgs σ) : BitVec 64 := x.top + BitVec.ofNat 64 (round8 (4 * x.nC))

/-- The member codes of the first `j` constructors, as the array's u32 cells. -/
def cgCodes32 (x : CGArgs σ) (j : Nat) : List (BitVec 32) := (List.range j).map fun i => BitVec.ofNat 32 (x.code i)

/-- The pad after the member array. -/
abbrev Pad (x : CGArgs σ) : SepProp :=
  memRegion (x.top + BitVec.ofNat 64 (4 * x.nC)) (round8 (4 * x.nC) - 4 * x.nC)

/-- The memory the call reads (the arena at `B`, the SHAPE header at `P`, ...): `CGMem` with the header's address
a parameter. -/
abbrev Mem0 (x : CGArgs σ) (B S P : BitVec 64) (hdr ms : List (BitVec 64)) : SepProp :=
  (X86WP.Heap.pointsToWords32 B x.img.us) ∗ (P ↦₆₄* hdr) ∗ (x.msA ↦₆₄* ms) ∗ IbList x.nmA x.nms ∗ ((S + 1112#64) ↦₆₄ᵣ x.bb) ∗
    (x.bb ↦₆₄ᵣ* x.bw)

/-- The frame at the stack pointer `sp` (`T - 56`): the return address, the four saved registers, the slots
(names, member array, constructor count), the callee's return cell, the rest of the stack area. -/
abbrev Frame (x : CGArgs σ) (t : MachineData) (ra : Int64) (sp : BitVec 64) : SepProp :=
  ((sp + 56#64) ↦₆₄ ra.toBitVec) ∗ ((sp + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((sp + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((sp + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((sp + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((sp + 16#64) ↦₆₄ BitVec.ofNat 64 x.nC) ∗
    ((sp + 8#64) ↦₆₄ x.top) ∗ (sp ↦₆₄ x.nmA) ∗ memRegion (sp - 8#64) 8 ∗
    memRegion x.lo ((sp - 8#64).toNat - x.lo.toNat)

/-- Pass 1's body after `j` constructors. -/
abbrev Body1 (x : CGArgs σ) (B S P : BitVec 64) (j : Nat) : SepProp :=
  Mem0 x B S P x.hdr x.ms ∗ memRegion x.csA (24 * x.nC) ∗ IbRoom S x.base (top2 x) x.lim ∗
    IbList x.top (cgCodes32 x j) ∗ memRegion (x.top + BitVec.ofNat 64 (4 * j)) (4 * (x.nC - j)) ∗ Pad x

/-- Pass 2's body: MS words `ms`, CS words `cs` (`c` entries), the rest of the CS room. -/
abbrev Body2 (x : CGArgs σ) (B S P : BitVec 64) (ms cs : List (BitVec 64)) (c : Nat) : SepProp :=
  Mem0 x B S P x.hdr ms ∗ (x.csA ↦₆₄* cs) ∗ memRegion (x.csA + BitVec.ofNat 64 (24 * c)) (24 * (x.nC - c)) ∗
    IbRoom S x.base (top2 x) x.lim ∗ IbList x.top (cgCodes32 x x.nC) ∗ Pad x

/-- The MS words inside group `m`'s pass: MS_CTOR0[m] written. -/
def msMid (x : CGArgs σ) (m : Nat) : List (BitVec 64) :=
  (cgMsDone x m).set (5 * m + 2) (putW (x.ms.getD (5 * m + 2) 0) 0 .W32 (BitVec.ofNat 32 (x.ctor0 m)))

/-- The head the walk reaches for constructor `j`: the application head of its type's body after `nP + nF`
binders (`none`: fewer binders). -/
def cgHeadOf (x : CGArgs σ) (j : Nat) : Option Handle :=
  (cgStripP (IndCtx.store x.s) (x.nP + (x.ctors.getD j default).2) (x.ctors.getD j default).1.type).map
    (cgAppFnP (IndCtx.store x.s))

variable [XHost]

/-- The facts every cut after the prologue keeps. -/
def PreC (x : CGArgs σ) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    s.regs.rbx.toBitVec = x.p ∧ CGOK x ∧ x.lo.toNat + 64 ≤ t.regs.rsp.toBitVec.toNat ∧
    (ctorGroupsC σ).acc x t.noMem ∧ 4 * x.nC ≤ x.lim.toNat - x.top.toNat

/-- Pass 1's registers at constructor `j = r13`. -/
def Pre1 (x : CGArgs σ) (t s : MachineData) : Prop :=
  PreC x t s ∧ s.regs.r13.toBitVec.toNat ≤ x.nC ∧
    s.regs.r12.toBitVec = x.bb + BitVec.ofNat 64 (8 * x.recW s.regs.r13.toBitVec.toNat)

/-- The table. -/
def cuts (x : CGArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts ConLecheX86.Prove.F11.Blk.Cut where
  lab
    | .entry => "ib_ctor_groups" | .p1 => "ib_ctor_groups__p1" | .head => "ib_ctor_groups__head"
    | .find => "ib_ctor_groups__find" | .st => "ib_ctor_groups__store" | .m => "ib_ctor_groups__m"
    | .j => "ib_ctor_groups__j"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ctorGroupsC σ).args x s ∧ (ctorGroupsC σ).acc x s ∧
        StackAt 0 s.regs.rsp.toBitVec
    | .p1 => fun s => Pre1 x t s
    | .head => fun s => Pre1 x t s ∧ s.regs.r13.toBitVec.toNat < x.nC ∧ x.k ≠ 1 ∧
        ((IndCtx.store x.s).viewE? s.regs.rax.toBitVec.toNat).isSome ∧
        cgHeadOf x s.regs.r13.toBitVec.toNat = some (cgAppFnP (IndCtx.store x.s) s.regs.rax.toBitVec.toNat)
    | .find => fun s => Pre1 x t s ∧ s.regs.r13.toBitVec.toNat < x.nC ∧ x.k ≠ 1 ∧
        cgHeadOf x s.regs.r13.toBitVec.toNat = some s.regs.rax.toBitVec.toNat ∧
        (IndCtx.store x.s).viewE? s.regs.rax.toBitVec.toNat = some (.const s.regs.rdx.toBitVec.toNat x.lvls) ∧
        s.regs.rsi.toBitVec = x.nmA ∧ s.regs.rcx.toBitVec.toNat ≤ x.k ∧
        ∀ i, i < s.regs.rcx.toBitVec.toNat → x.names.getD i 0 ≠ s.regs.rdx.toBitVec.toNat
    | .st => fun s => Pre1 x t s ∧ s.regs.r13.toBitVec.toNat < x.nC ∧
        s.regs.rax.toBitVec.toNat = x.code s.regs.r13.toBitVec.toNat
    | .m => fun s => PreC x t s ∧ s.regs.rbp.toBitVec.toNat ≤ x.k ∧
        s.regs.r13.toBitVec.toNat = x.ctor0 s.regs.rbp.toBitVec.toNat ∧
        s.regs.r12.toBitVec = x.csA + BitVec.ofNat 64 (24 * x.ctor0 s.regs.rbp.toBitVec.toNat) ∧
        s.regs.r11.toBitVec = x.msA + BitVec.ofNat 64 (40 * s.regs.rbp.toBitVec.toNat)
    | .j => fun s => PreC x t s ∧ s.regs.rbp.toBitVec.toNat < x.k ∧ s.regs.r9.toBitVec.toNat ≤ x.nC ∧
        s.regs.r13.toBitVec.toNat = x.ctor0 s.regs.rbp.toBitVec.toNat +
          cgCnt x s.regs.rbp.toBitVec.toNat s.regs.r9.toBitVec.toNat ∧
        s.regs.r12.toBitVec = x.csA + BitVec.ofNat 64 (24 * (x.ctor0 s.regs.rbp.toBitVec.toNat +
          cgCnt x s.regs.rbp.toBitVec.toNat s.regs.r9.toBitVec.toNat)) ∧
        s.regs.r11.toBitVec = x.msA + BitVec.ofNat 64 (40 * s.regs.rbp.toBitVec.toNat) ∧
        s.regs.r10.toBitVec = x.bb + BitVec.ofNat 64 (8 * x.recW s.regs.r9.toBitVec.toNat) ∧
        s.regs.r8.toBitVec = x.top
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((ctorGroupsC σ).pre x t.noMem ∗ R))
    | .p1 | .head | .find | .st => fun s => SepProp.Satisfies (Frame x t ra s.regs.rsp.toBitVec ∗
        (Body1 x s.regs.r15.toBitVec s.regs.r14.toBitVec s.regs.rbx.toBitVec s.regs.r13.toBitVec.toNat ∗ R))
    | .m => fun s => SepProp.Satisfies (Frame x t ra s.regs.rsp.toBitVec ∗
        (Body2 x s.regs.r15.toBitVec s.regs.r14.toBitVec s.regs.rbx.toBitVec (cgMsDone x s.regs.rbp.toBitVec.toNat)
          (cgCsDone x s.regs.rbp.toBitVec.toNat 0) (x.ctor0 s.regs.rbp.toBitVec.toNat) ∗ R))
    | .j => fun s => SepProp.Satisfies (Frame x t ra s.regs.rsp.toBitVec ∗
        (Body2 x s.regs.r15.toBitVec s.regs.r14.toBitVec s.regs.rbx.toBitVec (msMid x s.regs.rbp.toBitVec.toNat)
          (cgCsDone x s.regs.rbp.toBitVec.toNat s.regs.r9.toBitVec.toNat)
          (x.ctor0 s.regs.rbp.toBitVec.toNat + cgCnt x s.regs.rbp.toBitVec.toNat s.regs.r9.toBitVec.toNat) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 80
    | .p1 => fun s => ConLecheX86.Prove.F11.Blk.W1 * (x.nC - s.regs.r13.toBitVec.toNat) + (ConLecheX86.Prove.F11.Blk.W1 - 1)
    | .head => fun s => ConLecheX86.Prove.F11.Blk.W1 * (x.nC - s.regs.r13.toBitVec.toNat) + 2 ^ 33 + s.regs.rax.toBitVec.toNat
    | .find => fun s => ConLecheX86.Prove.F11.Blk.W1 * (x.nC - s.regs.r13.toBitVec.toNat) + 2 + (x.k - s.regs.rcx.toBitVec.toNat)
    | .st => fun s => ConLecheX86.Prove.F11.Blk.W1 * (x.nC - s.regs.r13.toBitVec.toNat) + 1
    | .m => fun s => (x.k - s.regs.rbp.toBitVec.toNat) * 2 ^ 17 + (2 ^ 17 - 1)
    | .j => fun s => (x.k - s.regs.rbp.toBitVec.toNat) * 2 ^ 17 + (x.nC - s.regs.r9.toBitVec.toNat)

end ConLecheX86.F2.Prove.F11.Blk
