import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.Prove.F7.IotaBModel
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Loop.Cuts
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F7.IotaB.Leaf.Guard
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB ConLecheX86.Prove.F7.IotaB.Leaf

open_if_ns ConLecheX86.F2.Prove.F7.IotaB.Leaf

variable [XHost]

/-! ## The frame and the state at the two call cuts -/

/-- The frame of `leaf_guard` above the state block, from the block's base `sb = rsp`: the return cell at
`sb + 4152`, the three saved registers, and the 8 bytes of padding at `sb + 4120` (the block itself is the
4120 bytes `[sb, sb + 4120)`). -/
def FrameG (ra : Int64) (t : MachineData) (sb : BitVec 64) : SepProp :=
  ((sb + 4152#64) ↦₆₄ ra.toBitVec) ∗ ((sb + 4144#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((sb + 4136#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((sb + 4128#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    memRegion (sb + 4120#64) 8

/-- **Nothing is live at `gen`**: every slot of the walk area is stamped below `gen`. What a generation bump
leaves (`StampsLe` before it, no wrap) and what `walk_wrap` leaves (every stamp `0`, `gen = 1`). -/
def AllDead (gen : BitVec 32) (ws : List (BitVec 64)) : Prop :=
  ∀ j, j < aSlots → (wGen ws j).toNat < gen.toNat

theorem AllDead.stampsLe {gen : BitVec 32} {ws : List (BitVec 64)} (h : AllDead gen ws) :
    StampsLe gen ws := fun j hj => Nat.le_of_lt (h j hj)

theorem AllDead.deadExcept {gen : BitVec 32} {ws : List (BitVec 64)} (h : AllDead gen ws) (k : Nat) :
    DeadExcept k gen ws := fun j hj _ => h j hj

/-- Nothing live at `gen` means no other kind has a live slot either. -/
theorem AllDead.liveFrom {gen gen' : BitVec 32} {ws' ws : List (BitVec 64)} (h : AllDead gen' ws')
    (k : Nat) (hk : k < 16) : LiveFrom k gen ws gen' ws' := by
  intro i hi hg
  refine absurd (congrArg BitVec.toNat hg) (Nat.ne_of_lt (h (kslot k i) ?_))
  show k * kSlots + i < aSlots
  unfold aSlots kSlots at *
  lia

/-- Nothing live at `gen` means the walk's PRE holds at every handle. -/
theorem AllDead.memoLE {gen : BitVec 32} {ws : List (BitVec 64)} (h : AllDead gen ws) (st : Store) (A : List Handle) (m : Bool)
    (b : Blk) (e : Nat) : MemoLE st A m b gen ws e := by
  intro i hi hg _
  refine absurd (congrArg BitVec.toNat hg) (Nat.ne_of_lt (h (kslot leafKind i) ?_))
  show leafKind * kSlots + i < aSlots
  unfold aSlots leafKind kSlots at *
  lia

/-- A kind other than `leafKind` is dead at `gen`, so the walk's "nothing live was lost" holds for it
whatever the caller's area was. -/
theorem deadExcept_liveFromNe {gen gen0 : BitVec 32} {ws ws0 : List (BitVec 64)}
    (h : DeadExcept leafKind gen ws) {k : Nat} (hk : k < 16) (hne : k ≠ leafKind) :
    LiveFrom k gen0 ws0 gen ws := by
  intro i hi hg
  refine absurd (congrArg BitVec.toNat hg) (Nat.ne_of_lt (h (kslot k i) ?_ ?_))
  · show k * kSlots + i < aSlots
    unfold aSlots kSlots at *
    lia
  · have e : kslot k i / kSlots = k := by
      show (k * kSlots + i) / kSlots = k
      rw [Nat.mul_comm, Nat.mul_add_div (by unfold kSlots; lia), Nat.div_eq_of_lt hi, Nat.add_zero]
    rw [e]
    exact hne

/-- Nothing live at `gen` means that nothing is marked. -/
theorem AllDead.marks {gen : BitVec 32} {ws : List (BitVec 64)} (h : AllDead gen ws) (st : Store) (base : Handle) :
    Marks st base gen ws := by
  intro i hi hg
  refine absurd (congrArg BitVec.toNat hg) (Nat.ne_of_lt (h (kslot leafKind i) ?_))
  show leafKind * kSlots + i < aSlots
  unfold aSlots leafKind kSlots at *
  lia

/-- What holds at every cut behind the frame: the registers that the caller gave or gets back, the stack. -/
def Com (x : GuardArgs) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 4152#64 ∧ s.df = false ∧ Kept t s ∧
    s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.regs.rbx.toBitVec.toNat = t.regs.rsi.toBitVec.toNat ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ x.lo.toNat + 4160 ≤ t.regs.rsp.toBitVec.toNat ∧
    StackArea x.lo t.regs.rsp.toBitVec ∧ leafGuardNC.args x t.noMem ∧ leafGuardNC.acc x t.noMem

/-- The walk area behind the look or a walk: only kind 12 may be live. -/
def Ar (gen : BitVec 32) (ws : List (BitVec 64)) : Prop :=
  ws.length = aWords ∧ StampsLe gen ws ∧ DeadExcept leafKind gen ws

theorem AllDead.ar {gen : BitVec 32} {ws : List (BitVec 64)} (h : AllDead gen ws) (hl : ws.length = aWords) : Ar gen ws :=
  ⟨hl, h.stampsLe, h.deadExcept _⟩

/-- A node that the look may mark: its leaves are all `base`'s. -/
def Good (st : Store) (base h : Handle) : Prop := (st.decodeE h).isSome = true ∧ Under st base h

/-- **The look's state**: `n` nodes wait in `F`, `i` of them are looked into; every one of them holds a free variable. -/
def LkR (x : GuardArgs) (t : MachineData) (gen : BitVec 32) (ws : List (BitVec 64)) (F : List (BitVec 32)) (i n : Nat)
    (s : MachineData) : Prop :=
  Com x t s ∧ s.regs.rbp.toBitVec.toNat = t.regs.rdi.toBitVec.toNat ∧ F.length = 1024 ∧ Ar gen ws ∧
    Marks x.st t.regs.rsi.toBitVec.toNat gen ws ∧ s.regs.r10.toBitVec = x.wbase ∧
    BitVec.setWidth 32 s.regs.r11.toBitVec = gen ∧ s.regs.r9.toBitVec = 11400714819323198485#64 ∧
    s.regs.rsi.toBitVec.toNat = i ∧ s.regs.rdx.toBitVec.toNat = n ∧ i ≤ n ∧ n < 16 ∧
    ∀ j, j < n → Good x.st t.regs.rsi.toBitVec.toNat (F.getD j 0#32).toNat ∧ x.st.hasFV (F.getD j 0#32).toNat = true

/-- One more child, or none (0). -/
def Next (x : GuardArgs) (t : MachineData) (q : Nat) (s : MachineData) : Prop :=
  s.regs.rdi.toBitVec.toNat = q ∧ (q = 0 ∨ Good x.st t.regs.rsi.toBitVec.toNat q)

/-! ## The cut table -/

inductive Cut
  /-- the entry -/
  | entry
  /-- `leaf_guard__run1`: nothing is marked, the count is 0 -/
  | run1 (gen : BitVec 32) (ws : List (BitVec 64)) (F : List (BitVec 32))
  /-- the node `e` is to be marked, `q` (or none) behind it -/
  | put (gen : BitVec 32) (ws : List (BitVec 64)) (F : List (BitVec 32)) (e q i n : Nat)
  /-- `e` holds a free variable and is not marked -/
  | new (gen : BitVec 32) (ws : List (BitVec 64)) (F : List (BitVec 32)) (e q i n : Nat)
  /-- on to `q`, or to the next waiting node -/
  | second (gen : BitVec 32) (ws : List (BitVec 64)) (F : List (BitVec 32)) (q i n : Nat)
  /-- the next waiting node -/
  | look (gen : BitVec 32) (ws : List (BitVec 64)) (F : List (BitVec 32)) (i n : Nat)
  /-- a waiting node `h` that is a `let` (tag 8) or a projection (tag 11) -/
  | more (gen : BitVec 32) (ws : List (BitVec 64)) (F : List (BitVec 32)) (h T i n : Nat)
  /-- a waiting node `h` whose unit `h + 3` is the child `c` -/
  | fvar (gen : BitVec 32) (ws : List (BitVec 64)) (F : List (BitVec 32)) (h c q i n : Nat)
  /-- `leaf_guard__walk1`: the marked nodes' leaves are `base`'s -/
  | walk1 (gen : BitVec 32) (ws : List (BitVec 64)) (F : List (BitVec 32))
  /-- `leaf_guard__run2`: the block holds leaves of `fab`, at least one, and every one that is not known to be `base`'s; nothing is marked -/
  | run2 (gen : BitVec 32) (ws : List (BitVec 64)) (b : Blk)
  /-- `leaf_guard__out`: the answer `v` is in `rax` -/
  | out (gen : BitVec 32) (ws : List (BitVec 64)) (F : List (BitVec 32)) (v : Bool)

/-- The memory at a cut behind the frame. -/
def GMem (x : GuardArgs) (R : SepProp) (ra : Int64) (t : MachineData) (m : Bool) (gen : BitVec 32) (ws : List (BitVec 64)) (b : Blk)
    (sb : BitVec 64) : SepProp :=
  FrameG ra t sb ∗ ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us) ∗ WalkCells t.regs.r14.toBitVec x.lim gen x.wbase ws ∗
    BlkCells sb m b ∗ memRegion x.lo (sb.toNat - x.lo.toNat)) ∗ R

omit [XHost] in
/-- The count's word and the 16 bytes above it as 24 free bytes. -/
theorem blk_free (sb : BitVec 64) : memRegion (sb + 4096#64) 24 = memRegion (sb + 4096#64) 8 ∗ memRegion (sb + 4104#64) 16 := by
  rw [show (24 : Nat) = 8 + 16 from rfl, memRegion_split (sb + 4096#64) 8 16 (by decide),
    show sb + 4096#64 + BitVec.ofNat 64 8 = sb + 4104#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-- What is left to do for one more child. -/
def left (q : Nat) : Nat := if q = 0 then 10 else 20

def cuts (x : GuardArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "leaf_guard"
    | .run1 .. => "leaf_guard__run1"
    | .put .. => "leaf_guard__put"
    | .new .. => "leaf_guard__new"
    | .second .. => "leaf_guard__second"
    | .look .. => "leaf_guard__look"
    | .more .. => "leaf_guard__more"
    | .fvar .. => "leaf_guard__fvar"
    | .walk1 .. => "leaf_guard__walk1"
    | .run2 .. => "leaf_guard__run2"
    | .out .. => "leaf_guard__out"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ leafGuardNC.args x s ∧ leafGuardNC.acc x s ∧
        StackAt 0 s.regs.rsp.toBitVec
    | .run1 gen ws F => fun s => Com x t s ∧ s.regs.rbp.toBitVec.toNat = t.regs.rdi.toBitVec.toNat ∧ F.length = 1024 ∧
        ws.length = aWords ∧ AllDead gen ws
    | .put gen ws F e q i n => fun s => LkR x t gen ws F i n s ∧ Next x t q s ∧ s.regs.r8.toBitVec.toNat = e ∧
        Good x.st t.regs.rsi.toBitVec.toNat e
    | .new gen ws F e q i n => fun s => LkR x t gen ws F i n s ∧ Next x t q s ∧ s.regs.r8.toBitVec.toNat = e ∧
        Good x.st t.regs.rsi.toBitVec.toNat e ∧ x.st.hasFV e = true ∧
        s.regs.rcx.toBitVec = BitVec.ofNat 64 (16 * slotOf (BitVec.ofNat 64 e))
    | .second gen ws F q i n => fun s => LkR x t gen ws F i n s ∧ Next x t q s
    | .look gen ws F i n => fun s => LkR x t gen ws F i n s ∧ s.regs.rdi.toBitVec.toNat = 0
    | .more gen ws F h T i n => fun s => LkR x t gen ws F i n s ∧ s.regs.rdi.toBitVec.toNat = 0 ∧
        s.regs.rcx.toBitVec.toNat = h ∧ h < 2 ^ 32 ∧ BitVec.setWidth 32 s.regs.rax.toBitVec = BitVec.ofNat 32 T ∧
        h + 4 ≤ x.img.us.length ∧ (∃ c, x.img.us.getD (h + 3) 0 = BitVec.ofNat 32 c ∧ Good x.st t.regs.rsi.toBitVec.toNat c) ∧
        (T = 11 ∨ T = 8 ∧ h + 8 ≤ x.img.us.length ∧
          ∃ b, x.img.us.getD (h + 6) 0 = BitVec.ofNat 32 b ∧ Good x.st t.regs.rsi.toBitVec.toNat b)
    | .fvar gen ws F h c q i n => fun s => LkR x t gen ws F i n s ∧ Next x t q s ∧
        s.regs.rcx.toBitVec.toNat = h ∧ h < 2 ^ 32 ∧ h + 4 ≤ x.img.us.length ∧
        x.img.us.getD (h + 3) 0 = BitVec.ofNat 32 c ∧ Good x.st t.regs.rsi.toBitVec.toNat c
    | .walk1 gen ws F => fun s => Com x t s ∧ s.regs.rbp.toBitVec.toNat = t.regs.rdi.toBitVec.toNat ∧ F.length = 1024 ∧
        Ar gen ws ∧ Marks x.st t.regs.rsi.toBitVec.toNat gen ws ∧ s.regs.r10.toBitVec = x.wbase ∧
        BitVec.setWidth 32 s.regs.r11.toBitVec = gen
    | .run2 gen ws b => fun s => Com x t s ∧ BlkOK true b ∧ ws.length = aWords ∧ AllDead gen ws ∧ 0 < b.c ∧
        (∀ l ∈ b.cs, l ∈ Lf x.st t.regs.rdi.toBitVec.toNat) ∧
        Done (Lf x.st t.regs.rsi.toBitVec.toNat) false b (Lf x.st t.regs.rdi.toBitVec.toNat)
    | .out gen ws F v => fun s => Com x t s ∧ F.length = 1024 ∧ Ar gen ws ∧ s.regs.rax.toBitVec.toNat = v.toNat ∧
        leafGuardS x.st t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat = some v
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (leafGuardNC.pre x t.noMem ∗ R))
    | .run1 gen ws F => fun s => SepProp.Satisfies (GMem x R ra t false gen ws ⟨F, 0⟩ s.regs.rsp.toBitVec)
    | .put gen ws F .. => fun s => SepProp.Satisfies (GMem x R ra t false gen ws ⟨F, 0⟩ s.regs.rsp.toBitVec)
    | .new gen ws F .. => fun s => SepProp.Satisfies (GMem x R ra t false gen ws ⟨F, 0⟩ s.regs.rsp.toBitVec)
    | .second gen ws F .. => fun s => SepProp.Satisfies (GMem x R ra t false gen ws ⟨F, 0⟩ s.regs.rsp.toBitVec)
    | .look gen ws F .. => fun s => SepProp.Satisfies (GMem x R ra t false gen ws ⟨F, 0⟩ s.regs.rsp.toBitVec)
    | .more gen ws F .. => fun s => SepProp.Satisfies (GMem x R ra t false gen ws ⟨F, 0⟩ s.regs.rsp.toBitVec)
    | .fvar gen ws F .. => fun s => SepProp.Satisfies (GMem x R ra t false gen ws ⟨F, 0⟩ s.regs.rsp.toBitVec)
    | .walk1 gen ws F => fun s => SepProp.Satisfies (GMem x R ra t false gen ws ⟨F, 0⟩ s.regs.rsp.toBitVec)
    | .run2 gen ws b => fun s => SepProp.Satisfies (GMem x R ra t false gen ws b s.regs.rsp.toBitVec)
    | .out gen ws F _ => fun s => SepProp.Satisfies (GMem x R ra t true gen ws ⟨F, 0⟩ s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 4000
    | .run1 .. => fun _ => 3000
    | .put _ _ _ _ q i _ => fun _ => 100 * (16 - i) + left q + 3
    | .new _ _ _ _ q i _ => fun _ => 100 * (16 - i) + left q + 2
    | .second _ _ _ q i _ => fun _ => 100 * (16 - i) + left q + 1
    | .look _ _ _ i _ => fun _ => 100 * (16 - i) + 5
    | .more _ _ _ _ _ i _ => fun _ => 100 * (16 - i) + 40
    | .fvar _ _ _ _ _ _ i _ => fun _ => 100 * (16 - i) + 30
    | .walk1 .. => fun _ => 2
    | .run2 .. => fun _ => 1
    | .out .. => fun _ => 0

end ConLecheX86.F2.Prove.F7.IotaB.Leaf.Guard
