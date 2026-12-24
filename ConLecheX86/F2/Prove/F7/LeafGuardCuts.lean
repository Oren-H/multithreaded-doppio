import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Prove.F11.ViewK
import ConLecheX86.F2.Prove.F7.LeafQueue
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
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK Place IsPlace keyP numW)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Memo Says putK)
open ConLecheX86.F2.Prove.F11 (KWalkCells KDoorAfter)

variable [XHost]

/-! ## The frame and the state at the two call cuts -/

def FrameG (ra : Int64) (t : MachineData) (sb : BitVec 64) : SepProp :=
  ((sb + 4152#64) ↦₆₄ ra.toBitVec) ∗ ((sb + 4144#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((sb + 4136#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((sb + 4128#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((sb + 4120#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((sb + 4112#64) ↦₃₂ BitVec.setWidth 32 t.regs.rsi.toBitVec) ∗ ((sb + 4108#64) ↦₃₂ BitVec.setWidth 32 t.regs.rdi.toBitVec) ∗
    memRegion (sb + 4104#64) 4 ∗ memRegion (sb + 4116#64) 4

omit [XHost] in
def Fresh (c : NumSt) : Prop := ∀ P : Nat → Nat → BitVec 32 → Prop, Memo (Says (2 ^ 32) 65535 c.num P) c.num c

omit [XHost] in
def Marks (st : Store) (base : Handle) (c : NumSt) : Prop := Memo (Says (2 ^ 32) 65535 c.num fun e _ _ => Under st base e) c.num c

omit [XHost] in
theorem Fresh.marks {c : NumSt} (h : Fresh c) (st : Store) (base : Handle) : Marks st base c := h _

omit [XHost] in
theorem Marks.put {st : Store} {base : Handle} {c : NumSt} (h : Marks st base c) {i : Place} (hi : IsPlace i) {e : Nat} (he : e < 2 ^ 32) (hu : Under st base e) (r : BitVec 32) :
    Marks st base (putK c i (keyP e 0 c.num) r) := by
  unfold Marks
  rw [ConLecheX86.F2.Prove.Walk.Wn.Key.putK_num]
  exact ConLecheX86.F2.Prove.Walk.Wn.Key.Memo.put h hi (ConLecheX86.F2.Prove.Walk.Wn.keyP_of he (Nat.zero_le _) h.pos h.lt)
    (ConLecheX86.F2.Prove.Walk.Wn.Key.Says.mkP he (Nat.zero_le _) h.pos h.lt hu)

omit [XHost] in
theorem doorAfter_put {c0 c : NumSt} (h : KDoorAfter c0 c) {st : Store} {base : Handle} (hm : Marks st base c) {i : Place} (hi : IsPlace i) {e : Nat} (he : e < 2 ^ 32) (r : BitVec 32) :
    KDoorAfter c0 (putK c i (keyP e 0 c.num) r) :=
  ConLecheX86.F2.Prove.Walk.Wn.Key.numOK_putK h hi (ConLecheX86.F2.Prove.Walk.Wn.keyP_of he (Nat.zero_le _) hm.pos hm.lt).1 r

omit [XHost] in
abbrev keyBase (N : Nat) : BitVec 64 := BitVec.setWidth 64 (numW N) <<< 32

/-- What holds at every cut behind the frame: the registers that the caller gave or gets back, the stack. -/
def Com (x : GuardArgs) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 4152#64 ∧ s.df = false ∧ Kept t s ∧
    s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.regs.rbx.toBitVec.toNat = t.regs.rsi.toBitVec.toNat ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ x.lo.toNat + 4232 ≤ t.regs.rsp.toBitVec.toNat ∧
    StackArea x.lo t.regs.rsp.toBitVec ∧ leafGuardNC.args x t.noMem ∧ leafGuardNC.acc x t.noMem

/-- A node that the look may mark: its leaves are all `base`'s. -/
def Good (st : Store) (base h : Handle) : Prop := (st.decodeE h).isSome = true ∧ Under st base h

def LkR (x : GuardArgs) (t : MachineData) (c : NumSt) (ws : List (BitVec 64)) (F : List (BitVec 32)) (i n : Nat) (s : MachineData) : Prop :=
  Com x t s ∧ s.regs.rbp.toBitVec.toNat = t.regs.rdi.toBitVec.toNat ∧ F.length = 1024 ∧ KDoorAfter x.nst c ∧
    Marks x.st t.regs.rsi.toBitVec.toNat c ∧ QKept x.mws ws ∧ s.regs.r10.toBitVec = x.wbase ∧ s.regs.r11.toBitVec = keyBase c.num ∧
    s.regs.rsi.toBitVec.toNat = i ∧ s.regs.rdx.toBitVec.toNat = n ∧ i ≤ n ∧ n < 16 ∧
    QHas ws n fun e => Good x.st t.regs.rsi.toBitVec.toNat e ∧ x.st.hasFV e = true

/-- One more child, or none (0). -/
def Next (x : GuardArgs) (t : MachineData) (q : Nat) (s : MachineData) : Prop :=
  s.regs.rdi.toBitVec.toNat = q ∧ (q = 0 ∨ Good x.st t.regs.rsi.toBitVec.toNat q)

/-! ## The cut table -/

inductive Cut
  /-- the entry -/
  | entry
  /-- `leaf_guard__run1`: nothing is marked, the count is 0 -/
  | run1 (c : NumSt) (ws : List (BitVec 64)) (F : List (BitVec 32))
  /-- the node `e` is to be marked, `q` (or none) behind it -/
  | put (c : NumSt) (ws : List (BitVec 64)) (F : List (BitVec 32)) (e q i n : Nat)
  | scan (c : NumSt) (ws : List (BitVec 64)) (F : List (BitVec 32)) (e q i n j : Nat)
  | new (c : NumSt) (ws : List (BitVec 64)) (F : List (BitVec 32)) (e q i n : Nat)
  /-- on to `q`, or to the next waiting node -/
  | second (c : NumSt) (ws : List (BitVec 64)) (F : List (BitVec 32)) (q i n : Nat)
  /-- the next waiting node -/
  | look (c : NumSt) (ws : List (BitVec 64)) (F : List (BitVec 32)) (i n : Nat)
  /-- a waiting node `h` that is a `let` (tag 8) or a projection (tag 11) -/
  | more (c : NumSt) (ws : List (BitVec 64)) (F : List (BitVec 32)) (h T i n : Nat)
  | fvar (c : NumSt) (ws : List (BitVec 64)) (F : List (BitVec 32)) (h u q i n : Nat)
  /-- `leaf_guard__walk1`: the marked nodes' leaves are `base`'s -/
  | walk1 (c : NumSt) (ws : List (BitVec 64)) (F : List (BitVec 32))
  /-- `leaf_guard__run2`: the block holds leaves of `fab`, at least one, and every one that is not known to be `base`'s; nothing is marked -/
  | run2 (c : NumSt) (ws : List (BitVec 64)) (b : Blk)
  /-- `leaf_guard__out`: the answer `v` is in `rax` -/
  | out (c : NumSt) (ws : List (BitVec 64)) (F : List (BitVec 32)) (v : Bool)
  | full (c : NumSt) (ws : List (BitVec 64)) (F : List (BitVec 32))

/-- The memory at a cut behind the frame. -/
def GMem (x : GuardArgs) (R : SepProp) (ra : Int64) (t : MachineData) (m : Bool) (c : NumSt) (ws : List (BitVec 64)) (b : Blk)
    (sb : BitVec 64) : SepProp :=
  FrameG ra t sb ∗ ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us) ∗ KWalkCells t.regs.r14.toBitVec x.lim c ∗
    QArea t.regs.r14.toBitVec x.wbase ws ∗ Aside t.regs.r14.toBitVec x.gen ∗
    BlkCore sb m b ∗ memRegion x.lo (sb.toNat - x.lo.toNat)) ∗ R

/-- What is left to do for one more child. -/
def left (q : Nat) : Nat := if q = 0 then 100 else 200

def cuts (x : GuardArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "leaf_guard__door"
    | .run1 .. => "leaf_guard__run1"
    | .put .. => "leaf_guard__put"
    | .scan .. => "leaf_guard__in"
    | .new .. => "leaf_guard__new"
    | .second .. => "leaf_guard__second"
    | .look .. => "leaf_guard__look"
    | .more .. => "leaf_guard__more"
    | .fvar .. => "leaf_guard__fvar"
    | .walk1 .. => "leaf_guard__walk1"
    | .run2 .. => "leaf_guard__run2"
    | .out .. => "leaf_guard__out"
    | .full .. => "leaf_guard__full"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ leafGuardNC.args x s ∧ leafGuardNC.acc x s ∧
        StackAt 0 s.regs.rsp.toBitVec
    | .run1 c ws F => fun s => Com x t s ∧ s.regs.rbp.toBitVec.toNat = t.regs.rdi.toBitVec.toNat ∧ F.length = 1024 ∧
        KDoorAfter x.nst c ∧ Fresh c ∧ QKept x.mws ws
    | .put c ws F e q i n => fun s => LkR x t c ws F i n s ∧ Next x t q s ∧ s.regs.r8.toBitVec.toNat = e ∧
        Good x.st t.regs.rsi.toBitVec.toNat e
    | .scan c ws F e q i n j => fun s => LkR x t c ws F i n s ∧ Next x t q s ∧ s.regs.r8.toBitVec.toNat = e ∧
        Good x.st t.regs.rsi.toBitVec.toNat e ∧ x.st.hasFV e = true ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 (16 * j) ∧ j ≤ n
    | .new c ws F e q i n => fun s => LkR x t c ws F i n s ∧ Next x t q s ∧ s.regs.r8.toBitVec.toNat = e ∧
        Good x.st t.regs.rsi.toBitVec.toNat e ∧ x.st.hasFV e = true
    | .second c ws F q i n => fun s => LkR x t c ws F i n s ∧ Next x t q s
    | .look c ws F i n => fun s => LkR x t c ws F i n s ∧ s.regs.rdi.toBitVec.toNat = 0
    | .more c ws F h T i n => fun s => LkR x t c ws F i n s ∧ s.regs.rdi.toBitVec.toNat = 0 ∧
        s.regs.rcx.toBitVec.toNat = h ∧ h < 2 ^ 32 ∧ BitVec.setWidth 32 s.regs.rax.toBitVec = BitVec.ofNat 32 T ∧
        h + 4 ≤ x.img.us.length ∧ (∃ u, x.img.us.getD (h + 3) 0 = BitVec.ofNat 32 u ∧ Good x.st t.regs.rsi.toBitVec.toNat u) ∧
        (T = 11 ∨ T = 8 ∧ h + 8 ≤ x.img.us.length ∧
          ∃ b, x.img.us.getD (h + 6) 0 = BitVec.ofNat 32 b ∧ Good x.st t.regs.rsi.toBitVec.toNat b)
    | .fvar c ws F h u q i n => fun s => LkR x t c ws F i n s ∧ Next x t q s ∧
        s.regs.rcx.toBitVec.toNat = h ∧ h < 2 ^ 32 ∧ h + 4 ≤ x.img.us.length ∧
        x.img.us.getD (h + 3) 0 = BitVec.ofNat 32 u ∧ Good x.st t.regs.rsi.toBitVec.toNat u
    | .walk1 c ws F => fun s => Com x t s ∧ s.regs.rbp.toBitVec.toNat = t.regs.rdi.toBitVec.toNat ∧ F.length = 1024 ∧
        KDoorAfter x.nst c ∧ Marks x.st t.regs.rsi.toBitVec.toNat c ∧ QKept x.mws ws ∧ s.regs.r10.toBitVec = x.wbase ∧
        ∃ n, n ≤ 16 ∧ s.regs.rdx.toBitVec.toNat = n ∧ QHas ws n fun e => Good x.st t.regs.rsi.toBitVec.toNat e ∧ x.st.hasFV e = true
    | .run2 c ws b => fun s => Com x t s ∧ BlkOK true b ∧ KDoorAfter x.nst c ∧ Fresh c ∧ QKept x.mws ws ∧ 0 < b.c ∧
        (∀ l ∈ b.cs, l ∈ Lf x.st t.regs.rdi.toBitVec.toNat) ∧
        Done (Lf x.st t.regs.rsi.toBitVec.toNat) false b (Lf x.st t.regs.rdi.toBitVec.toNat)
    | .out c ws F v => fun s => Com x t s ∧ F.length = 1024 ∧ KDoorAfter x.nst c ∧ QKept x.mws ws ∧ s.regs.rax.toBitVec.toNat = v.toNat ∧
        leafGuardS x.st t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat = some v
    | .full c ws F => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 4152#64 ∧ s.df = false ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
        t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ x.lo.toNat + 4232 ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧ leafGuardNC.args x t.noMem ∧ leafGuardNC.acc x t.noMem ∧
        F.length = 1024 ∧ NumOK c ∧ QKept x.mws ws
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (leafGuardNC.pre x t.noMem ∗ R))
    | .run1 c ws F => fun s => SepProp.Satisfies (GMem x R ra t false c ws ⟨F, 0⟩ s.regs.rsp.toBitVec)
    | .put c ws F .. => fun s => SepProp.Satisfies (GMem x R ra t false c ws ⟨F, 0⟩ s.regs.rsp.toBitVec)
    | .scan c ws F .. => fun s => SepProp.Satisfies (GMem x R ra t false c ws ⟨F, 0⟩ s.regs.rsp.toBitVec)
    | .new c ws F .. => fun s => SepProp.Satisfies (GMem x R ra t false c ws ⟨F, 0⟩ s.regs.rsp.toBitVec)
    | .second c ws F .. => fun s => SepProp.Satisfies (GMem x R ra t false c ws ⟨F, 0⟩ s.regs.rsp.toBitVec)
    | .look c ws F .. => fun s => SepProp.Satisfies (GMem x R ra t false c ws ⟨F, 0⟩ s.regs.rsp.toBitVec)
    | .more c ws F .. => fun s => SepProp.Satisfies (GMem x R ra t false c ws ⟨F, 0⟩ s.regs.rsp.toBitVec)
    | .fvar c ws F .. => fun s => SepProp.Satisfies (GMem x R ra t false c ws ⟨F, 0⟩ s.regs.rsp.toBitVec)
    | .walk1 c ws F => fun s => SepProp.Satisfies (GMem x R ra t false c ws ⟨F, 0⟩ s.regs.rsp.toBitVec)
    | .run2 c ws b => fun s => SepProp.Satisfies (GMem x R ra t false c ws b s.regs.rsp.toBitVec)
    | .out c ws F _ => fun s => SepProp.Satisfies (GMem x R ra t true c ws ⟨F, 0⟩ s.regs.rsp.toBitVec)
    | .full c ws F => fun s => SepProp.Satisfies (GMem x R ra t true c ws ⟨F, 0⟩ s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 40000
    | .run1 .. => fun _ => 30000
    | .put _ _ _ _ q i _ => fun _ => 1000 * (16 - i) + left q + 40
    | .scan _ _ _ _ q i _ j => fun _ => 1000 * (16 - i) + left q + 3 + j
    | .new _ _ _ _ q i _ => fun _ => 1000 * (16 - i) + left q + 2
    | .second _ _ _ q i _ => fun _ => 1000 * (16 - i) + left q + 1
    | .look _ _ _ i _ => fun _ => 1000 * (16 - i) + 5
    | .more _ _ _ _ _ i _ => fun _ => 1000 * (16 - i) + 400
    | .fvar _ _ _ _ _ _ i _ => fun _ => 1000 * (16 - i) + 300
    | .walk1 .. => fun _ => 2
    | .run2 .. => fun _ => 1
    | .out .. => fun _ => 0
    | .full .. => fun _ => 0

end ConLecheX86.F2.Prove.F7.IotaB.Leaf.Guard
