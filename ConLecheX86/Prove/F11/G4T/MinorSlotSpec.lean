-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Heap.Lend
import Kraken.X64.Parser
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.M4b.GenRec

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP.Mech
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.Prove.F11.G4T.MinorSlot

/-- The cells of one SLOT at `o`, read-only (twin of `Dread.SlotCells`). -/
def SlotCellsRO (o : BitVec 64) (kind m a b : BitVec 32) (P : BitVec 64) : SepProp :=
  (o ↦₃₂ᵣ kind) ∗ ((o + 4#64) ↦₃₂ᵣ m) ∗ ((o + 8#64) ↦₃₂ᵣ a) ∗ ((o + 12#64) ↦₃₂ᵣ b) ∗ ((o + 16#64) ↦₆₄ᵣ P)

/-- The SLOT of the model's slot `sl`, its payload at `P`, read-only (twin of `Dread.slotCells`). -/
def slotCellsRO (o : BitVec 64) (sl : ClassSlot) (P : BitVec 64) : SepProp :=
  match sl with
  | .motive k => SlotCellsRO o 0#32 (BitVec.ofNat 32 k.ds.length) (BitVec.ofNat 32 k.ind) (BitVec.ofNat 32 k.lvls) P
  | .minor c cn ihs => SlotCellsRO o 1#32 (BitVec.ofNat 32 ihs.length) (BitVec.ofNat 32 cn) (BitVec.ofNat 32 c) P

/-- The u32 cells of a list of ih pairs `(field, class)`, `IH_BYTES` = 8 each (copy of `Dread.ihWords`). -/
def ihWords : List (Nat × Nat) → List (BitVec 32)
  | [] => []
  | (f, t) :: r => BitVec.ofNat 32 f :: BitVec.ofNat 32 t :: ihWords r

/-- The ih pairs at `P`, read-only (twin of `Dread.IhCells`). -/
def IhCellsRO (P : BitVec 64) (ihs : List (Nat × Nat)) : SepProp := P ↦₃₂ᵣ* ihWords ihs

/-- A handle list as u32 cells (copy of `Dread.u32s`). -/
abbrev u32s (hs : List Nat) : List (BitVec 32) := hs.map (BitVec.ofNat 32)

/-- The payload of a slot, read-only: a motive's ds (u32 handles), a minor's ih pairs (twin of
`Dread.payloadCells`). -/
def payloadCellsRO (sl : ClassSlot) (P : BitVec 64) : SepProp :=
  match sl with
  | .motive k => P ↦₃₂ᵣ* u32s k.ds
  | .minor _ _ ihs => IhCellsRO P ihs

/-- Every field of the slot fits its u32 cell (copy of `Dread.SlotFits`). -/
def SlotFits (sl : ClassSlot) : Prop :=
  match sl with
  | .motive k => k.ind < 2 ^ 32 ∧ k.lvls < 2 ^ 32 ∧ k.ds.length < 2 ^ 32 ∧ ∀ h ∈ k.ds, h < 2 ^ 32
  | .minor c cn ihs => c < 2 ^ 32 ∧ cn < 2 ^ 32 ∧ ihs.length < 2 ^ 32 ∧ ∀ q ∈ ihs, q.1 < 2 ^ 32 ∧ q.2 < 2 ^ 32

/-- The SLOT array at `A` (slot `j` at `A + 24 j`), the payload addresses `Ps`, read-only (twin of
`Dread.slotArr`). -/
def slotArrRO : BitVec 64 → List ClassSlot → List (BitVec 64) → SepProp
  | A, sl :: sls, P :: Ps => slotCellsRO A sl P ∗ slotArrRO (A + 24#64) sls Ps
  | _, _, _ => emp

/-- The RD cells at `o` (`RD_NSLOTS`, `RD_NCLS`, `RD_SLOTS`, `RD_RECCLS`), read-only (twin of `Dread.RdCells`). -/
def RdCellsRO (o : BitVec 64) (nslots ncls : Nat) (SA RC : BitVec 64) : SepProp :=
  (o ↦₃₂ᵣ BitVec.ofNat 32 nslots) ∗ ((o + 4#64) ↦₃₂ᵣ BitVec.ofNat 32 ncls) ∗ ((o + 8#64) ↦₆₄ᵣ SA) ∗
    ((o + 16#64) ↦₆₄ᵣ RC)

def RdRO (o : BitVec 64) (rd : ClassRead) (ncls : Nat) (SA RC : BitVec 64) (Ps : List (BitVec 64)) : SepProp :=
  RdCellsRO o rd.slots.length ncls SA RC ∗ slotArrRO SA rd.slots Ps

/-- The pure facts of an RD: one payload address per slot, the slot count fits `RD_NSLOTS`, every slot fits its
cells. -/
def RdFits (rd : ClassRead) (Ps : List (BitVec 64)) : Prop :=
  Ps.length = rd.slots.length ∧ rd.slots.length < 2 ^ 32 ∧ ∀ sl ∈ rd.slots, SlotFits sl

theorem lends_SlotCells (o : BitVec 64) (kind m a b : BitVec 32) (P : BitVec 64) :
    Lends ((o ↦₃₂ kind) ∗ ((o + 4#64) ↦₃₂ m) ∗ ((o + 8#64) ↦₃₂ a) ∗ ((o + 12#64) ↦₃₂ b) ∗ ((o + 16#64) ↦₆₄ P))
      (SlotCellsRO o kind m a b P) :=
  Lends.sepConj (Lends.pointsTo32 _ _) (Lends.sepConj (Lends.pointsTo32 _ _) (Lends.sepConj
    (Lends.pointsTo32 _ _) (Lends.sepConj (Lends.pointsTo32 _ _) (Lends.pointsTo64 _ _))))

theorem lends_RdCells (o : BitVec 64) (nslots ncls : Nat) (SA RC : BitVec 64) :
    Lends ((o ↦₃₂ BitVec.ofNat 32 nslots) ∗ ((o + 4#64) ↦₃₂ BitVec.ofNat 32 ncls) ∗ ((o + 8#64) ↦₆₄ SA) ∗
      ((o + 16#64) ↦₆₄ RC)) (RdCellsRO o nslots ncls SA RC) :=
  Lends.sepConj (Lends.pointsTo32 _ _) (Lends.sepConj (Lends.pointsTo32 _ _) (Lends.sepConj
    (Lends.pointsTo64 _ _) (Lends.pointsTo64 _ _)))

/-! ## The fields of a slot, as the loads read them -/

/-- `CSL_KIND`. -/
def slotKind : ClassSlot → BitVec 32
  | .motive _ => 0#32
  | .minor .. => 1#32

/-- `CSL_M`. -/
def slotM : ClassSlot → BitVec 32
  | .motive k => BitVec.ofNat 32 k.ds.length
  | .minor _ _ ihs => BitVec.ofNat 32 ihs.length

/-- `CSL_A`. -/
def slotA : ClassSlot → BitVec 32
  | .motive k => BitVec.ofNat 32 k.ind
  | .minor _ cn _ => BitVec.ofNat 32 cn

/-- `CSL_B`. -/
def slotB : ClassSlot → BitVec 32
  | .motive k => BitVec.ofNat 32 k.lvls
  | .minor c _ _ => BitVec.ofNat 32 c

theorem slotCellsRO_eq (o : BitVec 64) (sl : ClassSlot) (P : BitVec 64) :
    slotCellsRO o sl P = SlotCellsRO o (slotKind sl) (slotM sl) (slotA sl) (slotB sl) P := by
  cases sl <;> rfl

/-! ## The model's hits -/

/-- The hit test of `classMinorSlot` at slot `s` (its `filterMap` function, unchanged). -/
def hitF (rd : ClassRead) (c : Nat) (C : Handle) (s : Nat) : Option (Nat × List (Nat × Nat)) :=
  match (rd.slots[s]? : Option ClassSlot) with
  | some (.minor c' C' ihs) => if c' == c && C' == C then some (s, ihs) else none
  | _ => none

/-- The hits among the slots below `n`. -/
def hitsTo (rd : ClassRead) (c : Nat) (C : Handle) (n : Nat) : List (Nat × List (Nat × Nat)) :=
  (List.range n).filterMap (hitF rd c C)

/-! ## The contract -/

/-- The ghost values of a call: the RD's address `o`, the pre-pass's result `rd`, the RD's other cells (`ncls`,
`SA` = `RD_SLOTS`, `RC` = `RD_RECCLS`), the payload addresses `Ps` (slot `s`'s `CSL_P`), the class `c` and the
constructor name `C`. -/
structure Args where
  o : BitVec 64
  rd : ClassRead
  ncls : Nat
  SA : BitVec 64
  RC : BitVec 64
  Ps : List (BitVec 64)
  c : Nat
  C : Handle

/-- The caller-saved registers `ib_class_minor_slot` does not write (it writes `rax rcx rdx r8 r9 r10` and the
flags). -/
def Untouched (t s : MachineData) : Prop :=
  s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.r11 = t.regs.r11

/-- The call's register arguments: `rdi` = RD, the low halves of `rsi` / `rdx` = `c` / `C` (the text compares
32 bits; a caller with `rsi = c` zero-extended has it by `low32_ofNat`). -/
def ArgRegs (x : Args) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.o ∧ BitVec.setWidth 32 t.regs.rsi.toBitVec = BitVec.ofNat 32 x.c ∧ x.c < 2 ^ 32 ∧
    BitVec.setWidth 32 t.regs.rdx.toBitVec = BitVec.ofNat 32 x.C ∧ x.C < 2 ^ 32

/-- **The answer**: the unique hit `(sl, ihs)` of the model (`classMinorSlot rd c C` returns it at every state of
every `IndCtx`, the state unchanged), slot `sl` is the minor `.minor c C ihs`, `rax` = its `CSL_P` (`Ps[sl]`),
`rdx` = its `CSL_M` (the count of `ihs`). -/
def Answer (x : Args) (s : MachineData) : Prop :=
  ∃ sl ihs, x.rd.slots[sl]? = some (.minor x.c x.C ihs) ∧
    (∀ (σ : Type) [IndCtx σ] (st : σ), classMinorSlot (σ := σ) x.rd x.c x.C st = .ok ((sl, ihs), st)) ∧
    s.regs.rax.toBitVec = x.Ps.getD sl 0#64 ∧ s.regs.rdx.toBitVec = BitVec.ofNat 64 ihs.length

/-- **The contract of `ib_class_minor_slot`** (System V; EQUALITY form against M4b's `classMinorSlot`): the RD and
its SLOT array lent read-only and handed back unchanged; at the return the model's unique hit (`Answer`) and the
untouched registers; an exit is a give-up (`cl_reject`: the model fails), claims nothing. -/
def minorSlotC [XHost] : Contract Args where
  pre x _ := RdRO x.o x.rd x.ncls x.SA x.RC x.Ps
  args x t := ArgRegs x t ∧ RdFits x.rd x.Ps
  post x _ _ := RdRO x.o x.rd x.ncls x.SA x.RC x.Ps
  res x t s := Answer x s ∧ Untouched t s
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x _ := X86WP.RdOK x.o 16 ∧ X86WP.RdOK x.SA (24 * x.rd.slots.length)

/-- A zero-extended `c` in `rsi` (or `rdx`) is the low-half form of `ArgRegs`. -/
theorem low32_ofNat {r : BitVec 64} {n : Nat} (h : r = BitVec.ofNat 64 n) :
    BitVec.setWidth 32 r = BitVec.ofNat 32 n := by
  subst h; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

end ConLecheX86.Prove.F11.G4T.MinorSlot
