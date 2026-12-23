import ConLecheX86.Prove.Lvl.LeqFacts
import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.Lvl.LeqModel
import ConLecheX86.F2.Prove.Lvl.LeqText
import ConLecheX86.F2.Prove.Store.MakersVC
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.Lvl.LvlC (IsL lo32 hi32 dec32 cSlack LArg ocode)
open ConLecheX86.F2.Prove.Lvl.LvlC ConLecheX86.F2.Prove.Lvl.LeqModel

namespace ConLecheX86.F2.Prove.Lvl.Leq

/-! ## The contracts -/

def mkLZeroVC [XHost] (V : Tables2) : Contract (MkArgs2 V) :=
  mkVC2 V (fun _ _ _ => True) (fun st _ => st.mkLZero2) [2]

variable [XHost]

/-- The entry's fuel. -/
abbrev fuel0 (t : MachineData) : Nat := t.regs.rcx.toBitVec.toNat % 2 ^ 32

/-- `leqCoreC` for entries whose fuel is below `n` (the induction: every inner call has less fuel), in the level
form `lvC` itself, so that `LCall.wpS_callL` takes the self-calls. -/
def leqBelow (V : Tables2) (n : Nat) : Contract (LArgs V) :=
  lvC V 0 (fun x t => (LArg x.σ t.regs.rdi.toBitVec ∧ LArg x.σ t.regs.rsi.toBitVec ∧
      t.regs.rdx.toBitVec.toInt.natAbs + t.regs.rcx.toBitVec.toNat % 2 ^ 32 < 2 ^ 63) ∧ fuel0 t < n)
    (fun t => leqCoreLHF2 (t.regs.rcx.toBitVec.toNat % 2 ^ 32) t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat
      t.regs.rdx.toBitVec.toInt)
    (fun _ _ _ o s => s.regs.rax.toBitVec.toNat = ocode o)

/-- The entry's run of the model. -/
noncomputable abbrev M0 {V : Tables2} (x : LArgs V) (t : MachineData) : Except Stop (Option Bool × RState) :=
  leqCoreLHF2 (fuel0 t) t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toInt x.σ

/-! ## The arms -/

/-- The arm of `restLH` (con-leche's `Level.rest`) a pair of views takes. -/
inductive RCase | pp | pz | zp | sl | sr | ml | rm | ii | ir

def rcase : NodeL → NodeL → RCase
  | .param _, .param _ => .pp
  | .param _, .zero => .pz
  | .zero, .param _ => .zp
  | .succ _, _ => .sl
  | _, .succ _ => .sr
  | .max _ _, _ => .ml
  | .param _, .max _ _ => .rm
  | .zero, .max _ _ => .rm
  | .imax _ _, .imax _ _ => .ii
  | _, _ => .ir

/-- The arm of `imaxRulesLH` (con-leche's `Level.imaxRules`). -/
inductive ICase | c1 | c2 | c3 | c4 | c5 | c6 | cn

def icase (σ : RState) (vl vr : NodeL) : ICase :=
  match vl, rc σ vl, vr, rc σ vr with
  | .imax _ _, some (.param _), _, _ => .c1
  | _, _, .imax _ _, some (.param _) => .c2
  | .imax _ _, some (.imax _ _), _, _ => .c3
  | .imax _ _, some (.max _ _), _, _ => .c4
  | _, _, .imax _ _, some (.imax _ _) => .c5
  | _, _, .imax _ _, some (.max _ _) => .c6
  | _, _, _, _ => .cn

/-! ## The cuts -/

inductive Cut (V : Tables2) where
  | entry
  | top (σ : RState) (img : StoreImg2) (vi : V.Img)
  | rest (c : RCase) (σ : RState) (img : StoreImg2) (vi : V.Img)
  | r1 (c : ICase) (σ : RState) (img : StoreImg2) (vi : V.Img)
  | byc (σ : RState) (img : StoreImg2) (vi : V.Img)

/-- The entry's fuel as the 64-bit word the entry saves (`movl %ecx, %r13d`; `movq %r13, 48(%rsp)`). -/
abbrev fuW (t : MachineData) : BitVec 64 := BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rcx.toBitVec)

/-- The entry's key word `l | r << 32` (`movl %ebp, %eax; shlq $32, %rax; orq %rbx, %rax`). -/
abbrev keyW (t : MachineData) : BitVec 64 :=
  (BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rsi.toBitVec) <<< 32) |||
    BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rdi.toBitVec)

/-- The byte offset of the entry's slot in the answer table (`((((fuel + diff) << 20) xor key) * HC_BIN) >> 40`,
rounded down to 32 bytes). -/
@[irreducible] def slotO (t : MachineData) : BitVec 64 :=
  (((((BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rcx.toBitVec) + t.regs.rdx.toBitVec) <<< 20) ^^^
    ((BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rsi.toBitVec) <<< 32) |||
      BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rdi.toBitVec))) * 11400714819323198485#64) >>> 40) &&&
    18446744073709551584#64

/-- The address of the entry's slot: the answer table at `r14 + 520093696` (W_LLQ). -/
@[irreducible] def slotA (t : MachineData) : BitVec 64 := t.regs.r14.toBitVec + slotO t + 520093696#64

/-- `slotA` from its unfolded form. -/
theorem slotA_eq (t : MachineData) :
    t.regs.r14.toBitVec + ((((((BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rcx.toBitVec) + t.regs.rdx.toBitVec) <<< 20) ^^^
      ((BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rsi.toBitVec) <<< 32) |||
        BitVec.setWidth 64 (BitVec.setWidth 32 t.regs.rdi.toBitVec))) * 11400714819323198485#64) >>> 40) &&&
      18446744073709551584#64) + 520093696#64 = slotA t := by
  unfold slotA slotO; rfl

/-- `slotA` reads only `r14`, `rcx`, `rdx`, `rsi`, `rdi`. -/
theorem slotA_congr {t s : MachineData} (h14 : s.regs.r14 = t.regs.r14) (hcx : s.regs.rcx = t.regs.rcx)
    (hdx : s.regs.rdx = t.regs.rdx) (hsi : s.regs.rsi = t.regs.rsi) (hdi : s.regs.rdi = t.regs.rdi) :
    slotA s = slotA t := by
  unfold slotA slotO
  rw [h14, hcx, hdx, hsi, hdi]

/-- The frame of a cut inside the function: `rsp` = the entry's `rsp - 88` (the four saved registers and 56
bytes of locals), the kept registers, the stack facts, the entry's two handles below `2^32`. -/
def Fr {V : Tables2} (x : LArgs V) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 88#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  x.lo.toNat + cSlack ≤ x.lim.toNat ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
  StackArea x.lo t.regs.rsp.toBitVec ∧ RdOK s.regs.rsp.toBitVec 96 ∧ WrOK s.regs.rsp.toBitVec 96 ∧
  t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ t.regs.rsi.toBitVec.toNat < 2 ^ 32 ∧ x.σ.store.WF ∧ LsRel x.σ x.img.us

/-- The state of a cut: the model state `σ` reached from the entry's (`LPost`), the image's access facts. -/
def St {V : Tables2} (x : LArgs V) (t : MachineData) (σ : RState) (img : StoreImg2) (vi : V.Img) : Prop :=
  LPost V t.regs.r14.toBitVec x.σ σ x.img img vi ∧ StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img

/-- The loop registers: `rbx = l`, `rbp = r` level handles, `r12 = diff`, `r13 = fuel`, the fuel bound. -/
def Lp (n : Nat) (t s : MachineData) (σ : RState) (k : Nat) : Prop :=
  s.regs.r13.toBitVec.toNat + k ≤ fuel0 t ∧ fuel0 t < n ∧ LArg σ s.regs.rbx.toBitVec ∧ LArg σ s.regs.rbp.toBitVec ∧
  s.regs.r12.toBitVec.toInt.natAbs + s.regs.r13.toBitVec.toNat + k < 2 ^ 63

/-- The entry's key at `24..48(%rsp)` of a cut inside the function, at `rsp = r`: the slot's address, the key word,
`diff`, the fuel word. -/
def KM (t : MachineData) (r : BitVec 64) : SepProp :=
  ((r + 48#64) ↦₆₄ fuW t) ∗ ((r + 40#64) ↦₆₄ t.regs.rdx.toBitVec) ∗ ((r + 32#64) ↦₆₄ keyW t) ∗
    ((r + 24#64) ↦₆₄ slotA t)

/-- The memory of a cut inside the function, at `rsp = r`. -/
def CM {V : Tables2} (x : LArgs V) (t : MachineData) (R : SepProp) (ra : Int64) (img : StoreImg2) (vi : V.Img)
    (r : BitVec 64) : SepProp :=
  ((r + 88#64) ↦₆₄ ra.toBitVec) ∗ ((r + 80#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 72#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((r + 64#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 56#64) ↦₆₄ t.regs.r13.toBitVec) ∗ KM t r ∗ memRegion r 24 ∗
    (LCells V t.regs.r15.toBitVec t.regs.r14.toBitVec img vi x.lim ∗ memRegion x.lo (r.toNat - x.lo.toNat) ∗ R)

def cuts (V : Tables2) (n : Nat) (x : LArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab
    | .entry => "lvl_leq_core"
    | .top .. => "lvl_leq_core__top"
    | .rest .. => "lvl_leq_core__rest"
    | .r1 .. => "lvl_leq_core__r1"
    | .byc .. => "lvl_leq_core__bycases"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (leqBelow V n).args x s ∧ (leqBelow V n).acc x s ∧
        StackAt 0 s.regs.rsp.toBitVec ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.rcx = t.regs.rcx
    | .top σ img vi => fun s => Fr x t s ∧ St x t σ img vi ∧ Lp n t s σ 0 ∧
        M0 x t = leqCoreLHF2 s.regs.r13.toBitVec.toNat s.regs.rbx.toBitVec.toNat s.regs.rbp.toBitVec.toNat
          s.regs.r12.toBitVec.toInt σ
    | .rest c σ img vi => fun s => Fr x t s ∧ St x t σ img vi ∧ Lp n t s σ 1 ∧
        ∃ vl vr, σ.store.viewL? s.regs.rbx.toBitVec.toNat = some vl ∧
          σ.store.viewL? s.regs.rbp.toBitVec.toNat = some vr ∧
          ¬(vl = .zero ∧ s.regs.r12.toBitVec.toInt ≥ 0) ∧ ¬(vr = .zero ∧ s.regs.r12.toBitVec.toInt < 0) ∧
          rcase vl vr = c ∧
          M0 x t = restLHF2 s.regs.r13.toBitVec.toNat s.regs.rbx.toBitVec.toNat s.regs.rbp.toBitVec.toNat vl vr
            s.regs.r12.toBitVec.toInt σ
    | .r1 c σ img vi => fun s => Fr x t s ∧ St x t σ img vi ∧ Lp n t s σ 1 ∧
        ∃ vl vr, σ.store.viewL? s.regs.rbx.toBitVec.toNat = some vl ∧
          σ.store.viewL? s.regs.rbp.toBitVec.toNat = some vr ∧
          s.regs.rax.toBitVec = BitVec.ofNat 64 (tagOf (.l vl)) ∧
          s.regs.rcx.toBitVec = BitVec.ofNat 64 (tagOf (.l vr)) ∧ icase σ vl vr = c ∧
          M0 x t = imaxRulesLHF2 s.regs.r13.toBitVec.toNat s.regs.rbx.toBitVec.toNat s.regs.rbp.toBitVec.toNat vl vr
            s.regs.r12.toBitVec.toInt σ
    | .byc σ img vi => fun s => Fr x t s ∧ St x t σ img vi ∧ Lp n t s σ 1 ∧
        ∃ p, s.regs.rdx.toBitVec.toNat < 2 ^ 32 ∧ σ.store.viewL? s.regs.rdx.toBitVec.toNat = some (.param p) ∧
          (σ.store.decodeL s.regs.rdx.toBitVec.toNat).isSome ∧
          M0 x t = byCasesLHF2 s.regs.r13.toBitVec.toNat s.regs.rdx.toBitVec.toNat p s.regs.rbx.toBitVec.toNat
            s.regs.rbp.toBitVec.toNat s.regs.r12.toBitVec.toInt σ
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((leqBelow V n).pre x t.noMem ∗ R))
    | .top _ img vi | .rest _ _ img vi | .r1 _ _ img vi | .byc _ img vi => fun s =>
        SepProp.Satisfies (CM x t R ra img vi s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 2 ^ 40
    | .top .. => fun s => 8 * s.regs.r13.toBitVec.toNat
    | .rest .. => fun s => 8 * s.regs.r13.toBitVec.toNat + 4
    | .r1 .. => fun s => 8 * s.regs.r13.toBitVec.toNat + 3
    | .byc .. => fun s => 8 * s.regs.r13.toBitVec.toNat + 1

end ConLecheX86.F2.Prove.Lvl.Leq
