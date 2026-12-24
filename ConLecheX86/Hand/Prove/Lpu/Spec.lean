import ConLecheX86.Hand.Lp.Used
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Lp

namespace ConLecheX86.Hand.Prove.Lpu

/-- The ghost values of a call of `lpu_go`, `lpu_go_set` or `lpu_go_m`. -/
structure UArgs where
  S : BitVec 64
  B : BitVec 64
  st : Store
  us : List (BitVec 32)
  R : BitVec 64
  U : Handle → Option (List Handle)
  D : List Handle
  dw : List (BitVec 32)
  ws : List (BitVec 64)
  lo : BitVec 64
  lim : BitVec 64
  h : Handle

/-- The table's offset from the region (the slot's key word). -/
abbrev tOff : BitVec 64 := 4194304#64

/-- The offset of a slot's mask word from the region. -/
abbrev tOff8 : BitVec 64 := 4194312#64

theorem tOff8_eq : tOff8 = tOff + 8#64 := by decide

/-- The words of the table. -/
abbrev tWords : Nat := 2 ^ 21

/-- The slot index of a handle, as `movl` and `andl $0x1ffffe` leave it in a register: the handle's bits 1..20. -/
def uidx (h : BitVec 64) : BitVec 64 := h &&& 2097150#64

/-- The byte offset of a handle's slot from the table: the index scaled by 8, as the operand `tOff(%rbx,%rcx,8)`
reads it. -/
def uoff (h : BitVec 64) : BitVec 64 := uidx h * 8#64

/-- The region's cells: the dictionary's 64 words `dw`, the count `D.length` at `R + 256`, the table `ws`. -/
def RCells (R : BitVec 64) (D : List Handle) (dw : List (BitVec 32)) (ws : List (BitVec 64)) : SepProp :=
  (X86WP.Heap.pointsToWords32 R dw) ∗ ((R + 256#64) ↦₃₂ BitVec.ofNat 32 D.length) ∗ ((R + tOff) ↦₆₄* ws)

/-- The memory of a call with the dictionary `D` (words `dw`) and the table `ws`. -/
def UCells (x : UArgs) (D : List Handle) (dw : List (BitVec 32)) (ws : List (BitVec 64)) (rsp : BitVec 64) :
    SepProp :=
  (X86WP.Heap.pointsToWords32 x.B x.us) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ RCells x.R D dw ws ∗
    memRegion x.lo (rsp.toNat - x.lo.toNat)

/-- The register and store facts of a call. -/
def UArgsOK (x : UArgs) (t : MachineData) : Prop :=
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rbx.toBitVec = x.R ∧
  t.regs.rdi.toBitVec.toNat = x.h ∧
  x.st.WF2 ∧ ArenaOK2 x.st x.us ∧ (∃ v, x.st.node? x.h = some v ∧ ConLecheX86.Prove.F9.Lp.LpKind v) ∧
  UsedSpec x.st x.U ∧ LpInvU x.st x.U x.D x.ws ∧ DictOK x.D x.dw ∧ x.ws.length = tWords ∧
  x.lo.toNat + 32 ≤ x.lim.toNat ∧ x.R.toNat + tOff.toNat + 8 * tWords ≤ 2 ^ 64

/-- What holds at a return with the dictionary `D'` (words `dw'`) and the table `ws'`. -/
def UPost (x : UArgs) (s : MachineData) (D' : List Handle) (dw' : List (BitVec 32)) (ws' : List (BitVec 64)) :
    Prop :=
  x.D <+: D' ∧ DictOK D' dw' ∧ ws'.length = tWords ∧ LpInvU x.st x.U D' ws' ∧
    Claim D' (x.U x.h) s.regs.rax.toBitVec

variable [XHost]

/-- **The contract of the mask walk with an extra precondition `Rq`.** -/
def lpuQ (Rq : UArgs → MachineData → Prop) : Contract UArgs where
  pre x t := UCells x x.D x.dw x.ws t.regs.rsp.toBitVec
  args x t := UArgsOK x t ∧ Rq x t
  post x t s := ∃∗ D' : List Handle, ∃∗ dw' : List (BitVec 32), ∃∗ ws' : List (BitVec 64),
    ⌜UPost x s D' dw' ws'⌝ ∗ UCells x D' dw' ws' t.regs.rsp.toBitVec
  res _ _ _ := True
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted"
  acc x t := X86WP.RdOK x.B (4 * x.us.length) ∧ X86WP.RdOK (x.S + 56#64) 8 ∧
    X86WP.WrOK x.R 260 ∧ X86WP.WrOK (x.R + tOff) (8 * tWords) ∧ StackArea x.lo t.regs.rsp.toBitVec

/-- **`lpu_go`**: the mask walk from any handle. -/
abbrev lpuC : Contract UArgs := lpuQ fun _ _ => True

/-- **`lpu_go_set`**: the mask walk from a handle whose `hasLP` bit is set. -/
abbrev lpuSetQ (Rq : UArgs → MachineData → Prop) : Contract UArgs :=
  lpuQ fun x t => x.st.hasLP x.h = true ∧ Rq x t

abbrev lpuSetC : Contract UArgs := lpuSetQ fun _ _ => True

/-- **`lpu_go_m`**: the mask walk after a missed probe, `rcx` the slot index of the handle. -/
abbrev lpuMQ (Rq : UArgs → MachineData → Prop) : Contract UArgs :=
  lpuQ fun x t => x.st.hasLP x.h = true ∧ t.regs.rcx.toBitVec = uidx t.regs.rdi.toBitVec ∧ Rq x t

abbrev lpuMC : Contract UArgs := lpuMQ fun _ _ => True

end ConLecheX86.Hand.Prove.Lpu
