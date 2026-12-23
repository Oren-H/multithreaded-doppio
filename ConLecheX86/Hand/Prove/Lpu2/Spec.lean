import ConLecheX86.Hand.Lp.Used2
import ConLecheX86.Hand.Prove.Lpu.Spec

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Lp
open ConLecheX86.Hand.Prove.Lpu (tOff tWords RCells)

namespace ConLecheX86.Hand.Prove.Lpu2

/-- The ghost values of a call of `lpu2_go`. -/
structure U2Args where
  S : BitVec 64
  B : BitVec 64
  st : Store
  us : List (BitVec 32)
  R : BitVec 64
  U : Handle → Option (List Handle)
  D : List Handle
  dw : List (BitVec 32)
  ws : List (BitVec 64)
  D2 : List Handle
  dw2 : List (BitVec 32)
  ws2 : List (BitVec 64)
  lo : BitVec 64
  lim : BitVec 64
  h : Handle

/-- The second dictionary's offset from the region. -/
abbrev d2Off : BitVec 64 := 512#64

/-- The second dictionary's count word's offset from the region. -/
abbrev c2Off : BitVec 64 := 768#64

/-- The side table's offset from the region (a slot's key word). -/
abbrev sOff : BitVec 64 := 20971520#64

/-- The offset of a side slot's first mask word from the region. -/
abbrev sOff8 : BitVec 64 := 20971528#64

/-- The offset of a side slot's second mask word from the region. -/
abbrev sOff16 : BitVec 64 := 20971536#64

theorem sOff8_eq : sOff8 = sOff + 8#64 := by decide

theorem sOff16_eq : sOff16 = sOff + 16#64 := by decide

/-- The words of the side table: `2 ^ 17` slots of four words. -/
abbrev sWords : Nat := 2 ^ 19

/-- The region's second-dictionary cells: the 64 words `dw2`, the count `D2.length` at `R + 768`, the side table
`ws2`. -/
def R2Cells (R : BitVec 64) (D2 : List Handle) (dw2 : List (BitVec 32)) (ws2 : List (BitVec 64)) : SepProp :=
  (X86WP.Heap.pointsToWords32 (R + d2Off) dw2) ∗ ((R + c2Off) ↦₃₂ BitVec.ofNat 32 D2.length) ∗
    ((R + sOff) ↦₆₄* ws2)

/-- The memory of a call with the second dictionary `D2` (words `dw2`) and the side table `ws2`. -/
def U2Cells (x : U2Args) (D2 : List Handle) (dw2 : List (BitVec 32)) (ws2 : List (BitVec 64)) (rsp : BitVec 64) :
    SepProp :=
  (X86WP.Heap.pointsToWords32 x.B x.us) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ RCells x.R x.D x.dw x.ws ∗
    R2Cells x.R D2 dw2 ws2 ∗ memRegion x.lo (rsp.toNat - x.lo.toNat)

/-- The register and store facts of a call. -/
def U2ArgsOK (x : U2Args) (t : MachineData) : Prop :=
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rbx.toBitVec = x.R ∧
  t.regs.rdi.toBitVec.toNat = x.h ∧
  x.st.WF2 ∧ ArenaOK2 x.st x.us ∧ (∃ v, x.st.node? x.h = some v ∧ ConLecheX86.Prove.F9.Lp.LpKind v) ∧
  x.st.hasLP x.h = true ∧ UsedSpec x.st x.U ∧
  LpInvU x.st x.U x.D x.ws ∧ DictOK x.D x.dw ∧ x.ws.length = tWords ∧
  LpInv2 x.st x.U x.D x.D2 x.ws2 ∧ DictOK x.D2 x.dw2 ∧ x.ws2.length = sWords ∧
  x.lo.toNat + 48 ≤ x.lim.toNat ∧ x.R.toNat + sOff.toNat + 8 * sWords ≤ 2 ^ 64

/-- What holds at a return with the second dictionary `D2'` (words `dw2'`) and the side table `ws2'`. -/
def U2Post (x : U2Args) (s : MachineData) (D2' : List Handle) (dw2' : List (BitVec 32))
    (ws2' : List (BitVec 64)) : Prop :=
  x.D2 <+: D2' ∧ DictOK D2' dw2' ∧ ws2'.length = sWords ∧ LpInv2 x.st x.U x.D D2' ws2' ∧
    Claim2 x.D D2' (x.U x.h) s.regs.rax.toBitVec s.regs.rdx.toBitVec

variable [XHost]

/-- **The contract of `lpu2_go` with an extra precondition `Rq`.** -/
def lpu2Q (Rq : U2Args → MachineData → Prop) : Contract U2Args where
  pre x t := U2Cells x x.D2 x.dw2 x.ws2 t.regs.rsp.toBitVec
  args x t := U2ArgsOK x t ∧ Rq x t
  post x t s := ∃∗ D2' : List Handle, ∃∗ dw2' : List (BitVec 32), ∃∗ ws2' : List (BitVec 64),
    ⌜U2Post x s D2' dw2' ws2'⌝ ∗ U2Cells x D2' dw2' ws2' t.regs.rsp.toBitVec
  res _ _ _ := True
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted"
  acc x t := X86WP.RdOK x.B (4 * x.us.length) ∧ X86WP.RdOK (x.S + 56#64) 8 ∧
    X86WP.RdOK x.R 260 ∧ X86WP.RdOK (x.R + tOff) (8 * tWords) ∧
    X86WP.WrOK (x.R + d2Off) 260 ∧ X86WP.WrOK (x.R + sOff) (8 * sWords) ∧ StackArea x.lo t.regs.rsp.toBitVec

/-- **`lpu2_go`**: the mask walk over two dictionaries from a handle whose `hasLP` bit is set. -/
abbrev lpu2C : Contract U2Args := lpu2Q fun _ _ => True

end ConLecheX86.Hand.Prove.Lpu2
