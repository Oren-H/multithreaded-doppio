import ConLecheX86.FlushCone.Cap16.PromoteGoCuts
import ConLecheX86.F2.Flush.PromoteGo2
import ConLecheX86.F2.FlushCone.Cap16.PartPromoteGo2
import ConLecheX86.F2.FlushCone.Cap16.PromoteCode2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Cap16.GoTable
open_if_ns ConLecheX86.Prove.Cap16.GoTable ConLecheX86.Prove.Cap16 ConLecheX86.Prove

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.GoCuts

variable [XHost]

/-- **The code of `cap_promote_go`**: the blocks `cap_promote_go` .. `cap_promote_go__ret`, written out as
one append so that the region tactics see the blocks. -/
def code : Program :=
  Code.b_cap_promote_go ++ Code.b_cap_promote_go__miss ++ Code.b_cap_promote_go__app ++ Code.b_cap_promote_go__lam ++
    Code.b_cap_promote_go__pi ++ Code.b_cap_promote_go__const ++ Code.b_cap_promote_go__sort ++
    Code.b_cap_promote_go__lsucc ++ Code.b_cap_promote_go__lparam ++ Code.b_cap_promote_go__strlit ++
    Code.b_cap_promote_go__bytelit ++
    Code.b_cap_promote_go__lmax ++ Code.b_cap_promote_go__limax ++ Code.b_cap_promote_go__bvar ++
    Code.b_cap_promote_go__lzero ++ Code.b_cap_promote_go__nanon ++ Code.b_cap_promote_go__fvar ++
    Code.b_cap_promote_go__let ++ Code.b_cap_promote_go__proj ++ Code.b_cap_promote_go__nstr ++
    Code.b_cap_promote_go__nnum ++ Code.b_cap_promote_go__natlit ++ Code.b_cap_promote_go__bignat ++
    Code.b_cap_promote_go__bignat_copy ++ Code.b_cap_promote_go__bignat_mk ++
    Code.b_cap_promote_go__tstr ++ Code.b_cap_promote_go__tstr_copy ++ Code.b_cap_promote_go__tstr_mk ++
    Code.b_cap_promote_go__llist ++ Code.b_cap_promote_go__llist_loop ++ Code.b_cap_promote_go__llist_mk ++
    Code.b_cap_promote_go__out ++ Code.b_cap_promote_go__ret ++ Code.b_cap_promote_go__moved

/-- **`cap_promote_kid` for the handles below `n`**: `kidC` with `rdi < n` added. -/
def kidBelow (V : Tables2) (n : Nat) : Contract (GoArgs V) :=
  { kidC V with args := fun x t => (kidC V).args x t ∧ t.regs.rdi.toBitVec.toNat < n }

def ArmNode {V : Tables2} (x : GoArgs V) (h : Nat) : Nat → Prop
  | 12 => ∃ nd, x.src.node? h = some nd ∧ tagOf nd = 9 ∧ Moved.Whole x.img.limit x.old x.sus h nd ∧ ((x.img.us ++ x.sus).getD h 0).toNat &&& 2048 ≠ 0
  | tg => ∃ nd, x.src.node? h = some nd ∧ tagOf nd = tg ∧ Moved.Whole x.img.limit x.old x.sus h nd

/-- **The registers in the body of `cap_promote_go`**, after `pushq %rbx`: the stack pointer 8 below the
entry's, the callee-saved registers but `rbx` as at the entry, the flags and machine constants, and the
entry's facts (`args`, `acc`, the return cell readable, the guard passed). -/
def BodyRegs (V : Tables2) (n : Nat) (x : GoArgs V) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64 ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧
    s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧
    Kept t s ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (goBelow V n).args x t ∧ (goBelow V n).acc x t ∧
    RdOK t.regs.rsp.toBitVec 8 ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat

/-- The registers at the entry: `rsp`, `rdi` and the callee-saved registers as at the entry `t`. -/
def EntRegs (V : Tables2) (n : Nat) (x : GoArgs V) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
    Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (goBelow V n).args x t ∧ (goBelow V n).acc x t ∧
    RdOK s.regs.rsp.toBitVec 8

/-- The memory at the entry: the return cell, no reservation, `goC`'s cells, the frame. -/
def EntMem {V : Tables2} (n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t s : MachineData) : SepProp :=
  (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
    ((goBelow V n).pre x t.noMem ∗ R)

/-- **The memory in the body**: the return cell, the saved `rbx`, `goC`'s cells at the images `img`, `vi` and
the stack pointer `t.rsp - 8`, the frame. -/
def BodyMem {V : Tables2} (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (img : StoreImg2)
    (vi : V.Img) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    (x.cells t.regs.r15.toBitVec t.regs.r14.toBitVec img vi (t.regs.rsp.toBitVec - 8#64) ∗ R)

/-- **What a finished arm leaves at `out`**: `goC`'s post at the stack pointer `t.rsp - 8` (the result in
`rax` of the state `s` at `out`). The pure part is `goC`'s, conjunct for conjunct, in its order. -/
def GoDone {V : Tables2} (x : GoArgs V) (t s : MachineData) : SepProp :=
  ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ sus' : List (BitVec 32),
    ⌜Promoted x.src x.st st' x.sb t.regs.rdi.toBitVec.toNat s.regs.rax.toBitVec.toNat ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      LitResOK st' x.lr ∧ ScratchOK x.src img'.us x.old ∧ SrcAgree x.src st' x.sb ∧ st'.decl = x.st.decl ∧
      (∀ (h : Handle) (v : NodeN), st'.node? h = some (.n v) → x.st.node? h = none →
        ConLecheX86.F2.Prove.Env.nw img'.us h = 0) ∧
      ConLecheX86.F2.Flush.Promote.CacheZero2 st' img'.us x.st.top ∧
      ConLecheX86.Model.Store.PadsOK2 st' img'.us ∧
      Moved.Marks x.src st' x.img.limit x.sb x.old sus' ∧ Moved.KeepFrom x.img.limit (t.regs.rdi.toBitVec.toNat + 2) x.sus sus'⌝ ∗
    ({ x with sus := sus' } : GoArgs V).cells t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' (t.regs.rsp.toBitVec - 8#64)

/-- The memory at `out`. -/
def OutMem {V : Tables2} (x : GoArgs V) (R : SepProp) (ra : Int64) (t s : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    (GoDone x t s ∗ R)

/-- **The three loop cuts' assertions**, owned by the rows of the three frame-copy arms (`copyW j`: bignat,
`copyB j`: tstr, `llist i`: llist). Each field reads the ghost values `x`, the frame `R`, the return address
`ra`, the entry `t`, the loop's own index and the state. -/
structure LoopCuts (V : Tables2) where
  preW : GoArgs V → SepProp → Int64 → MachineData → Nat → MachineData → Prop
  memW : GoArgs V → SepProp → Int64 → MachineData → Nat → MachineData → DataMem → Prop
  preB : GoArgs V → SepProp → Int64 → MachineData → Nat → MachineData → Prop
  memB : GoArgs V → SepProp → Int64 → MachineData → Nat → MachineData → DataMem → Prop
  preL : GoArgs V → SepProp → Int64 → MachineData → Nat → MachineData → Prop
  memL : GoArgs V → SepProp → Int64 → MachineData → Nat → MachineData → DataMem → Prop

def cuts (V : Tables2) (n nw : Nat) (L : LoopCuts V) (x : GoArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) : Cuts GoCut where
  lab := GoCut.lab
  pre
    | .entry => fun s => EntRegs V n x t s
    | .miss => fun s => EntRegs V n x t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        ¬ Moved.IsMoved (Moved.suAt x.img.limit x.sus t.regs.rdi.toBitVec.toNat)
    | .arm tg => fun s => BodyRegs V n x t s ∧ s.regs.rbx.toBitVec = t.regs.rdi.toBitVec ∧
        ArmNode x t.regs.rdi.toBitVec.toNat tg
    | .copyW j => fun s => L.preW x R ra t j s
    | .copyB j => fun s => L.preB x R ra t j s
    | .llist i => fun s => L.preL x R ra t i s
    | .out => fun s => BodyRegs V n x t s ∧ s.regs.rax.toBitVec.toNat < 2 ^ 32 ∧
        s.regs.rbx.toBitVec = t.regs.rdi.toBitVec
    | .ret => fun s => BodyRegs V n x t s ∧ s.regs.rax.toBitVec.toNat < 2 ^ 32
  mem
    | .entry => fun s => SepProp.Satisfies (EntMem n x R ra t s)
    | .miss => fun s => SepProp.Satisfies (EntMem n x R ra t s)
    | .arm _ => fun _ => SepProp.Satisfies (BodyMem x R ra t x.img x.vi)
    | .copyW j => fun s => L.memW x R ra t j s
    | .copyB j => fun s => L.memB x R ra t j s
    | .llist i => fun s => L.memL x R ra t i s
    | .out => fun s => SepProp.Satisfies (OutMem x R ra t s)
    | .ret => fun s => SepProp.Satisfies (OutMem x R ra t s)
  meas c _ := GoCut.meas nw c

/-! ## The unfolding lemmas, one per cut kind -/

end ConLecheX86.F2.Prove.Cap16.GoTable
