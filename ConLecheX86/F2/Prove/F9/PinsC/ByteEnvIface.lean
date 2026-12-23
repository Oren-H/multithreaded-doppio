import ConLecheX86.F2.Prove.F9.PinsC.Iface

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F9.PinsC

/-- The stack bytes the tests of `byte_env.s` use below `rsp`. -/
def beNeed : Nat := 512

/-- `litShapeOk` of the constant that the environment holds at `N`; `false` where it holds none. -/
def litNameOk (env : Env) (N : Name) : Bool :=
  match env.find? N with
  | some c => litShapeOk c
  | none => false

variable [XHost] (T : Tables2)

/-- `nat_lit_ok()`: `natLitSupported`. -/
def natLitC : Contract (QArgs T Unit) :=
  qC { regs := fun _ _ _ => True, need := beNeed } (fun x _ => some (natLitSupported x.env))
/-- `byte_arr_ok()`: `byteArraySupported`. -/
def byteArrC : Contract (QArgs T Unit) :=
  qC { regs := fun _ _ _ => True, need := beNeed } (fun x _ => some (byteArraySupported x.env))
/-- `byte_tower_ok()`: `byteTowerOk`. -/
def byteTowerC : Contract (QArgs T Unit) :=
  qC { regs := fun _ _ _ => True, need := beNeed } (fun x _ => some (byteTowerOk x.env))
/-- `lit_name_ok(edi = n)`: `litShapeOk` of the constant stored at the name that `n` stands for. -/
def litNameC : Contract (QArgs T Handle) :=
  qC { regs := fun x a t => (t.regs.rdi.toBitVec.setWidth 32).toNat = a ∧ (∃ v, x.st.node? a = some (.n v)),
       need := beNeed }
    (fun x a => (x.st.decodeN a).map (litNameOk x.env))

end ConLecheX86.F2.Prove.F9.PinsC
