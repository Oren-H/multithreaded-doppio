import ConLecheX86.Prove.F9.ClCheck
import ConLecheX86.Prove.F0.EntryLayoutSlices

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.Prove.F0.Layout (Args entryLayoutCV1 readCells cellsAt writesV1 offs zeroOffs at' nb cellsAt_filter)
open ConLecheX86.Model.Layout (S_WBASE S_IN_LEN S_WORK_LEN S_STACK_TOP W_STACK_HI W_STACK_LO C_STACK_SLACK W_END)
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F9.Decl (room)

namespace ConLecheX86.Prove.F9.ClCheck.EL

/-! ## Numbers -/

variable [XHost]

/-! ## The fields -/

def elx (a : CallArgs) : Args := ⟨Wof a, a.b.size, Lof a, fun _ => 0#64⟩

def ElF (a : CallArgs) : SepProp :=
  ((Wof a + 64#64) ↦₆₄ 4611686018427387904#64) ∗ ((Wof a + 1408#64) ↦₆₄ a.inp) ∗ ((Wof a + 1416#64) ↦₆₄ a.pins) ∗
    ((Wof a + 1424#64) ↦₆₄ BitVec.ofNat 64 a.pb.size) ∗ cellsAt (Wof a) (zeroOffs.map (·, 0#64))

/-- A return of `entry_layout`: the work region from W' holds `W_END` bytes. -/
def ElOK (a : CallArgs) : Prop := W_END ≤ Lof a

/-- The stack top (the S_STACK_TOP word): W' + W_STACK_HI. -/
def top (a : CallArgs) : BitVec 64 := Wof a + BitVec.ofNat 64 W_STACK_HI

def lo (a : CallArgs) : BitVec 64 := Wof a + BitVec.ofNat 64 W_STACK_LO

/-- The words `entry_layout` writes but the stack top. -/
def writesNoTop (W : BitVec 64) (inl : Nat) : List (Nat × BitVec 64) :=
  (writesV1 W inl).filter (fun x => !decide (x.1 = S_STACK_TOP))

/-- What `entry_layout` leaves beside the stack top word: the three words it read, the rest of its words, the
frame. -/
def ElOut (a : CallArgs) : SepProp :=
  readCells (Wof a) (elx a) ∗ cellsAt (Wof a) (writesNoTop (Wof a) a.b.size) ∗ ElF a

/-- The zero bytes from W' + 2 MiB on but the call slot below the stack top. -/
def Hole (a : CallArgs) : SepProp :=
  zbytes (Wof a + 2097152#64) (W_STACK_HI - 8 - 2097152) ∗ zbytes (top a) (Lof a - W_STACK_HI)

end ConLecheX86.Prove.F9.ClCheck.EL
