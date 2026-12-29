import Kraken.OmniSemantics

/-!
# Runs with checked accesses, for both instruction sets

`AllP` is Kraken's `Effects.All` with every access request checked. The checker's theorem uses the same definition for
x86-64 (`V2.AllP`, `ConLecheStatement/TwoCalls.lean`); here it is over the data of either machine.
-/

namespace X86Arm

open Kraken (Effects MachineState AddressBound require_access)

/-- Every address of the span lies in `S`. -/
def SpanIn (S : Nat → Prop) (r : Std.Rco AddressBound) : Prop :=
  ∀ x : Nat, r.lower.val ≤ x → x < r.upper.val → S x

/-- Every path ends in `post`, no path faults, and every access lies where it may. -/
def AllP {Data : Type} (Rd Wr : Nat → Prop) (Ex : Std.Rco Int64 → Prop) (post : MachineState Data → Prop) :
    Effects Data → Prop
  | .done a => post a
  | .unimplemented _ => False
  | .gp_unaligned .. => False
  | .divide_error => False
  | .unaligned_sp .. => False
  | .nonmem_load .. => False
  | .nonmem_store .. => False
  | .nonmem_rmw .. => False
  | @Effects.undefined _ α _ cont => ∀ v : α, AllP Rd Wr Ex post (cont v)
  | .require_read_access r cont => SpanIn Rd r ∧ AllP Rd Wr Ex post (cont ())
  | .require_write_access r cont => SpanIn Wr r ∧ AllP Rd Wr Ex post (cont ())
  | .require_exec_access p cont => Ex p ∧ AllP Rd Wr Ex post (cont ())

/-- The `n` bytes from `addr` on, which may wrap past the top, lie in `S`. -/
def BytesIn (S : Nat → Prop) (addr : BitVec 64) (n : UInt64) : Prop :=
  let start : AddressBound := addr.toFin.castSucc
  let stop := start.val + n.toNat
  if h : stop ≤ UInt64.size then SpanIn S ⟨start, ⟨stop, Nat.lt_succ_of_le h⟩⟩
  else SpanIn S ⟨start, Fin.last UInt64.size⟩ ∧
    SpanIn S ⟨0, ⟨stop - UInt64.size, by have := n.toNat_lt_size; omega⟩⟩

variable {Data : Type} {Rd Wr : Nat → Prop} {Ex : Std.Rco Int64 → Prop} {post : MachineState Data → Prop}

theorem allP_read (addr : BitVec 64) (n : UInt64) (ok : Unit → Effects Data) :
    AllP Rd Wr Ex post (require_access .require_read_access addr n ok) ↔
      BytesIn Rd addr n ∧ AllP Rd Wr Ex post (ok ()) := by
  unfold require_access BytesIn
  dsimp only
  split <;> simp only [AllP, and_assoc]

theorem allP_write (addr : BitVec 64) (n : UInt64) (ok : Unit → Effects Data) :
    AllP Rd Wr Ex post (require_access .require_write_access addr n ok) ↔
      BytesIn Wr addr n ∧ AllP Rd Wr Ex post (ok ()) := by
  unfold require_access BytesIn
  dsimp only
  split <;> simp only [AllP, and_assoc]

end X86Arm
