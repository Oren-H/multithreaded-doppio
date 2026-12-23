import ConLecheX86.F2.Entries.Invariant
import ConLecheX86.Compose.HostOf

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Check.V2 (InBlock WriteSet ReadSet ImageSet ExecIn step1P callStep)

namespace ConLecheX86.F2.Entries

/-- The call arguments with an empty input (address kept, no bytes). -/
def noInput (a : CallArgs) : CallArgs := { a with b := ByteArray.empty }

def foldRd [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (t : MachineData) (x : Nat) : Prop :=
  WriteSet a t x ∨ InBlock a.pins a.pb.size x ∨ ImageSet code ro k0 k1 x

theorem inBlock_zero (p : BitVec 64) (x : Nat) : ¬ InBlock p 0 x := by
  rintro ⟨i, hi, -⟩
  exact Nat.not_lt_zero _ hi

theorem foldRd_eq [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (t : MachineData) :
    foldRd code ro k0 k1 a t = ReadSet code ro k0 k1 (noInput a) t := by
  funext x
  apply propext
  unfold foldRd ReadSet
  have h0 : (noInput a).b.size = 0 := rfl
  rw [h0]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | h | h)
    · exact Or.inl h
    · exact absurd h (inBlock_zero _ _)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

theorem foldStep_eq [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (t : MachineData) :
    step1P (foldRd code ro k0 k1 a t) (WriteSet a t) (ExecIn code k0) Host.exe =
      callStep code ro k0 k1 (noInput a) t := by
  rw [foldRd_eq]
  rfl

abbrev foldHost [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (t : MachineData) : XHost :=
  ConLecheX86.Engine.xhostOf code ro k0 k1 (noInput a) t

/-- **`HostOf` holds of the second call's host**: the 351 fold contracts stated under
`[HostOf code ro]` apply there as they are. -/
theorem hostOf_fold [Host] {code ro : Program} {k0 k1 : Nat} (a : CallArgs) (t : MachineData)
    (hc : ConLecheX86.Check.Code code k0) (hr : ConLecheX86.Check.Code ro k1) :
    @ConLecheX86.Compose.HostOf code ro (foldHost code ro k0 k1 a t) :=
  ConLecheX86.Compose.hostOf_call k0 k1 (noInput a) t hc hr

end ConLecheX86.F2.Entries
