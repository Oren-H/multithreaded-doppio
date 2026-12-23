import ConLecheX86.F2.Entries.FoldHost

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Check (CallArgs bytesOf textImage)
open ConLecheX86.Check.V2 (InBlock ImageSet)

namespace ConLecheX86.F2.Entries

/-- A cell of the region the fold may be handed: read-write in the work region, read-only in the pin data or in
the text's image. -/
def RegionCell [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) (x : BitVec 64) : HeapCell → Prop
  | .rw _ => InBlock a.work a.wlen x.toNat
  | .ro _ => InBlock a.pins a.pb.size x.toNat ∨ ImageSet code ro k0 k1 x.toNat

/-- `P`, held by a heap whose every cell satisfies `Q` and which holds no mapping token. -/
def SupportedIn (Q : BitVec 64 → HeapCell → Prop) (P : SepProp) : SepProp :=
  ⟨fun h => P.holds h ∧ (∀ x c, h.phys x = some c → Q x c) ∧ ∀ x, h.mapped x = false⟩

/-- The work region of the memory `m` holds the bytes `w`. -/
def WorkBytes (m : Mem 64) (a : CallArgs) (w : List (BitVec 8)) : Prop :=
  w.length = a.wlen ∧
    ∀ (i : Nat) (hi : i < w.length), m.get? (a.work + BitVec.ofNat 64 i) = some (UInt8.ofBitVec w[i])

/-- The first call's host is of the fold's shape: it grants everything `FoldHostOK` asks (and the input). -/
theorem foldHostOK_first [h : Host] {code ro : Program} {k0 k1 : Nat} (a : CallArgs) (t : MachineData) :
    FoldHostOK (ConLecheX86.Engine.xhostOf code ro k0 k1 a t) code ro k0 k1 a := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro j hj; exact Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))
  · intro j hj; exact Or.inl (Or.inl ⟨j, hj, rfl⟩)
  · intro j hj; exact Or.inl ⟨j, hj, rfl⟩
  · intro x hx; exact Or.inr (Or.inr (Or.inr hx))

end ConLecheX86.F2.Entries
