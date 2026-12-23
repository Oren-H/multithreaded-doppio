import ConLecheX86.Prove.F11.Blk.CGLem
import ConLecheX86.Prove.F11.Blk.CGRSt

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 ibAllocC AllocArgs wordsRO_split)
open ConLecheX86.Prove.F11.G0

namespace ConLecheX86.Prove.F11.Blk

variable {σ : Type} [IndCtx σ] [XHost]

omit [IndCtx σ] [XHost] in
theorem cge_getD_drop0 (l : List (BitVec 64)) (n : Nat) : (l.drop n).getD 0 0#64 = l.getD n 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero]

/-- A pure fact at the front of the memory of a `wpS` goal. -/
theorem cge_wpS_pure_front {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {φ : Prop} {P : SepProp} (h : φ → wpS p Q E s (Satisfies P)) :
    wpS p Q E s (Satisfies (⌜φ⌝ ∗ P)) := by
  intro m hm
  rw [pure_sepConj] at hm
  obtain ⟨hh, ⟨hφ, hp⟩, hk⟩ := hm
  exact h hφ m ⟨hh, hp, hk⟩

omit [IndCtx σ] [XHost] in
/-- At a give-up: any heap, the caller's frame `R` kept. -/
theorem cge_any_of {P Q R : SepProp} {m : DataMem} (h : P ⊢ R ∗ Q) (hm : m ⊨ P) : m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono h hm
  rw [SepProp.sepConj_comm] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

end ConLecheX86.Prove.F11.Blk
