import ConLecheX86.Prove.F10.PrepC
import ConLecheX86.Prove.F10.PrepWords
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.Prove.F10.Prep
open ConLecheX86.Prove.F1 (GiveUpAt)

namespace ConLecheX86.Prove.F10.Prepare

/-! ## The model's values of a call -/

variable [XHost]

/-! ## The cut table -/

/-! ## Helpers -/

omit [XHost] in
theorem any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

omit [XHost] in
theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

/-- Drop every part of a memory fact but the frame `R`. -/
macro "give_mem " h:ident : tactic =>
  `(tactic| (replace $h := any_frame $h; repeat (first | with_reducible exact $h | replace $h := any_absorb $h)))

/-! ## The entry: the prologue, the N and top tests, the clearing of the pick table -/

end ConLecheX86.Prove.F10.Prepare
