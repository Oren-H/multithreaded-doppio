import Kraken.X64.Parser
import AsmRead
import ConLecheX86.Prove.F10.HoistPM
import ConLecheX86.Prove.F10.HoistPS
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.Prove.F10.Prep
open ConLecheX86.Prove.F1 (GiveUpAt)

namespace ConLecheX86.Prove.F10.Hoist

variable [XHost]

/-! ## The model's values of a call -/

/-! ## The geometry of the hoist area -/

/-! ## The images and the memory -/

/-! ## What the cuts know -/

/-! ## The cut table -/

/-! ## Helpers of every region -/

omit [XHost] in
theorem any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

omit [XHost] in
theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

/-- Drop every part of a memory fact but the frame `R`. -/
macro "hgive_mem " h:ident : tactic =>
  `(tactic| (replace $h := any_frame $h; repeat (first | with_reducible exact $h | replace $h := any_absorb $h)))

end ConLecheX86.Prove.F10.Hoist
