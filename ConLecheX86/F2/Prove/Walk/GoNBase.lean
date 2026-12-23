import ConLecheX86.F2.Prove.Walk.GoPLemmas
import X86WP.Loop.Tactic
import X86WP.Mech.CallRoom
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.WordsAt2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.GoN
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.GoP
open ConLecheX86.F2.Prove.Walk.GoP
open GoCode

/-! ## The state between children -/

/-! ## The cut table -/

variable [XHost]

/-! ## The contract's fields in rewriting form -/

/-! ## Opening a callee's post under `wpS` (the room in front, the frame behind) -/

/-! ## Ends and returns -/

/-! ## The children of a node (handles below it, decodes) -/

/-! ## The facts of the ghost that the walk does not change; a child's call -/

omit [XHost] in
theorem any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

omit [XHost] in
theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

/-- `xdrop h`: from `h : m ⊨ A₁ ∗ (A₂ ∗ (… ∗ R))` close `m ⊨ anyHeap ∗ R` (every part but the last dropped). -/
macro "xdrop " h:ident : tactic => `(tactic| (
  have h0 := any_frame $h
  repeat (first | exact h0 | replace h0 := any_absorb h0)))

end ConLecheX86.F2.Prove.Walk.GoN
