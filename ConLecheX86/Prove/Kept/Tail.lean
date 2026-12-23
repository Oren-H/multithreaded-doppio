import X86WP.Mech.Contract
import X86WP.Heap.Bridge
import X86WP.Compose
import X86WP.Core
import X86WP.Heap.Extra

open Kraken.X64

open Std Std.ExtHashMap
open Kraken.X64.SysV (Call Ret SavedRegs)
open Kraken.X64.Stack (EntryAligned RetCell)
open X86WP X86WP.Heap X86WP.Mech

namespace ConLecheX86.Prove.Kept.Tail

variable {α β : Type}

/-- **The inverse of `sysv_call_heap`.** One heap assertion with the return cell and the reservation region in
front is Kraken's System V entry memory. -/
theorem call_of_heap {d : Nat} {P : SepProp} {ra : Int64} {s : MachineData} (hal : EntryAligned s)
    (hdf : s.df = false) (hd : d ≤ 2 ^ 64)
    (h : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗ P) :
    Call d (SepProp.Satisfies P) ra s :=
  ⟨hal, hdf, sep_mono (fun _ h => h) (fun _ h => sat_split_region hd h) (sat_split_retCell h)⟩

/-- **An outcome of a tail-called contract is an outcome of the caller's contract.** The state `s` at the jump
keeps the caller's entry stack pointer, callee-saved registers and `Kept` part; the callee was handed the frame
`F ∗ R` (`F` the caller's own cells); the caller's post, results and ends follow from the callee's. -/
theorem outcome_tail {c : Contract β} {c' : Contract α} {d : Nat} {x : β} {g : α} {F R : SepProp}
    {ra : Int64} {s t : MachineData} {st : MachineState} (h : c.Outcome d x (F ∗ R) ra s st)
    (hrsp : s.regs.rsp = t.regs.rsp) (hsaved : SavedRegs t s) (hkept : Kept t s)
    (hpost : ∀ s', (c.post x s.noMem s' ∗ F) ⊢ c'.post g t.noMem s')
    (hres : ∀ s', c.res x s.noMem s' → c'.res g t.noMem s')
    (hends : ∀ a s', c.ends x s.noMem a s' → c'.ends g t.noMem a s') :
    c'.Outcome d g R ra t st := by
  rcases h with ⟨hpc, ⟨hrsp', hdf', hsv, hm⟩, hk, hr⟩ | ⟨he, hm⟩
  · left
    refine ⟨hpc, ⟨?_, hdf', ?_, ?_⟩, ?_, hres _ hr⟩
    · rw [hrsp', hrsp]
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsaved
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsv
      exact ⟨g1.trans h1, g2.trans h2, g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6⟩
    · rw [hrsp] at hm
      refine sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h =>
        SepProp.Satisfies.mono ?_ h) h) hm
      rw [← SepProp.sepConj_assoc]
      exact SepProp.sepConj_mono_left (hpost _)
    · obtain ⟨k1, k2, k3, k4⟩ := hk
      obtain ⟨j1, j2, j3, j4⟩ := hkept
      exact ⟨k1.trans j1, k2.trans j2, k3.trans j3, k4.trans j4⟩
  · right
    refine ⟨hends _ _ he, SepProp.Satisfies.mono ?_ hm⟩
    rw [← SepProp.sepConj_assoc]
    exact SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

open X86WP.Heap.SepProp in
/-- Two ghost values out of a post `∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b`. -/
theorem sat_open2 {α β : Type} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F)) : ∃ a b, φ a b ∧ m ⊨ A ∗ B ∗ (C a b ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, hh.1, h, hh.2, hk⟩

/-- `sat_open2` under a WP judgement. -/
theorem wpS_open2 [XHost] {α β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp}
    (h : ∀ a b, φ a b → wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ (C a b ∗ F)))) :
    wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F))) :=
  fun m hm => let ⟨a, b, hφ, hm'⟩ := sat_open2 hm; h a b hφ m hm'

open X86WP.Heap.SepProp in
/-- Every part but the frame `R` is dropped into `anyHeap`. -/
theorem any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

open X86WP.Heap.SepProp in
/-- One part next to `anyHeap` is absorbed into it. -/
theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

end ConLecheX86.Prove.Kept.Tail
