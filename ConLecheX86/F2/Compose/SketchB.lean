import ConLecheX86Text.Version14
import ConLecheX86.F2.Compose.SketchA
import ConLecheX86.F2.Entries.InvariantH
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Mech X86WP.Heap SepProp
open ConLecheX86.Check
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Entries
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.F2.Prove.F9.ClCheckCap (PartsCE)

namespace ConLecheX86.F2.Compose.B

abbrev C : Program := ConLecheX86.Text.Version14.code
abbrev R : Program := ConLecheX86.Text.Version14.rodata

/-- **The file of the two entries (`cl_parse`, `cl_fold`) is placed at every host of a checked call.** -/
theorem tail_placed [XHost] [HostOf C R] : ∃ k, XInfixAt ConLecheX86.F2.Entries.tail k := by
  obtain ⟨k, hk⟩ := ConLecheX86.Compose.HostOf.placed (code := C) (ro := R) ConLecheX86.F2.Compose.f2_cl_entry_infix
  exact ⟨_, infix_tail_of_f2 hk⟩

/-- **The parse's contract is monotone in the junction**. -/
theorem goalParse_mono [XHost] {code ro : Program} {k0 k1 : Nat} {J J' : CallArgs → SepProp}
    (hJ : ∀ a, J a ⊢ J' a) (h : GoalParse code ro k0 k1 J) : GoalParse code ro k0 k1 J' := by
  refine Contract.Meets.refine h fun y t _ _ hargs hacc _ => ⟨y, SepProp.emp, ?_, hargs, hacc, fun s => ?_,
    fun _ hr => hr, fun _ _ he => he⟩
  · rw [sepConj_emp]; exact entails_refl _
  · rw [sepConj_emp]
    show (if s.regs.rax.toBitVec = ANS_PARSED then J y ∗ anyHeap else anyHeap) ⊢
      (if s.regs.rax.toBitVec = ANS_PARSED then J' y ∗ anyHeap else anyHeap)
    by_cases hc : s.regs.rax.toBitVec = ANS_PARSED
    · simp only [if_pos hc]; exact sepConj_mono_left (hJ y)
    · simp only [if_neg hc]; exact entails_refl _

/-- **The second call's access facts make its host of the fold's shape**. -/
theorem foldHostOK_of_acc [X : XHost] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} {t : MachineData}
    (h : CallAccFold code ro k0 k1 a t) : @FoldHostOK X.toHost X code ro k0 k1 a :=
  ⟨rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩

/-- **The fold's memory gives the junction**: at a host of a checked call, under the second call's access
facts, `callPreFold` with `InvOfH J` gives `J a` beside anything. The first step of `cl_fold`'s proof after its
guards. -/
theorem fold_pre {code ro : Program} {k0 k1 : Nat} [X : XHost] [hH : HostOf code ro]
    {J : ∀ [XHost], CallArgs → SepProp} {a : CallArgs} {t : MachineData}
    (hacc : CallAccFold code ro k0 k1 a t) :
    callPreFold code ro k0 k1 (InvOfH code ro k0 k1 J) a ⊢ J a ∗ anyHeap := by
  unfold callPreFold
  rw [sepExists_sepConj, sepConj_sepExists]
  refine sepExists_elim fun w => ?_
  rw [sepConj_assoc, sepConj_left_comm]
  refine pure_elim fun ⟨_, hI⟩ => ?_
  rw [sepConj_left_comm]
  exact pre_of_invOfH X (foldHostOK_of_acc hacc) hH hI

def RO2 [Host] (code ro : Program) (k0 k1 : Nat) (a : CallArgs) : SepProp :=
  pointsToBytesRO a.pins (bytesOf a.pb) ∗ textImage code ro k0 k1

end ConLecheX86.F2.Compose.B
