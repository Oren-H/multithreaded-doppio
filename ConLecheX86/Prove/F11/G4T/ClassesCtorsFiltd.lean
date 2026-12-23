import ConLecheX86.Prove.F11.G4T.ClassesCtorsLemmas
import ConLecheX86.Prove.F11.G4T.FiltdModel
import ConLecheX86.Prove.F11.StreamForm
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.G4T.NSpec
import ConLecheX86.Prove.F11.G4T.ASpec
import ConLecheX86.Prove.F11.G4T.FiltdMem
import ConLecheX86.Prove.F11.G4T.FiltdRegs
import ConLecheX86.Prove.F11.G4T.MinorSlotSpec
import ConLecheX86.Prove.F11.TierCall
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4T.ClassesCtors.Filtd

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4T.ClassesCtors
open ConLecheX86.Prove.F11.G4T.Code.IbClassesCtors (code b5)

def b5a : Program := ⸨prog|
ib_classes_ctors__filtd:
  testq %r8, %r8
  je cl_exhausted
  movq %r8, 64(%rsp)
  movq 0(%rax), %rax
  movl 32(%rax), %eax
  movq %rax, 104(%rsp)
  movq 16(%rsp), %rdi
  movq %rbx, %rsi
  movq 48(%rsp), %rax
  movl 0(%rax), %edx
  callq ib_class_minor_slot
  movq %rax, 72(%rsp)
  movq %rdx, 80(%rsp)
  movq 48(%rsp), %rax
  movl 8(%rax), %edi
  movq 104(%rsp), %rsi
  movq 0(%rsp), %rax
  movl 12(%rax), %edx
  movl 0(%rax), %ecx
  addq %rcx, %rdx
  callq ib_open_pis
  testq %rax, %rax
  je cl_exhausted⸩

/-- `b5` from the JOIN on. -/
def b5b : Program := ⸨prog|
  movq %rdx, 88(%rsp)
  movq 0(%rsp), %rdi
  movq 72(%rsp), %rsi
  movq 80(%rsp), %rdx
  movq 88(%rsp), %rcx
  movq 48(%rsp), %rax
  movl 8(%rax), %r8d
  callq ib_class_fields_of
  movq %rax, 96(%rsp)
  movl $64, %edi
  callq ib_alloc
  movq %rax, 112(%rsp)
  movq 0(%rsp), %rcx
  movq %rcx, 0(%rax)
  movq 8(%rsp), %rcx
  movq %rcx, 8(%rax)
  movq 32(%rsp), %rcx
  movl %ecx, 16(%rax)
  movq 48(%rsp), %rcx
  movl 8(%rcx), %ecx
  movl %ecx, 20(%rax)
  movq 24(%rsp), %rcx
  movq %rcx, 24(%rax)
  movq 88(%rsp), %rcx
  movq %rcx, 32(%rax)
  movq 56(%rsp), %rcx
  movq %rcx, 40(%rax)
  movq 64(%rsp), %rcx
  movq %rcx, 48(%rax)
  movq 96(%rsp), %rcx
  movq %rcx, 56(%rax)
  movq %rax, %rdi
  callq ib_class_fields_agree
  movq %r12, %rdi
  movq 48(%rsp), %rsi
  callq ib_target_ctor_at
  movq 24(%r12), %rdi
  movl 8(%r12), %esi
  movl %eax, %edx
  callq ib_inst_pis_with
  testq %rax, %rax
  je cl_exhausted
  movq 48(%rsp), %rcx
  movl 0(%rcx), %edx
  movl %edx, 0(%r13)
  movl 8(%rcx), %edx
  movl %edx, 4(%r13)
  movl %eax, 8(%r13)
  movq 104(%rsp), %rax
  movl %eax, 12(%r13)
  movq 96(%rsp), %rax
  movq %rax, 16(%r13)
  addq $24, %r13
  addq $1, %rbp
  jmp ib_classes_ctors__ctor⸩

set_option maxRecDepth 16384 in
/-- The fragment and the rest are `b5` (the text unchanged). -/
theorem b5_eq : b5 = b5a ++ b5b := by rfl

theorem b5a_len : b5a.length = 24 := by rfl

/-- The region's fragment sits at `k + 58` of the host (`b0 ... b4` are 58 items). -/
theorem infix_b5a {k : Nat} [XHost] (hk : XInfixAt code k) : XInfixAt b5a (k + 58) := by
  have h1 : XInfixAt b5 (k + 58) := by
    have h := ((hk.append_left).append_left).append_right
    have e : (Code.IbClassesCtors.b0 ++ Code.IbClassesCtors.b1 ++ Code.IbClassesCtors.b2 ++
        Code.IbClassesCtors.b3 ++ Code.IbClassesCtors.b4).length = 58 := by rfl
    rwa [e] at h
  rw [b5_eq] at h1
  exact h1.append_left

/-- The fall-through of the region's fragment is the JOIN. -/
theorem fall_join {k : Nat} : k + 58 + b5a.length = k + 82 := by rw [b5a_len]

/-! ## Cutting the frame's slots -/

section Mem
variable [XHost]

/-- One cut of owned bytes, at named addresses and sizes. -/
theorem region_cut (a b : BitVec 64) (i j n : Nat) (hb : a + BitVec.ofNat 64 i = b) (hn : i + j = n)
    (hle : n ≤ 2 ^ 64) : memRegion a n = memRegion a i ∗ memRegion b j := by
  subst hb hn; exact memRegion_split a i j hle

/-- Two offsets from one base. -/
theorem addr_step (r : BitVec 64) (k i : Nat) :
    r + BitVec.ofNat 64 k + BitVec.ofNat 64 i = r + BitVec.ofNat 64 (k + i) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem ro_cell157 (a : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (hj : j < ws.length) :
    (a ↦₆₄ᵣ* ws) = ((a + BitVec.ofNat 64 (8 * j)) ↦₆₄ᵣ ws.getD j 0#64) ∗
      ((a ↦₆₄ᵣ* ws.take j) ∗ ((a + BitVec.ofNat 64 (8 * j) + 8#64) ↦₆₄ᵣ* ws.drop (j + 1))) := by
  first
    | exact X86WP.Heap.WordList.wordsRO_cell a ws j hj
    | rw [ConLecheX86.WordArrays.wordsRO_split a ws j hj, ConLecheX86.WordArrays.ofNat_mul8,
        sepConj_left_comm]

/-- The 56 bytes of the frame's slots `64(b) ... 112(b)`, cut as the region writes them: `64` the filter's count,
`72` the ih payload, `80` its count, `88 ... 96` untouched (the JOIN writes `88`), `104` the first entry's type,
`112` untouched. -/
theorem slots_split (b : BitVec 64) :
    memRegion (b + 64#64) 56 = memRegion (b + 64#64) 8 ∗ memRegion (b + 72#64) 8 ∗
      memRegion (b + 80#64) 8 ∗ memRegion (b + 88#64) 16 ∗ memRegion (b + 104#64) 8 ∗
      memRegion (b + 112#64) 8 := by
  rw [region_cut (b + 64#64) (b + 72#64) 8 48 56 (addr_step b 64 8) rfl (by decide),
    region_cut (b + 72#64) (b + 80#64) 8 40 48 (addr_step b 72 8) rfl (by decide),
    region_cut (b + 80#64) (b + 88#64) 8 32 40 (addr_step b 80 8) rfl (by decide),
    region_cut (b + 88#64) (b + 104#64) 16 16 32 (addr_step b 88 16) rfl (by decide),
    region_cut (b + 104#64) (b + 112#64) 8 8 16 (addr_step b 104 8) rfl (by decide)]

/-- A subtraction that does not wrap. -/
theorem sub_toNat {x y : BitVec 64} (h : y.toNat ≤ x.toNat) : (x - y).toNat = x.toNat - y.toNat := by
  have := x.isLt; have := y.isLt
  simp only [BitVec.toNat_sub]; omega

/-- A weaker precondition (the heap layer's assertion is monotone in `wpS`). -/
theorem wpS_pre {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (h : P ⊢ P') (hw : wpS p Q E s (SepProp.Satisfies P')) :
    wpS p Q E s (SepProp.Satisfies P) := fun m hm => hw m (SepProp.Satisfies.mono h hm)

/-- Everything but the caller's frame (the last conjunct) is any heap. -/
theorem any_last {P R : SepProp} : (P ∗ R) ⊢ anyHeap ∗ R :=
  sepConj_mono (entails_anyHeap _) (entails_refl _)

/-- One conjunct peeled on the way to the caller's frame. -/
theorem any_tail {A Q R : SepProp} (h : Q ⊢ anyHeap ∗ R) : (A ∗ Q) ⊢ anyHeap ∗ R := by
  refine entails_trans (sepConj_mono_right h) ?_
  rw [← sepConj_assoc]
  exact sepConj_mono (entails_anyHeap _) (entails_refl _)

/-- One factor picked out of an assertion, the rest kept (the head). -/
theorem pick_here {A B : SepProp} : (A ∗ B) ⊢ A ∗ B :=
  entails_refl _

/-- One factor picked out of an assertion, one conjunct stepped over. -/
theorem pick_next {A X B C : SepProp} (h : B ⊢ X ∗ C) : (A ∗ B) ⊢ X ∗ (A ∗ C) := by
  refine entails_trans (sepConj_mono_right h) ?_
  rw [sepConj_left_comm]
  exact entails_refl _

/-- A pure fact of an assertion, with everything else any heap. -/
theorem pure_last {φ : Prop} {Q : SepProp} : (⌜φ⌝ ∗ Q) ⊢ ⌜φ⌝ ∗ anyHeap :=
  sepConj_mono (entails_refl _) (entails_anyHeap _)

/-- A pure fact reached through a left-nested conjunct. -/
theorem pure_left {A B : SepProp} {φ : Prop} (h : A ⊢ ⌜φ⌝ ∗ anyHeap) : (A ∗ B) ⊢ ⌜φ⌝ ∗ anyHeap := by
  refine entails_trans (sepConj_mono_left h) ?_
  rw [sepConj_assoc]
  exact sepConj_mono (entails_refl _) (entails_anyHeap _)

/-- One conjunct peeled on the way to a pure fact. -/
theorem pure_tail {A Q : SepProp} {φ : Prop} (h : Q ⊢ ⌜φ⌝ ∗ anyHeap) : (A ∗ Q) ⊢ ⌜φ⌝ ∗ anyHeap := by
  refine entails_trans (sepConj_mono_right h) ?_
  rw [sepConj_pure_left_comm]
  exact sepConj_mono (entails_refl _) (entails_anyHeap _)

/-- A pure fact read off a satisfied assertion. -/
theorem sat_pure {φ : Prop} {m : DataMem} (h : m ⊨ ⌜φ⌝ ∗ anyHeap) : φ := by
  obtain ⟨hp, hh, hk⟩ := h
  rw [pure_sepConj] at hh
  exact hh.1

/-- An existential view opened in a `wpS` precondition. -/
theorem Satisfies.exists_elim {α : Type} {f : α → SepProp} {m : DataMem} (h : m ⊨ ∃∗ x, f x) :
    ∃ x, m ⊨ f x := by
  obtain ⟨hp, hh, hk⟩ := h
  obtain ⟨x, hx⟩ := hh
  exact ⟨x, hp, hx, hk⟩

/-- `wpS` with an existential precondition: one witness at a time. -/
theorem wpS_openEx {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {f : α → SepProp} (h : ∀ x, wpS p Q E s (SepProp.Satisfies (f x))) :
    wpS p Q E s (SepProp.Satisfies (∃∗ x, f x)) :=
  fun m hm => let ⟨x, hx⟩ := Satisfies.exists_elim hm; h x m hx

/-- A pure fact of the precondition, taken without changing it. -/
theorem wpS_takePureIn {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {φ : Prop} (hp : P ⊢ ⌜φ⌝ ∗ anyHeap)
    (h : φ → wpS p Q E s (SepProp.Satisfies P)) : wpS p Q E s (SepProp.Satisfies P) :=
  fun m hm => h (sat_pure (SepProp.Satisfies.mono hp hm)) m hm

end Mem

/-! ## The region -/

variable [XHost] (T : TierI)

end ConLecheX86.Prove.F11.G4T.ClassesCtors.Filtd
