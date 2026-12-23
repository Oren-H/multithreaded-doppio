import ConLecheX86.Prove.F11.G2.SumCtorSeg

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G2.SumCtor

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Leaf
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

section S2

variable [XHost] (T : TierI)

omit [XHost] in
/-- The segment's directives. -/
theorem seg2_code : b0.drop 60 = ⸨prog|
  movq 32(%rbx), %rdi
  callq ib_param_levels
  movl 0(%rbp), %edi
  movl %eax, %esi
  callq st_mk_const
  movq %rax, 40(%rsp)
  movq 32(%rsp), %rdi
  callq spine_len
  cmpl 40(%rsp), %edx
  jne cl_decline
  movl 12(%rbp), %ecx
  addq %r13, %rcx
  cmpq %rcx, %rax
  jne cl_decline⸩ ++ b0.drop 74 := by rfl

/-- `m ⊨ anyHeap ∗ R` from `h : m ⊨ anyHeap ∗ (A₁ ∗ (… ∗ R))`, by forward steps only. -/
local syntax "seg2_xdrop " ident : tactic
macro_rules
  | `(tactic| seg2_xdrop $h) =>
    `(tactic| ((repeat (replace $h := ConLecheX86.Prove.F7.any_absorb $h)); exact $h))

omit [XHost] in
/-- A level-list handle that decodes is a node (`GenMk.live_of_decodeLs`). -/
theorem seg2_node_of_decodeLs {st : Store} {h : Handle} (hd : (st.decodeLs h).isSome) :
    ∃ us, st.node? h = some (.ls us) := by
  have hne : st.viewLs? h ≠ none := by
    intro h0
    rw [Store.decodeLs, h0] at hd
    simp at hd
  unfold Store.viewLs? at hne
  split at hne
  · exact ⟨_, ‹_›⟩
  · exact absurd rfl hne

omit [XHost] in
/-- The sixteenth factor of a right-nested chain replaced (the chunks `ROCells` of a segment point's memory). -/
theorem seg2_at16 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 X Y Z : SepProp} (h : X ⊢ Y) :
    A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ A12 ∗ A13 ∗ A14 ∗ A15 ∗ X ∗ Z ⊢
      A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ A12 ∗ A13 ∗ A14 ∗ A15 ∗ Y ∗ Z := by
  iterate 15 apply sepConj_mono_right
  exact sepConj_mono_left h

end S2

end ConLecheX86.Prove.F11.G2.SumCtor
