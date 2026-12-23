import ConLecheX86.Prove.F11.G2.SumCtorSeg

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G2.SumCtor

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Leaf
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

local syntax "xcallIEk " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallIEk $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.Prove.F11.wpS_callIE _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

/-- `b0.drop 39` to `b0.drop 60`: instructions 38-58. -/
theorem seg1_drop39 : b0.drop 39 = ⸨prog|
  movq %r13, %rdi
  movl 4(%rbp), %esi
  xorl %edx, %edx
  callq ib_open_pis
  testq %rax, %rax
  je cl_decline
  movq %rdx, %rsi
  movq 8(%rsp), %rdi
  movq %r13, %rdx
  xorl %ecx, %ecx
  callq ib_check_struct_doms
  testl %eax, %eax
  je cl_decline
  movl 8(%r12), %edi
  movq 32(%rsp), %rsi
  movq %r13, %rdx
  callq ib_open_pis
  testq %rax, %rax
  je cl_decline
  movq %rax, 32(%rsp)
  movq %rdx, 16(%rsp)⸩ ++ b0.drop 60 := rfl

section Seg1

variable [XHost] (T : TierI)

omit [XHost] in
theorem seg1_live_of_view {st : Store} {f : Handle} {i : Nat} {ty : Handle}
    (hv : st.viewE? f = some (.fvar i ty)) : LiveE st f := by
  show (st.viewE? f).isSome; rw [hv]; rfl

omit [XHost] in
theorem seg1_sub_toNat_le {a b : BitVec 64} (h : a.toNat ≤ b.toNat) : (b - a).toNat = b.toNat - a.toNat := by
  rw [BitVec.toNat_sub]; have := a.isLt; have := b.isLt; omega

theorem seg1_room_rd {rt rl F : BitVec 64} {n : Nat} (hw : WrOK rt (rl.toNat - rt.toNat))
    (h1 : rt.toNat ≤ F.toNat) (h2 : F.toNat + n ≤ rl.toNat) : RdOK F n :=
  RdOK.within_wr hw (by rw [seg1_sub_toNat_le h1]; omega)

omit [XHost] in
theorem seg1_sat_pure2 {φ ψ : Prop} {X : SepProp} {m : DataMem} (hm : m ⊨ ⌜φ⌝ ∗ (⌜ψ⌝ ∗ X)) : φ ∧ ψ := by
  obtain ⟨h, hh, -⟩ := hm; rw [pure_sepConj, pure_sepConj] at hh; exact ⟨hh.1, hh.2.1⟩

theorem seg1_wpS_pure2 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {φ ψ : Prop} {Y : SepProp} (h : φ → ψ → wpS p Q E s (SepProp.Satisfies Y)) :
    wpS p Q E s (SepProp.Satisfies (⌜φ⌝ ∗ (⌜ψ⌝ ∗ Y))) := fun m hm => by
  have ⟨h1, h2⟩ := seg1_sat_pure2 hm
  rw [pure_sepConj_of_true h1, pure_sepConj_of_true h2] at hm
  exact h h1 h2 m hm

omit [XHost] in
theorem seg1_out_pull (A B C D E : SepProp) (φ ψ : Prop) :
    A ∗ (B ∗ (C ∗ ((emp ∗ (⌜φ⌝ ∗ (⌜ψ⌝ ∗ D))) ∗ E))) = ⌜φ⌝ ∗ (⌜ψ⌝ ∗ (A ∗ (B ∗ (C ∗ (D ∗ E))))) := by
  rw [emp_sepConj, sepConj_assoc, sepConj_assoc]
  rw [sepConj_pure_left_comm C φ, sepConj_pure_left_comm B φ, sepConj_pure_left_comm A φ]
  rw [sepConj_pure_left_comm C ψ, sepConj_pure_left_comm B ψ, sepConj_pure_left_comm A ψ]

omit [XHost] in
theorem seg1_ent_last (A R : SepProp) : A ∗ R ⊢ anyHeap ∗ R := sepConj_mono_left (SepProp.entails_anyHeap _)

omit [XHost] in
theorem seg1_ent_skip {A X R : SepProp} (h : X ⊢ anyHeap ∗ R) : A ∗ X ⊢ anyHeap ∗ R := by
  refine SepProp.entails_trans (sepConj_mono_right h) ?_
  rw [← sepConj_assoc]
  exact sepConj_mono_left (SepProp.entails_anyHeap _)

/-- Everything but the caller's frame `R` given up as any heap. -/
macro "seg1Drop" : tactic =>
  `(tactic| repeat (first | exact seg1_ent_last _ _ | apply seg1_ent_skip))

omit [XHost] in
/-- A W_IB list is a span of `4 n` bytes. -/
theorem seg1_ibList_mem (L : BitVec 64) (vs : List (BitVec 32)) (h : 4 * vs.length ≤ 2 ^ 64) :
    IbList L vs ⊢ memRegion L (4 * vs.length) := by
  induction vs generalizing L with
  | nil => rw [List.length_nil, Nat.mul_zero, memRegion_zero]; exact SepProp.entails_refl _
  | cons v vs ih =>
    have hm : 4 * (v :: vs).length = 4 + 4 * vs.length := by simp; omega
    rw [hm, memRegion_split L 4 (4 * vs.length) (by rw [← hm]; exact h)]
    show (L ↦₃₂ v) ∗ IbList (L + 4#64) vs ⊢ _
    refine sepConj_mono ?_ (ih (L + 4#64) (by simp at h; omega))
    have := pointsToBytes_memRegion L (unpack32 v)
    rw [← pointsTo32_eq_pointsToBytes] at this; exact this

omit [XHost] in
/-- **The room between the first list and the field list**: the rest of the first room, the second telescope's
room (its list given back as bytes), the junk before the field list, as one span. -/
theorem seg1_join {X rt0 L rt1 Y : BitVec 64} {k : Nat} {hs : List Handle}
    (hX : X.toNat = k) (h0 : k ≤ rt0.toNat) (h1 : rt0.toNat ≤ L.toNat)
    (h2 : L.toNat + 4 * hs.length ≤ rt1.toNat) (h3 : rt1.toNat ≤ Y.toNat) :
    memRegion X (rt0.toNat - k) ∗ (memRegion rt0 (L.toNat - rt0.toNat) ∗ (IbList L (u32s hs) ∗
      (memRegion (L + BitVec.ofNat 64 (4 * hs.length)) (rt1.toNat - (L.toNat + 4 * hs.length)) ∗
        memRegion rt1 (Y.toNat - rt1.toNat)))) ⊢ memRegion X (Y.toNat - k) := by
  have hr1 := rt1.isLt
  have hl : (u32s hs).length = hs.length := by simp [u32s]
  have eL : (L + BitVec.ofNat 64 (4 * hs.length)).toNat = L.toNat + 4 * hs.length := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hm := seg1_ibList_mem L (u32s hs) (by rw [hl]; omega)
  rw [hl] at hm
  have k1 : memRegion L (4 * hs.length) =
      memRegion L ((L + BitVec.ofNat 64 (4 * hs.length)).toNat - L.toNat) := by
    rw [eL]; congr 1; omega
  have k2 : memRegion (L + BitVec.ofNat 64 (4 * hs.length)) (rt1.toNat - (L.toNat + 4 * hs.length)) =
      memRegion (L + BitVec.ofNat 64 (4 * hs.length)) (rt1.toNat - (L + BitVec.ofNat 64 (4 * hs.length)).toNat) := by
    rw [eL]
  rw [k1] at hm
  rw [k2]
  subst hX
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hm))) ?_
  rw [← junk_join (a := X) (b := rt1) (c := Y) (by omega) h3,
    ← junk_join (a := X) (b := L + BitVec.ofNat 64 (4 * hs.length)) (c := rt1) (by omega) (by omega),
    ← junk_join (a := X) (b := L) (c := L + BitVec.ofNat 64 (4 * hs.length)) (by omega) (by omega),
    ← junk_join (a := X) (b := rt0) (c := L) h0 h1]
  simp only [sepConj_assoc]
  exact SepProp.entails_refl _

/-- A copy of a record of the chunks taken into the memory assertion of a WP goal. -/
theorem seg1_take {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) {P Q : SepProp}
    {p : Program} {Qp : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    (he : P ⊢ ROCells R ∗ Q) (hw : wpS p Qp E s (SepProp.Satisfies ((a ↦₆₄ᵣ* rec) ∗ (ROCells R ∗ Q)))) :
    wpS p Qp E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono (SepProp.entails_trans he
    (SepProp.entails_trans (sepConj_mono_left (ro_take h)) (by xent))) hm) hw

end Seg1

end ConLecheX86.Prove.F11.G2.SumCtor
