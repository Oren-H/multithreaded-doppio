import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Heap.LendContract
import X86WP.Mech.Conseq
import X86WP.Rules.FlagsMore
import X86WP.Rules.Gap.Stack
import ConLecheX86.Pilot.Words
import ConLecheX86.Pilot.WordArrays
import ConLecheX86.Pilot.NatAdd
import ConLecheX86.Prove.Nat.F3bSpecs
import ConLecheX86.Prove.Nat.Limbs
import ConLecheX86.Prove.F0.GiveUp

open Kraken.X64

open X86WP.Heap X86WP.Mech
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.Nat

set_option linter.unusedSectionVars false

variable [XHost]

/-! ## The kernels on owned buffers (`meets_lend`) -/

/-- What the caller keeps of a kernel's post: the pure fact and the last part (the out buffers). -/
theorem keep_last3 (φ : Prop) (A B C : SepProp) : ⌜φ⌝ ∗ (A ∗ (B ∗ C)) ⊢ (⌜φ⌝ ∗ C) ∗ anyHeap := by
  rw [SepProp.sepConj_comm B C, SepProp.sepConj_left_comm A C B, ← SepProp.sepConj_assoc]
  exact SepProp.sepConj_mono_right (SepProp.entails_anyHeap _)

/-- As `keep_last3`, the out part made of two pieces (`nat_divmod`'s two buffers). -/
theorem keep_last4 (φ : Prop) (A B C D : SepProp) :
    ⌜φ⌝ ∗ (A ∗ (B ∗ (C ∗ D))) ⊢ (⌜φ⌝ ∗ (C ∗ D)) ∗ anyHeap := keep_last3 φ A B (C ∗ D)

/-- `nat_mul` with both inputs owned by the caller (distinct buffers). -/
def natMulOwnC : Contract MulArgs :=
  lendC natMulC (fun x _ => (x.pa ↦₆₄* x.a) ∗ (x.pb ↦₆₄* x.b)) (fun x _ => x.po ↦₆₄* x.o)
    (fun x _ s => ∃∗ o' : List (BitVec 64), ⌜MulResult x s.regs.rax.toBitVec o'⌝ ∗ (x.po ↦₆₄* o'))

theorem natMulOwn_meets {d : Nat} {e : Int64} (h : natMulC.Meets d e) : natMulOwnC.Meets d e := by
  refine meets_lend h _ (fun x _ => (x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b)) _ _
    (fun x _ => Lends.sepConj (Lends.pointsToWords64 _ _) (Lends.pointsToWords64 _ _))
    (fun x _ => by simp only [natMulC]; rw [SepProp.sepConj_assoc]; exact SepProp.entails_refl _)
    (fun x _ s => ?_) (fun x _ s => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (SepProp.NoRO.pointsToWords64 _ _))
  simp only [natMulC]
  refine Lend.post_sepExists fun o' => ?_
  exact keep_last3 _ _ _ _

/-- `nat_divmod` with both inputs owned by the caller (distinct buffers); the two out buffers' words as one pair. -/
def natDivOwnC : Contract DivArgs :=
  lendC natDivC (fun x _ => (x.pa ↦₆₄* x.a) ∗ (x.pb ↦₆₄* x.b)) (fun x _ => (x.pq ↦₆₄* x.q) ∗ (x.pr ↦₆₄* x.r))
    (fun x _ s => ∃∗ w : List (BitVec 64) × List (BitVec 64),
      ⌜DivResult x s.regs.rax.toBitVec s.regs.rdx.toBitVec w.1 w.2⌝ ∗ ((x.pq ↦₆₄* w.1) ∗ (x.pr ↦₆₄* w.2)))

theorem natDivOwn_meets {d : Nat} {e : Int64} (h : natDivC.Meets d e) : natDivOwnC.Meets d e := by
  refine meets_lend h _ (fun x _ => (x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b)) _ _
    (fun x _ => Lends.sepConj (Lends.pointsToWords64 _ _) (Lends.pointsToWords64 _ _))
    (fun x _ => by simp only [natDivC]; rw [SepProp.sepConj_assoc]; exact SepProp.entails_refl _)
    (fun x _ s => ?_) (fun x _ s => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepConj (SepProp.NoRO.pure _)
        (SepProp.NoRO.sepConj (SepProp.NoRO.pointsToWords64 _ _) (SepProp.NoRO.pointsToWords64 _ _)))
  simp only [natDivC]
  refine SepProp.sepExists_elim fun q' => SepProp.sepExists_elim fun r' => ?_
  refine SepProp.entails_trans (keep_last4 _ _ _ _ _) (SepProp.sepConj_mono_left ?_)
  exact SepProp.sepExists_intro (P := fun w : List (BitVec 64) × List (BitVec 64) =>
    ⌜DivResult x s.regs.rax.toBitVec s.regs.rdx.toBitVec w.1 w.2⌝ ∗ ((x.pq ↦₆₄* w.1) ∗ (x.pr ↦₆₄* w.2))) (q', r')

/-- The ghost values of `nat_mul` squaring one buffer: `a * a`, `rdi = rdx`, `rsi = rcx`. -/
structure SqArgs where
  pa : BitVec 64
  po : BitVec 64
  a : List (BitVec 64)
  o : List (BitVec 64)

/-- The `nat_mul` ghost of a squaring. -/
def SqArgs.mul (y : SqArgs) : MulArgs := ⟨y.pa, y.pa, y.po, y.a, y.a, y.o⟩

/-- `nat_mul` reading one owned buffer twice. -/
def natMulSqC : Contract SqArgs where
  pre y _ := (y.pa ↦₆₄* y.a) ∗ (y.po ↦₆₄* y.o)
  args y t := natMulC.args y.mul t
  post y _ s := (y.pa ↦₆₄* y.a) ∗ ∃∗ o' : List (BitVec 64), ⌜MulResult y.mul s.regs.rax.toBitVec o'⌝ ∗ (y.po ↦₆₄* o')
  acc y t := natMulC.acc y.mul t

/-- `nat_mul` with one owned input read as both operands (the caller's ghost says so). -/
def natMulDupC : Contract MulArgs :=
  lendC natMulC (fun x _ => ⌜x.pb = x.pa ∧ x.b = x.a⌝ ∗ (x.pa ↦₆₄* x.a)) (fun x _ => x.po ↦₆₄* x.o)
    (fun x _ s => ∃∗ o' : List (BitVec 64), ⌜MulResult x s.regs.rax.toBitVec o'⌝ ∗ (x.po ↦₆₄* o'))

theorem natMulDup_meets {d : Nat} {e : Int64} (h : natMulC.Meets d e) : natMulDupC.Meets d e := by
  refine meets_lend h _ (fun x _ => ⌜x.pb = x.pa ∧ x.b = x.a⌝ ∗ ((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pa ↦₆₄ᵣ* x.a))) _ _
    (fun x _ => Lends.sepConj (Lends.pure _)
      (Lends.mono (Lends.pointsToWords64 _ _) (Lend.dup (ROPlain.pointsToWords64RO _ _))))
    (fun x _ => ?_) (fun x _ s => ?_) (fun x _ s => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepConj (SepProp.NoRO.pure _) (SepProp.NoRO.pointsToWords64 _ _))
  · simp only [natMulC]
    rw [SepProp.sepConj_assoc]
    refine SepProp.pure_elim fun ⟨h1, h2⟩ => ?_
    rw [h1, h2, SepProp.sepConj_assoc]
    exact SepProp.entails_refl _
  · simp only [natMulC]
    refine Lend.post_sepExists fun o' => ?_
    exact keep_last3 _ _ _ _

theorem natMulSq_meets {d : Nat} {e : Int64} (h : natMulC.Meets d e) : natMulSqC.Meets d e := by
  refine Contract.Meets.refine (natMulDup_meets h) fun y t m R hargs hacc _ => ⟨y.mul, SepProp.emp, ?_, hargs, hacc, ?_, fun _ _ => trivial,
    fun _ _ h => h⟩
  · simp only [natMulSqC, natMulDupC, lendC, SqArgs.mul]
    rw [SepProp.sepConj_emp]
    exact SepProp.sepConj_mono_left (SepProp.pure_intro (by simp))
  · intro s
    simp only [natMulSqC, natMulDupC, lendC, SqArgs.mul]
    rw [SepProp.sepConj_emp]
    refine SepProp.sepConj_mono_left ?_
    exact SepProp.pure_elim fun _ => SepProp.entails_refl _

/-! ## What a limb helper hands back, and its give-ups -/

/-- The limb space `L` of `C` words is handed back as ONE word list `l'` (`|l'| = C`); the result is the slice of
`r` words at `p = L + 8 j` inside it, canonical, reading as `v`. -/
def LimbRes (L : BitVec 64) (C v : Nat) (p r : BitVec 64) (l' : List (BitVec 64)) : Prop :=
  l'.length = C ∧ ∃ j, p = L + BitVec.ofNat 64 (8 * j) ∧ j + r.toNat ≤ C ∧
    natOfWords ((l'.drop j).take r.toNat) = v ∧ Canonical ((l'.drop j).take r.toNat)

/-- A give-up end of the nat family: a jump to `cl_exhausted`, `cl_reject` or `cl_decline`, with the store and state-block registers and the direction flag kept. It claims
nothing about the numbers: a give-up is never an ACCEPT. -/
abbrev GiveUp (t : MachineData) (a : Int64) (s : MachineData) : Prop :=
  ConLecheX86.Prove.Exit.GiveUpAt t a s

/-! ## Opening a callee's post in the continuation of a call (`wpS_callH`'s memory form) -/

theorem sat_pure_out {φ : Prop} {P : SepProp} {m : Mem 64} (h : m ⊨ ⌜φ⌝ ∗ P) : φ ∧ m ⊨ P := by
  obtain ⟨hh, hp, hm⟩ := h
  rw [SepProp.pure_sepConj] at hp
  exact ⟨hp.1, hh, hp.2, hm⟩

theorem sat_ex_out {α : Sort _} {P : α → SepProp} {m : Mem 64} (h : m ⊨ ∃∗ x, P x) : ∃ x, m ⊨ P x := by
  obtain ⟨hh, ⟨x, hp⟩, hm⟩ := h
  exact ⟨x, hh, hp, hm⟩

/-- The post of a callee whose contract hands back `Own` and one existential with a pure fact. -/
theorem wpS_open {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B Own F : SepProp} {φ : α → Prop} {P : α → SepProp}
    (h : ∀ x, φ x → X86WP.wpS p Q E s (SepProp.Satisfies (A ∗ (B ∗ ((Own ∗ P x) ∗ F))))) :
    X86WP.wpS p Q E s (SepProp.Satisfies (A ∗ (B ∗ ((Own ∗ ∃∗ x, ⌜φ x⌝ ∗ P x) ∗ F)))) := by
  intro m hm
  rw [SepProp.sepConj_sepExists, SepProp.sepExists_sepConj, SepProp.sepConj_sepExists,
    SepProp.sepConj_sepExists] at hm
  obtain ⟨x, hm⟩ := sat_ex_out hm
  rw [SepProp.sepConj_left_comm Own (⌜φ x⌝) (P x), SepProp.sepConj_assoc (⌜φ x⌝) (Own ∗ P x) F,
    SepProp.sepConj_left_comm B (⌜φ x⌝) _, SepProp.sepConj_left_comm A (⌜φ x⌝) _] at hm
  obtain ⟨hφ, hm⟩ := sat_pure_out hm
  exact h x hφ m hm

/-- The post of a callee whose contract hands back one existential with a pure fact (`natAddC`). -/
theorem wpS_open0 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → Prop} {P : α → SepProp}
    (h : ∀ x, φ x → X86WP.wpS p Q E s (SepProp.Satisfies (A ∗ (B ∗ (P x ∗ F))))) :
    X86WP.wpS p Q E s (SepProp.Satisfies (A ∗ (B ∗ ((∃∗ x, ⌜φ x⌝ ∗ P x) ∗ F)))) := by
  intro m hm
  rw [SepProp.sepExists_sepConj, SepProp.sepConj_sepExists, SepProp.sepConj_sepExists] at hm
  obtain ⟨x, hm⟩ := sat_ex_out hm
  rw [SepProp.sepConj_assoc (⌜φ x⌝) (P x) F, SepProp.sepConj_left_comm B (⌜φ x⌝) _,
    SepProp.sepConj_left_comm A (⌜φ x⌝) _] at hm
  obtain ⟨hφ, hm⟩ := sat_pure_out hm
  exact h x hφ m hm

end ConLecheX86.Prove.Nat
