import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.DefeqC
import ConLecheX86.F2.Prove.F7.DefeqTie
import ConLecheX86.F2.Prove.F7.G7eCode
import ConLecheX86.Prove.F5.SpineC
import ConLecheX86.M3c.Defeq
import ConLecheX86Text.F2
import ConLecheX86.M3b.Runs
import ConLecheX86.M3a.RedLink
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.F2.Model2.U5
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC
open ConLeche

namespace ConLecheX86.F2.Prove.F7.DefeqLazy
open_if_ns ConLecheX86.Prove

section Model

variable (e : Bool) (k : KnotH) (fe : EnvV) (PI : Nat → H → H → RM Bool) (LDS : Nat → H → H → RM DeltaStepH)
  (d : Nat)

noncomputable def tailF (a₁ b₁ : Handle) : RM Bool := do
  let a₂ ← k.whnfCore false d a₁
  let b₂ ← k.whnfCore false d b₁
  if a₂ == a₁ && b₂ == b₁ then M3c.defeqStuckHF2 e k fe d a₁ b₁
  else k.defeq d a₂ b₂

/-- The two head reads, then stuck or `tailF`. -/
noncomputable def tailP (a₁ b₁ : Handle) : RM Bool := do
  if !(← headIsProjH a₁) && !(← headIsProjH b₁) then
    M3c.defeqStuckHF2 e k fe d a₁ b₁ else
  tailF e k fe d a₁ b₁

/-- After `lazy_delta` answered `.unknown a₁ b₁`. -/
noncomputable def tailU (a₁ b₁ : Handle) : RM Bool := do
  if ← M3c.defeqProjPairGHF2 k fe LDS d a₁ b₁ then pure true else
  tailP e k fe d a₁ b₁

/-- `lazy_delta` and its answer. -/
noncomputable def tailL (a' b' : Handle) : RM Bool := do
  match ← M3c.lazyDeltaReductionGHF2 e k fe LDS d defeqLoopFuel a' b' with
  | .verdict v => pure v
  | .unknown a₁ b₁ => tailU e k fe LDS d a₁ b₁

/-- The second `quick_defeq`. -/
noncomputable def st3 (a' b' : Handle) : RM Bool := do
  match ← quickDefEqHF2 k d a' b' with
  | some v => pure v
  | none => tailL e k fe LDS d a' b'

/-- The cheap `whnf_core` of the second side, the first side's answer `a'` known. -/
noncomputable def st2b (a' b : Handle) : RM Bool := do
  let b' ← k.whnfCore true d b
  st3 e k fe LDS d a' b'

/-- The cheap `whnf_core` of both sides. -/
noncomputable def st2 (a b : Handle) : RM Bool := do
  let a' ← k.whnfCore true d a
  let b' ← k.whnfCore true d b
  st3 e k fe LDS d a' b'

/-- `prop_irrel` (the parameter `PI`). -/
noncomputable def st1 (a b : Handle) : RM Bool := do
  if ← PI d a b then pure true else
  st2 e k fe LDS d a b

theorem lazy_eq (a b : Handle) :
    M3c.defeqLazyGHF2 e k fe PI LDS d a b = (do
      match ← quickDefEqHF2 k d a b with
      | some v => pure v
      | none => st1 e k fe PI LDS d a b) := rfl

end Model

section Runs

variable {α : Type}

theorem RM.match_some {m : RM (Option Bool)} {r : RM Bool} {σ σ₁ : RState} {v : Bool}
    (h : m σ = .ok (some v, σ₁)) :
    (do match ← m with | some v => pure v | none => r : RM Bool) σ = .ok (v, σ₁) := by
  rw [RM.bind_ok h]; rfl

theorem RM.match_none {m : RM (Option Bool)} {r : RM Bool} {σ σ₁ : RState}
    (h : m σ = .ok (none, σ₁)) :
    (do match ← m with | some v => pure v | none => r : RM Bool) σ = r σ₁ := by
  rw [RM.bind_ok h]

variable {e : Bool} {k : KnotH} {fe : EnvV} {LDS : Nat → H → H → RM DeltaStepH} {d : Nat}

/-- The first side's cheap `whnf_core`: on at the second side. -/
theorem st2_first {a b a' : Handle} {σ σ₁ : RState} (h1 : k.whnfCore true d a σ = .ok (a', σ₁)) :
    st2 e k fe LDS d a b σ = st2b e k fe LDS d a' b σ₁ := by
  unfold st2 st2b; rw [RM.bind_ok h1]

/-- The second side's cheap `whnf_core`: on at the second `quick_defeq`. -/
theorem st2b_run {a' b b' : Handle} {σ₁ σ₂ : RState} (h2 : k.whnfCore true d b σ₁ = .ok (b', σ₂)) :
    st2b e k fe LDS d a' b σ₁ = st3 e k fe LDS d a' b' σ₂ := by
  unfold st2b; rw [RM.bind_ok h2]

theorem tailL_verdict {a b : Handle} {σ σ₁ : RState} {v : Bool}
    (h : M3c.lazyDeltaReductionGHF2 e k fe LDS d defeqLoopFuel a b σ = .ok (.verdict v, σ₁)) :
    tailL e k fe LDS d a b σ = .ok (v, σ₁) := by
  unfold tailL; rw [RM.bind_ok h]; rfl

theorem tailL_unknown {a b a₁ b₁ : Handle} {σ σ₁ : RState}
    (h : M3c.lazyDeltaReductionGHF2 e k fe LDS d defeqLoopFuel a b σ = .ok (.unknown a₁ b₁, σ₁)) :
    tailL e k fe LDS d a b σ = tailU e k fe LDS d a₁ b₁ σ₁ := by
  unfold tailL; rw [RM.bind_ok h]

/-- `NodeE.proj` or not. -/
def isProjN : NodeE → Bool
  | .proj .. => true
  | _ => false

/-- The head read of `headIsProjH`: `appFnS`'s head and its node. -/
theorem headIsProj_run {σ : RState} {a h : Handle} {v : NodeE} (hf : Red.appFnS σ.store a = some h)
    (hv : σ.store.viewE? h = some v) : headIsProjH a σ = .ok (isProjN v, σ) := by
  have h1 : Red.appFn a σ = .ok (h, σ) := ConLecheX86.Link.Red.appFn_ok.mpr ⟨hf, rfl⟩
  have h2 : viewE h σ = .ok (v, σ) := ConLecheX86.Link.viewE_ok.mpr ⟨hv, rfl⟩
  have h3 : headViewH a σ = .ok (v, σ) := by
    show (Red.appFn a >>= fun x => viewE x) σ = _
    rw [RM.bind_ok h1, h2]
  show (headViewH a >>= fun x => match x with | .proj .. => pure true | _ => pure false) σ = _
  rw [RM.bind_ok h3]
  cases v <;> rfl

theorem tailP_stuck {a₁ b₁ : Handle} {σ : RState} (ha : headIsProjH a₁ σ = .ok (false, σ))
    (hb : headIsProjH b₁ σ = .ok (false, σ)) :
    tailP e k fe d a₁ b₁ σ = M3c.defeqStuckHF2 e k fe d a₁ b₁ σ := by
  unfold tailP; rw [RM.bind_ok ha, RM.bind_ok hb]; rfl

theorem tailP_full {a₁ b₁ : Handle} {σ : RState} {pa pb : Bool} (ha : headIsProjH a₁ σ = .ok (pa, σ))
    (hb : headIsProjH b₁ σ = .ok (pb, σ)) (hp : pa = true ∨ pb = true) :
    tailP e k fe d a₁ b₁ σ = tailF e k fe d a₁ b₁ σ := by
  unfold tailP; rw [RM.bind_ok ha, RM.bind_ok hb]
  rcases hp with rfl | rfl <;>
    simp only [Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem tailF_stuck {a₁ b₁ : Handle} {σ σ₁ σ₂ : RState} (h1 : k.whnfCore false d a₁ σ = .ok (a₁, σ₁))
    (h2 : k.whnfCore false d b₁ σ₁ = .ok (b₁, σ₂)) :
    tailF e k fe d a₁ b₁ σ = M3c.defeqStuckHF2 e k fe d a₁ b₁ σ₂ := by
  unfold tailF; rw [RM.bind_ok h1, RM.bind_ok h2]
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]

theorem tailF_restart {a₁ b₁ a₂ b₂ : Handle} {σ σ₁ σ₂ : RState} (h1 : k.whnfCore false d a₁ σ = .ok (a₂, σ₁))
    (h2 : k.whnfCore false d b₁ σ₁ = .ok (b₂, σ₂)) (hne : a₂ ≠ a₁ ∨ b₂ ≠ b₁) :
    tailF e k fe d a₁ b₁ σ = k.defeq d a₂ b₂ σ₂ := by
  unfold tailF; rw [RM.bind_ok h1, RM.bind_ok h2]
  have : (a₂ == a₁ && b₂ == b₁) = false := by
    rcases hne with h | h
    · simp [h]
    · simp [h]
  rw [this]; rfl

end Runs

/-! ## Machine facts -/

/-- A pick `P ⊢ X ∗ ?F` with an open frame, by the heap layer's pick lemmas (ProofIrrel's). -/
syntax "xpickL" : tactic
macro_rules
  | `(tactic| xpickL) => `(tactic| first
      | with_reducible exact X86WP.Heap.hpick_lhere
      | with_reducible exact X86WP.Heap.hpick_rhere
      | (apply X86WP.Heap.hpick_left; xpickL)
      | (apply X86WP.Heap.hpick_right; xpickL))

/-- The give-up memory: everything but the frame goes into `anyHeap`. -/
syntax "xanyL " term : tactic
macro_rules
  | `(tactic| xanyL $h) => `(tactic| (have h' := any_frame $h; (repeat replace h' := any_absorb h'); exact h'))

/-- An `Option Bool` answer that is not 2 is `some b`, and `rax` holds `b`. -/
theorem rax_ob {r : BitVec 64} {ob : Option Bool} (h : r.toNat = obCode ob)
    (hb : (BitVec.setWidth 32 r == 2#32) = false) : ∃ b, ob = some b ∧ r.toNat = b.toNat := by
  cases ob with
  | none =>
    have h2 : BitVec.setWidth 32 r = 2#32 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, h]; rfl)
    rw [h2] at hb; exact absurd hb (by decide)
  | some b => exact ⟨b, rfl, h⟩

/-- An `Option Bool` answer that is 2 is `none`. -/
theorem rax_ob2 {r : BitVec 64} {ob : Option Bool} (h : r.toNat = obCode ob)
    (hb : BitVec.setWidth 32 r = 2#32) : ob = none := by
  cases ob with
  | none => rfl
  | some b =>
    exfalso
    have := congrArg BitVec.toNat hb
    rw [BitVec.toNat_setWidth, h] at this
    cases b <;> exact absurd this (Nat.ne_of_beq_eq_false rfl)

theorem peel8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e1 : r - BitVec.ofNat 64 8 = r - 8#64 := rfl
  have e4 : r.toNat - 8 - lo.toNat = (r - 8#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e1, e4]

theorem sub8_lits (r : BitVec 64) : r - 8#64 - 8#64 = r - 16#64 ∧ r - 16#64 - 8#64 = r - 24#64 ∧
    r - 24#64 - 8#64 = r - 32#64 ∧ r - 32#64 - 8#64 = r - 40#64 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_omega

/-- The 40-byte frame of `defeq_lazy` (four pushed words and the pad of `subq $8`) cut from the stack area. -/
theorem frame5 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
        memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  obtain ⟨e16, e24, e32, e40⟩ := sub8_lits r
  have p1 := peel8 (lo := lo) (r := r) (by omega)
  have p2 := peel8 (lo := lo) (r := r - 8#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have p3 := peel8 (lo := lo) (r := r - 16#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have p4 := peel8 (lo := lo) (r := r - 24#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have p5 := peel8 (lo := lo) (r := r - 32#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  rw [e16] at p2; rw [e24] at p3; rw [e32] at p4; rw [e40] at p5
  rw [p1, p2, p3, p4, p5]

/-- `lazy_delta`'s answer that is not 2: a verdict, `rax` its value. -/
theorem lazy_verdict {v : LazyResH} {σ : RState} {s : MachineData} (h : ConLecheX86.F2.Prove.F7.Arm.resLazyH v σ s)
    (hb : (BitVec.setWidth 32 s.regs.rax.toBitVec == 2#32) = false) :
    ∃ b, v = .verdict b ∧ s.regs.rax.toBitVec.toNat = b.toNat := by
  cases v with
  | verdict b => exact ⟨b, rfl, h⟩
  | unknown a b =>
    exfalso
    have h2 : BitVec.setWidth 32 s.regs.rax.toBitVec = 2#32 :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, h.1]; rfl)
    rw [h2] at hb; exact absurd hb (by decide)

/-- `lazy_delta`'s answer 2: `.unknown a b`, the pair in `rdx`, the two spine heads in `r8` and `r9`. -/
theorem lazy_unknown {v : LazyResH} {σ : RState} {s : MachineData} (h : ConLecheX86.F2.Prove.F7.Arm.resLazyH v σ s)
    (hb : BitVec.setWidth 32 s.regs.rax.toBitVec = 2#32) :
    ∃ a b, v = .unknown a b ∧ s.regs.rdx.toBitVec.toNat = a + b * 2 ^ 32 ∧ a < 2 ^ 32 ∧ b < 2 ^ 32 ∧
      LiveE σ.store a ∧ LiveE σ.store b ∧ ConLecheX86.F2.Prove.F7.Arm.HeadR σ a s.regs.r8.toBitVec ∧
      ConLecheX86.F2.Prove.F7.Arm.HeadR σ b s.regs.r9.toBitVec := by
  cases v with
  | verdict c =>
    exfalso
    have := congrArg BitVec.toNat hb
    have h' : s.regs.rax.toBitVec.toNat = c.toNat := h
    rw [BitVec.toNat_setWidth, h'] at this
    cases c <;> simp at this
  | unknown a b => exact ⟨a, b, rfl, h.2⟩

/-- The low half of `a + b * 2^32` (`movl %edx, %ebx`). -/
theorem lo32_of {r : BitVec 64} {a b : Nat} (h : r.toNat = a + b * 2 ^ 32) (ha : a < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = a := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, h]; omega

/-- The high half of `a + b * 2^32` (`shrq $32, %rdx; movl %edx, %ebp`). -/
theorem hi32_of {r : BitVec 64} {a b : Nat} (h : r.toNat = a + b * 2 ^ 32) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (r >>> 32))).toNat = b := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, h, Nat.shiftRight_eq_div_pow]
  omega

/-- Equality of the low 32 bits of two words that hold numbers below `2^32`. -/
theorem w32_eq_iff {u v : BitVec 64} {a b : Nat} (hu : u.toNat = a) (hv : v.toNat = b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) : BitVec.setWidth 32 u = BitVec.setWidth 32 v ↔ a = b := by
  rw [← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_setWidth, hu, hv, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb]

theorem ne_of_w32 {u v : BitVec 64} {a b : Nat} (hu : u.toNat = a) (hv : v.toNat = b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) (h : (BitVec.setWidth 32 u == BitVec.setWidth 32 v) = false) : a ≠ b := by
  intro hab
  have h' := (w32_eq_iff hu hv ha hb).2 hab
  rw [h', beq_self_eq_true] at h
  exact absurd h (by decide)

/-- The tag byte 11 is a projection node. -/
theorem isProj_of_tag {m : Nat} {v : NodeE} {w : BitVec m} (ht : (BitVec.setWidth 8 w).toNat = tagOf (.e v))
    (h11 : BitVec.setWidth 8 w = 11#8) : isProjN v = true := by
  rw [h11] at ht
  cases v <;> first | rfl | exact absurd ht (Nat.ne_of_beq_eq_false rfl)

/-- A tag byte other than 11 is not a projection node. -/
theorem notProj_of_tag {m : Nat} {v : NodeE} {w : BitVec m} (ht : (BitVec.setWidth 8 w).toNat = tagOf (.e v))
    (h11 : (BitVec.setWidth 8 w == 11#8) = false) : isProjN v = false := by
  cases v <;> first
    | rfl
    | (exfalso
       have e : BitVec.setWidth 8 w = 11#8 := BitVec.eq_of_toNat_eq (by rw [ht]; rfl)
       rw [e] at h11; exact absurd h11 (by decide))

/-! ## The cut table -/

/-- The cuts of `defeq_lazy`: the entry and twelve inner labels, each with the model state `σ`, the image `xi`, the
fuel `φ` as its ghost (at `pz2` and `pz2c` also the first side's cheap `whnf_core` answer, from `q2` on the pair
of handles at the cut). -/
inductive Cut (V : KView) where
  | entry
  | q1n (σ : RState) (xi : KImg V) (φ : Nat)
  | pi0 (σ : RState) (xi : KImg V) (φ : Nat)
  | pz1c (σ : RState) (xi : KImg V) (φ : Nat)
  | pz2 (σ : RState) (xi : KImg V) (φ : Nat) (a : Handle)
  | pz2c (σ : RState) (xi : KImg V) (φ : Nat) (a : Handle)
  | q2 (σ : RState) (xi : KImg V) (φ : Nat) (a b : Handle)
  | q2n (σ : RState) (xi : KImg V) (φ : Nat) (a b : Handle)
  | q2c (σ : RState) (xi : KImg V) (φ : Nat) (a b : Handle)
  | np (σ : RState) (xi : KImg V) (φ : Nat) (a b : Handle)
  | full (σ : RState) (xi : KImg V) (φ : Nat) (a b : Handle)
  | restart (σ : RState) (xi : KImg V) (φ : Nat) (a b : Handle)
  | stuck (σ : RState) (xi : KImg V) (φ : Nat) (a b : Handle)

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (PI : KnotH → EnvV → Nat → H → H → RM Bool)
  (LDS : Bool → KnotH → EnvV → Nat → H → H → RM DeltaStepH)

/-- The frame inside `defeq_lazy`, at its `rsp` `b` (the entry's minus 40): the return cell, the caller's four
saved registers, the pad. -/
def FrameB (ra : Int64) (t : MachineData) (b : BitVec 64) : SepProp :=
  ((b + 40#64) ↦₆₄ ra.toBitVec) ∗ ((b + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion b 8

/-- What holds inside `defeq_lazy`'s frame at every inner cut, besides the memory and the pair: the stack,
`r12` the depth, `r14` / `r15`, the image `xi` standing for `σ`, the fuel `φ`. -/
def InPre (n : Nat) (x : KArgs V HHD) (t : MachineData) (σ : RState) (xi : KImg V) (φ : Nat)
    (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.regs.r12.toBitVec.toNat = x.a.d ∧
  s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧
  s.regs.rsp.toBitVec.toNat % 16 = 0 ∧ x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat ∧
  StackArea x.lo (s.regs.rsp.toBitVec - 8#64) ∧ RdOK s.regs.rsp.toBitVec 48 ∧ WrOK s.regs.rsp.toBitVec 48 ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ φ ≤ n ∧ φ ≤ fuelTop ∧ φ ≤ x.φ ∧
  KRep V x.fe xi σ ∧ KAcc V x.S x.B x.x ∧ KGeom V x.x xi ∧ x.σ.store.Ext σ.store ∧
    ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ.store x.x.img xi.img

/-- The memory at an inner cut, at its `rsp` `b`. -/
def InMemB (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (xi : KImg V) (φ : Nat)
    (b : BitVec 64) : SepProp :=
  FrameB ra t b ∗ ((KCells V x.S x.B xi ∗ KnotWords x.S x.lim φ x.e ∗ memRegion x.lo (b.toNat - x.lo.toNat)) ∗ R)

/-- `KCells` with the arena units in front. -/
theorem kc_split (S B : BitVec 64) (xi : KImg V) : KCells V S B xi =
    ((X86WP.Heap.pointsToWords32 B xi.img.us) ∗ ((S + 72#64) ↦₆₄ BitVec.ofNat 64 xi.img.top) ∗
      ((S + 80#64) ↦₆₄ BitVec.ofNat 64 xi.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (xi.img.limit - 3)) ∗
      HotCellsApp2 S xi.img.tapp ∗
      HotCellsLam2 S xi.img.tlam ∗
      HotCellsPi2 S xi.img.tpi) ∗
    V.T.cells S xi.tv ∗ V.envCells S B xi.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) xi.hs ∗
    V.keptCells S B xi.kept := rfl

noncomputable abbrev LzM (n : Nat) (x : KArgs V HHD) : RM Bool :=
  M3c.defeqLazyGHF2 x.e (K x.fe n x.e) x.fe (PI (K x.fe n x.e) x.fe) (LDS x.e (K x.fe n x.e) x.fe) x.a.d x.a.a x.a.b

def cuts (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab
    | .entry => "defeq_lazy"
    | .q1n .. => "defeq_lazy__q1n"
    | .pi0 .. => "defeq_lazy__pi0"
    | .pz1c .. => "defeq_lazy__pz1_c"
    | .pz2 .. => "defeq_lazy__pz2"
    | .pz2c .. => "defeq_lazy__pz2_c"
    | .q2 .. => "defeq_lazy__q2"
    | .q2n .. => "defeq_lazy__q2n"
    | .q2c .. => "defeq_lazy__q2c"
    | .np .. => "defeq_lazy__np"
    | .full .. => "defeq_lazy__full"
    | .restart .. => "defeq_lazy__restart"
    | .stuck .. => "defeq_lazy__stuck"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (armC V K (fun e k fe => M3c.defeqLazyGHF2 e k fe (PI k fe) (LDS e k fe)) n).args x s ∧
        (armC V K (fun e k fe => M3c.defeqLazyGHF2 e k fe (PI k fe) (LDS e k fe)) n).acc x s
    | .q1n σ xi φ => fun s => InPre V n x t σ xi φ s ∧
        LzM V K PI LDS n x x.σ = st1 x.e (K x.fe n x.e) x.fe (PI (K x.fe n x.e) x.fe) (LDS x.e (K x.fe n x.e) x.fe)
          x.a.d x.a.a x.a.b σ ∧
        s.regs.rbx.toBitVec.toNat = x.a.a ∧ s.regs.rbp.toBitVec.toNat = x.a.b ∧
        LiveE σ.store x.a.a ∧ LiveE σ.store x.a.b ∧ x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat + 40
    | .pi0 σ xi φ => fun s => InPre V n x t σ xi φ s ∧
        LzM V K PI LDS n x x.σ = st2 x.e (K x.fe n x.e) x.fe (LDS x.e (K x.fe n x.e) x.fe) x.a.d x.a.a x.a.b σ ∧
        s.regs.rbx.toBitVec.toNat = x.a.a ∧ s.regs.rbp.toBitVec.toNat = x.a.b ∧
        LiveE σ.store x.a.a ∧ LiveE σ.store x.a.b
    | .pz1c σ xi φ => fun s => InPre V n x t σ xi φ s ∧
        LzM V K PI LDS n x x.σ = st2 x.e (K x.fe n x.e) x.fe (LDS x.e (K x.fe n x.e) x.fe) x.a.d x.a.a x.a.b σ ∧
        s.regs.rbx.toBitVec.toNat = x.a.a ∧ s.regs.rbp.toBitVec.toNat = x.a.b ∧
        LiveE σ.store x.a.a ∧ LiveE σ.store x.a.b
    | .pz2 σ xi φ a => fun s => InPre V n x t σ xi φ s ∧
        LzM V K PI LDS n x x.σ = st2b x.e (K x.fe n x.e) x.fe (LDS x.e (K x.fe n x.e) x.fe) x.a.d a x.a.b σ ∧
        s.regs.rbx.toBitVec.toNat = a ∧ s.regs.rbp.toBitVec.toNat = x.a.b ∧
        LiveE σ.store a ∧ LiveE σ.store x.a.b ∧ ConLecheX86.F2.Prove.F7.Arm.HeadZ σ a s.regs.rcx.toBitVec
    | .pz2c σ xi φ a => fun s => InPre V n x t σ xi φ s ∧
        LzM V K PI LDS n x x.σ = st2b x.e (K x.fe n x.e) x.fe (LDS x.e (K x.fe n x.e) x.fe) x.a.d a x.a.b σ ∧
        s.regs.rbx.toBitVec.toNat = a ∧ s.regs.rbp.toBitVec.toNat = x.a.b ∧
        LiveE σ.store a ∧ LiveE σ.store x.a.b
    | .q2 σ xi φ a b => fun s => InPre V n x t σ xi φ s ∧
        LzM V K PI LDS n x x.σ = st3 x.e (K x.fe n x.e) x.fe (LDS x.e (K x.fe n x.e) x.fe) x.a.d a b σ ∧
        s.regs.rbx.toBitVec.toNat = a ∧ s.regs.rbp.toBitVec.toNat = b ∧ LiveE σ.store a ∧ LiveE σ.store b
    | .q2n σ xi φ a b => fun s => InPre V n x t σ xi φ s ∧
        LzM V K PI LDS n x x.σ = tailL x.e (K x.fe n x.e) x.fe (LDS x.e (K x.fe n x.e) x.fe) x.a.d a b σ ∧
        s.regs.rbx.toBitVec.toNat = a ∧ s.regs.rbp.toBitVec.toNat = b ∧ LiveE σ.store a ∧ LiveE σ.store b
    | .q2c σ xi φ a b => fun s => InPre V n x t σ xi φ s ∧
        LzM V K PI LDS n x x.σ = tailL x.e (K x.fe n x.e) x.fe (LDS x.e (K x.fe n x.e) x.fe) x.a.d a b σ ∧
        s.regs.rbx.toBitVec.toNat = a ∧ s.regs.rbp.toBitVec.toNat = b ∧ LiveE σ.store a ∧ LiveE σ.store b ∧
        ConLecheX86.F2.Prove.F7.Arm.HeadZ σ a s.regs.rcx.toBitVec ∧
        ConLecheX86.F2.Prove.F7.Arm.HeadZ σ b s.regs.r8.toBitVec
    | .np σ xi φ a b => fun s => InPre V n x t σ xi φ s ∧
        LzM V K PI LDS n x x.σ = tailP x.e (K x.fe n x.e) x.fe x.a.d a b σ ∧
        s.regs.rbx.toBitVec.toNat = a ∧ s.regs.rbp.toBitVec.toNat = b ∧ LiveE σ.store a ∧ LiveE σ.store b ∧
        ConLecheX86.F2.Prove.F7.Arm.HeadR σ a s.regs.r8.toBitVec ∧ ConLecheX86.F2.Prove.F7.Arm.HeadR σ b s.regs.r9.toBitVec
    | .full σ xi φ a b => fun s => InPre V n x t σ xi φ s ∧
        LzM V K PI LDS n x x.σ = tailF x.e (K x.fe n x.e) x.fe x.a.d a b σ ∧
        s.regs.rbx.toBitVec.toNat = a ∧ s.regs.rbp.toBitVec.toNat = b ∧ LiveE σ.store a ∧ LiveE σ.store b
    | .restart σ xi φ a b => fun s => InPre V n x t σ xi φ s ∧
        LzM V K PI LDS n x x.σ = (K x.fe n x.e).defeq x.a.d a b σ ∧
        s.regs.r13.toBitVec.toNat = a ∧ s.regs.rax.toBitVec.toNat = b ∧ LiveE σ.store a ∧ LiveE σ.store b
    | .stuck σ xi φ a b => fun s => InPre V n x t σ xi φ s ∧
        LzM V K PI LDS n x x.σ = M3c.defeqStuckHF2 x.e (K x.fe n x.e) x.fe x.a.d a b σ ∧
        s.regs.rbx.toBitVec.toNat = a ∧ s.regs.rbp.toBitVec.toNat = b ∧ LiveE σ.store a ∧ LiveE σ.store b
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells V x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
          ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          R))
    | .q1n _ xi φ => fun s => SepProp.Satisfies (InMemB V x R ra t xi φ s.regs.rsp.toBitVec)
    | .pi0 _ xi φ => fun s => SepProp.Satisfies (InMemB V x R ra t xi φ s.regs.rsp.toBitVec)
    | .pz1c _ xi φ => fun s => SepProp.Satisfies (InMemB V x R ra t xi φ s.regs.rsp.toBitVec)
    | .pz2 _ xi φ .. => fun s => SepProp.Satisfies (InMemB V x R ra t xi φ s.regs.rsp.toBitVec)
    | .pz2c _ xi φ .. => fun s => SepProp.Satisfies (InMemB V x R ra t xi φ s.regs.rsp.toBitVec)
    | .q2 _ xi φ .. => fun s => SepProp.Satisfies (InMemB V x R ra t xi φ s.regs.rsp.toBitVec)
    | .q2n _ xi φ .. => fun s => SepProp.Satisfies (InMemB V x R ra t xi φ s.regs.rsp.toBitVec)
    | .q2c _ xi φ .. => fun s => SepProp.Satisfies (InMemB V x R ra t xi φ s.regs.rsp.toBitVec)
    | .np _ xi φ .. => fun s => SepProp.Satisfies (InMemB V x R ra t xi φ s.regs.rsp.toBitVec)
    | .full _ xi φ .. => fun s => SepProp.Satisfies (InMemB V x R ra t xi φ s.regs.rsp.toBitVec)
    | .restart _ xi φ .. => fun s => SepProp.Satisfies (InMemB V x R ra t xi φ s.regs.rsp.toBitVec)
    | .stuck _ xi φ .. => fun s => SepProp.Satisfies (InMemB V x R ra t xi φ s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 16
    | .q1n .. => fun _ => 13
    | .pi0 .. => fun _ => 12
    | .pz1c .. => fun _ => 11
    | .pz2 .. => fun _ => 10
    | .pz2c .. => fun _ => 9
    | .q2 .. => fun _ => 8
    | .q2n .. => fun _ => 7
    | .q2c .. => fun _ => 6
    | .np .. => fun _ => 5
    | .full .. => fun _ => 4
    | .restart .. => fun _ => 2
    | .stuck .. => fun _ => 1

/-- **The return** of `defeq_lazy` from the entry's region (the frame of four pushed words and the pad given back
to the stack area). -/
theorem dl_ret {n : Nat} {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t s st : MachineData}
    (v : Bool) (σ' : RState) (x' : KImg V) (φ' : Nat) {w1 w2 w3 w4 : BitVec 64}
    (hsp : s.regs.rsp = t.regs.rsp) (h40 : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hM : LzM V K PI LDS n x x.σ = .ok (v, σ'))
    (hrax : st.regs.rax.toBitVec.toNat = v.toNat)
    (hrep : KRep V x.fe x' σ') (hgeo : KGeom V x.x x') (hext : x.σ.store.Ext σ'.store) (hφ : φ' ≤ x.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    (hm : st.dmem ⊨ KCells V x.S x.B x' ∗ ((x.S + 56#64) ↦₆₄ x.lim ∗ (x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ' ∗
        (x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat) ∗
      ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ w1) ∗ memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗
      ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ w2) ∗ ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ w3) ∗
      ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ w4) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R) :
    (armC V K (fun e k fe => M3c.defeqLazyGHF2 e k fe (PI k fe) (LDS e k fe)) n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret V v σ' x' φ' (by rw [hrsp, hsp]) hdf hsaved hkept ⟨hM, hrax, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
  rw [← hsp, frame5 h40]
  have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))))))) hm
  simp only [KnotWords, LimitCell, FuelCell, TowerCell, sigHHDB, emp_sepConj]
  xsep hm'

theorem lits40 (r : BitVec 64) : r - 40#64 + 40#64 = r ∧ r - 40#64 + 32#64 = r - 8#64 ∧
    r - 40#64 + 24#64 = r - 16#64 ∧ r - 40#64 + 16#64 = r - 24#64 ∧ r - 40#64 + 8#64 = r - 32#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

/-- **From the entry's frame to an inner cut's memory** (the saved registers are the caller's). -/
theorem entry_to_in {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t s : MachineData} {x' : KImg V} {φ' : Nat}
    {m : DataMem} (hsaved : Kraken.X64.SysV.SavedRegs t s)
    (hm : m ⊨ KCells V x.S x.B x' ∗ ((x.S + 56#64) ↦₆₄ x.lim ∗ (x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ' ∗
        (x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat) ∗
      ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗
      ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R) :
    m ⊨ InMemB V x R ra t x' φ' (s.regs.rsp.toBitVec - 40#64) := by
  obtain ⟨e1, e2, e3, e4, -, -⟩ := hsaved
  rw [e1, e2, e3, e4] at hm
  obtain ⟨l40, l32, l24, l16, l8⟩ := lits40 s.regs.rsp.toBitVec
  simp only [InMemB, FrameB, KnotWords, LimitCell, FuelCell, TowerCell, l40, l32, l24, l16, l8]
  xsep hm

theorem lits40B (b : BitVec 64) : b + 40#64 - 8#64 = b + 32#64 ∧ b + 40#64 - 16#64 = b + 24#64 ∧
    b + 40#64 - 24#64 = b + 16#64 ∧ b + 40#64 - 32#64 = b + 8#64 ∧ b + 40#64 - 40#64 = b := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

/-- The 40-byte frame at an inner cut's `rsp` `b`, cut from the stack area below `b + 40`. -/
theorem frame5B {lo b : BitVec 64} (hlo : lo.toNat ≤ b.toNat) (hb : b.toNat + 40 < 2 ^ 64) :
    memRegion lo ((b + 40#64).toNat - lo.toNat) = memRegion (b + 32#64) 8 ∗ (memRegion (b + 24#64) 8 ∗
      (memRegion (b + 16#64) 8 ∗ (memRegion (b + 8#64) 8 ∗ (memRegion b 8 ∗
        memRegion lo (b.toNat - lo.toNat))))) := by
  have e : (b + 40#64).toNat = b.toNat + 40 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [frame5 (by rw [e]; omega)]
  obtain ⟨l12, l2, l3, l4, l5⟩ := lits40B b
  rw [l12, l2, l3, l4, l5]

/-- **The return** of `defeq_lazy` from an inner cut's region (`b` the region's `rsp`, the entry's minus 40). -/
theorem dl_retB {n : Nat} {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t st : MachineData} {b : BitVec 64}
    (v : Bool) (σ' : RState) (x' : KImg V) (φ' : Nat) {w1 w2 w3 w4 : BitVec 64}
    (hb : b.toNat + 40 = t.regs.rsp.toBitVec.toNat) (hlo : x.lo.toNat ≤ b.toNat)
    (hrsp : st.regs.rsp.toBitVec = b + 48#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hM : LzM V K PI LDS n x x.σ = .ok (v, σ'))
    (hrax : st.regs.rax.toBitVec.toNat = v.toNat)
    (hrep : KRep V x.fe x' σ') (hgeo : KGeom V x.x x') (hext : x.σ.store.Ext σ'.store) (hφ : φ' ≤ x.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    (hm : st.dmem ⊨ KCells V x.S x.B x' ∗ ((x.S + 56#64) ↦₆₄ x.lim ∗ (x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φ' ∗
        (x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat) ∗
      memRegion x.lo (b.toNat - x.lo.toNat) ∗
      (((b + 40#64) ↦₆₄ ra.toBitVec) ∗ ((b + 32#64) ↦₆₄ w1) ∗ ((b + 24#64) ↦₆₄ w2) ∗ ((b + 16#64) ↦₆₄ w3) ∗
        ((b + 8#64) ↦₆₄ w4) ∗ memRegion b 8) ∗ R) :
    (armC V K (fun e k fe => M3c.defeqLazyGHF2 e k fe (PI k fe) (LDS e k fe)) n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  have hlt := t.regs.rsp.toBitVec.isLt
  have ht : t.regs.rsp.toBitVec = b + 40#64 :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret V v σ' x' φ' (by rw [hrsp, ht]; bv_omega) hdf hsaved hkept
    ⟨hM, hrax, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
  rw [ht, frame5B hlo (by omega)]
  have hfc := sepConj_mono (pointsTo64_memRegion (b + 40#64) ra.toBitVec)
    (sepConj_mono (pointsTo64_memRegion (b + 32#64) w1)
      (sepConj_mono (pointsTo64_memRegion (b + 24#64) w2)
        (sepConj_mono (pointsTo64_memRegion (b + 16#64) w3)
          (sepConj_mono_left (Q := memRegion b 8) (pointsTo64_memRegion (b + 8#64) w4)))))
  have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left hfc)))) hm
  simp only [KnotWords, LimitCell, FuelCell, TowerCell, emp_sepConj]
  xsep hm'

end ConLecheX86.F2.Prove.F7.DefeqLazy
