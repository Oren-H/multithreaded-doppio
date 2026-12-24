import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.DefeqC
import ConLecheX86.F2.Prove.F7.G7eCode
import ConLecheX86.Prove.Store.Acc
import ConLecheX86.M3a.RedBase
import X86WP.Heap.Store
import X86WP.Mech.Contract
import ConLecheX86.M3c.Defeq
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
import ConLecheX86.F2.Prove.F7.V13.Code

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC
open ConLeche

namespace ConLecheX86.F2.Prove.F7.DefeqLazy
open_if_ns ConLecheX86.Prove

section Model

variable (e : Bool) (k : KnotH) (fe : EnvV) (PI : Nat → H → H → RM Bool) (LDS : Nat → H → H → RM DeltaStepH) (LR : Nat → H → H → RM LazyResH)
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
  match ← LR d a' b' with
  | .verdict v => pure v
  | .unknown a₁ b₁ => tailU e k fe LDS d a₁ b₁

/-- The second `quick_defeq`. -/
noncomputable def st3 (a' b' : Handle) : RM Bool := do
  match ← quickDefEqHF2 k d a' b' with
  | some v => pure v
  | none => tailL e k fe LDS LR d a' b'

/-- The cheap `whnf_core` of the second side, the first side's answer `a'` known. -/
noncomputable def st2b (a' b : Handle) : RM Bool := do
  let b' ← k.whnfCore true d b
  st3 e k fe LDS LR d a' b'

/-- The cheap `whnf_core` of both sides. -/
noncomputable def st2 (a b : Handle) : RM Bool := do
  let a' ← k.whnfCore true d a
  let b' ← k.whnfCore true d b
  st3 e k fe LDS LR d a' b'

noncomputable def stT (a b : Handle) : RM Bool := do
  let t ← pairIndH fe a b
  let a' ← k.whnfCore true d a
  let b' ← k.whnfCore true d b
  match ← quickDefEqHF2 k d a' b' with
  | some v => pure v
  | none =>
  match ← (if t && a' == a && b' == b then pure (.unknown a' b') else LR d a' b') with
  | .verdict v => pure v
  | .unknown a₁ b₁ => tailU e k fe LDS d a₁ b₁

/-- `prop_irrel` (the parameter `PI`). -/
noncomputable def st1 (a b : Handle) : RM Bool := do
  if ← PI d a b then pure true else
  stT e k fe LDS LR d a b

theorem lazy_eq (a b : Handle) :
    M3c.defeqLazyLHF2 e k fe PI LDS LR d a b = (do
      match ← quickDefEqHF2 k d a b with
      | some v => pure v
      | none => st1 e k fe PI LDS LR d a b) := rfl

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

variable {e : Bool} {k : KnotH} {fe : EnvV} {LDS : Nat → H → H → RM DeltaStepH} {LR : Nat → H → H → RM LazyResH} {d : Nat}

theorem stT_no {a b : Handle} {σ : RState} (h : pairIndH fe a b σ = .ok (false, σ)) : stT e k fe LDS LR d a b σ = st2 e k fe LDS LR d a b σ := by
  unfold stT; rw [RM.bind_ok h]; rfl

theorem stT_yes {a b : Handle} {σ : RState} (h : pairIndH fe a b σ = .ok (true, σ)) (ha : k.whnfCore true d a σ = .ok (a, σ))
    (hb : k.whnfCore true d b σ = .ok (b, σ)) (hq : quickDefEqHF2 k d a b σ = .ok (none, σ)) :
    stT e k fe LDS LR d a b σ = tailU e k fe LDS d a b σ := by
  unfold stT
  rw [RM.bind_ok h, RM.bind_ok ha, RM.bind_ok hb, RM.bind_ok hq]
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
  rfl

/-- The first side's cheap `whnf_core`: on at the second side. -/
theorem st2_first {a b a' : Handle} {σ σ₁ : RState} (h1 : k.whnfCore true d a σ = .ok (a', σ₁)) :
    st2 e k fe LDS LR d a b σ = st2b e k fe LDS LR d a' b σ₁ := by
  unfold st2 st2b; rw [RM.bind_ok h1]

/-- The second side's cheap `whnf_core`: on at the second `quick_defeq`. -/
theorem st2b_run {a' b b' : Handle} {σ₁ σ₂ : RState} (h2 : k.whnfCore true d b σ₁ = .ok (b', σ₂)) :
    st2b e k fe LDS LR d a' b σ₁ = st3 e k fe LDS LR d a' b' σ₂ := by
  unfold st2b; rw [RM.bind_ok h2]

theorem tailL_verdict {a b : Handle} {σ σ₁ : RState} {v : Bool}
    (h : LR d a b σ = .ok (.verdict v, σ₁)) :
    tailL e k fe LDS LR d a b σ = .ok (v, σ₁) := by
  unfold tailL; rw [RM.bind_ok h]; rfl

theorem tailL_unknown {a b a₁ b₁ : Handle} {σ σ₁ : RState}
    (h : LR d a b σ = .ok (.unknown a₁ b₁, σ₁)) :
    tailL e k fe LDS LR d a b σ = tailU e k fe LDS d a₁ b₁ σ₁ := by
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
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e4]

theorem sub8_lits (r : BitVec 64) : r - 8#64 - 8#64 = r - 16#64 ∧ r - 16#64 - 8#64 = r - 24#64 ∧
    r - 24#64 - 8#64 = r - 32#64 ∧ r - 32#64 - 8#64 = r - 40#64 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- The 40-byte frame of `defeq_lazy` (four pushed words and the pad of `subq $8`) cut from the stack area. -/
theorem frame5 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
        memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  obtain ⟨e16, e24, e32, e40⟩ := sub8_lits r
  have p1 := peel8 (lo := lo) (r := r) (by lia)
  have p2 := peel8 (lo := lo) (r := r - 8#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have p3 := peel8 (lo := lo) (r := r - 16#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have p4 := peel8 (lo := lo) (r := r - 24#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have p5 := peel8 (lo := lo) (r := r - 32#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  rw [e16] at p2; rw [e24] at p3; rw [e32] at p4; rw [e40] at p5
  rw [p1, p2, p3, p4, p5]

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

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (PI : KnotH → EnvV → Nat → H → H → RM Bool)
  (LDS : Bool → KnotH → EnvV → Nat → H → H → RM DeltaStepH)
  (LR : Bool → KnotH → EnvV → Nat → H → H → RM LazyResH)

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
  M3c.defeqLazyLHF2 x.e (K x.fe n x.e) x.fe (PI (K x.fe n x.e) x.fe) (LDS x.e (K x.fe n x.e) x.fe) (LR x.e (K x.fe n x.e) x.fe) x.a.d x.a.a x.a.b

theorem lits40B (b : BitVec 64) : b + 40#64 - 8#64 = b + 32#64 ∧ b + 40#64 - 16#64 = b + 24#64 ∧
    b + 40#64 - 24#64 = b + 16#64 ∧ b + 40#64 - 32#64 = b + 8#64 ∧ b + 40#64 - 40#64 = b := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- The 40-byte frame at an inner cut's `rsp` `b`, cut from the stack area below `b + 40`. -/
theorem frame5B {lo b : BitVec 64} (hlo : lo.toNat ≤ b.toNat) (hb : b.toNat + 40 < 2 ^ 64) :
    memRegion lo ((b + 40#64).toNat - lo.toNat) = memRegion (b + 32#64) 8 ∗ (memRegion (b + 24#64) 8 ∗
      (memRegion (b + 16#64) 8 ∗ (memRegion (b + 8#64) 8 ∗ (memRegion b 8 ∗
        memRegion lo (b.toNat - lo.toNat))))) := by
  have e : (b + 40#64).toNat = b.toNat + 40 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [frame5 (by rw [e]; lia)]
  obtain ⟨l12, l2, l3, l4, l5⟩ := lits40B b
  rw [l12, l2, l3, l4, l5]

end ConLecheX86.F2.Prove.F7.DefeqLazy
