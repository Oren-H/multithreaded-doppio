-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.F2.Prove.F11.Nest.CtorsCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap SepProp

namespace ConLecheX86.F2.Prove.F11.Nest.CtorsCuts
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

/-- A read-only word list split at an append. -/
theorem ro_append (a : BitVec 64) (xs ys : List (BitVec 64)) :
    (a ↦₆₄ᵣ* (xs ++ ys)) = (a ↦₆₄ᵣ* xs) ∗ ((a + BitVec.ofNat 64 (8 * xs.length)) ↦₆₄ᵣ* ys) := by
  induction xs generalizing a with
  | nil =>
    have e : a + BitVec.ofNat 64 (8 * 0) = a := by
      apply BitVec.eq_of_toNat_eq; have := a.isLt; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    rw [List.nil_append, pointsToWords64RO_nil, emp_sepConj, List.length_nil, e]
  | cons w ws ih =>
    have e : a + 8#64 + BitVec.ofNat 64 (8 * ws.length) = a + BitVec.ofNat 64 (8 * (w :: ws).length) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_cons]; lia
    rw [List.cons_append, pointsToWords64RO_cons, pointsToWords64RO_cons, ih, sepConj_assoc, e]

/-- The three words of CS entry `j` out of the array (an equality: the rest stays). -/
theorem cs_entry (C : BitVec 64) (cw : List (BitVec 64)) (j : Nat) (hj : 3 * j + 3 ≤ cw.length) :
    (C ↦₆₄ᵣ* cw) = (C ↦₆₄ᵣ* cw.take (3 * j)) ∗
      (((C + BitVec.ofNat 64 (24 * j)) ↦₆₄ᵣ cw.getD (3 * j) 0#64) ∗
        ((C + BitVec.ofNat 64 (24 * j) + 8#64) ↦₆₄ᵣ cw.getD (3 * j + 1) 0#64) ∗
        ((C + BitVec.ofNat 64 (24 * j) + 16#64) ↦₆₄ᵣ cw.getD (3 * j + 2) 0#64)) ∗
      ((C + BitVec.ofNat 64 (24 * j + 24)) ↦₆₄ᵣ* cw.drop (3 * j + 3)) := by
  have h0 : 3 * j < cw.length := by lia
  have h1 : 3 * j + 1 < cw.length := by lia
  have h2 : 3 * j + 2 < cw.length := by lia
  have d0 : cw.drop (3 * j) = cw[3 * j] :: cw.drop (3 * j + 1) := List.drop_eq_getElem_cons h0
  have d1 : cw.drop (3 * j + 1) = cw[3 * j + 1] :: cw.drop (3 * j + 2) := List.drop_eq_getElem_cons h1
  have d2 : cw.drop (3 * j + 2) = cw[3 * j + 2] :: cw.drop (3 * j + 3) := List.drop_eq_getElem_cons h2
  have hsplit : cw = cw.take (3 * j) ++ ([cw.getD (3 * j) 0#64, cw.getD (3 * j + 1) 0#64, cw.getD (3 * j + 2) 0#64]
      ++ cw.drop (3 * j + 3)) := by
    calc cw = cw.take (3 * j) ++ cw.drop (3 * j) := (List.take_append_drop _ _).symm
      _ = _ := by
        rw [d0, d1, d2]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
          List.getElem?_eq_getElem h2, Option.getD_some, List.cons_append, List.nil_append]
  refine (congrArg (fun l => C ↦₆₄ᵣ* l) hsplit).trans ?_
  rw [ro_append, ro_append, pointsToWords64RO_cons, pointsToWords64RO_cons, pointsToWords64RO_cons,
    pointsToWords64RO_nil, sepConj_emp, List.length_take, Nat.min_eq_left (by lia)]
  have e1 : C + BitVec.ofNat 64 (8 * (3 * j)) = C + BitVec.ofNat 64 (24 * j) := by
    congr 2; lia
  have e2 : C + BitVec.ofNat 64 (24 * j) + 8#64 + 8#64 = C + BitVec.ofNat 64 (24 * j) + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : C + BitVec.ofNat 64 (8 * (3 * j)) + BitVec.ofNat 64 (8 * [cw.getD (3 * j) 0#64, cw.getD (3 * j + 1) 0#64,
      cw.getD (3 * j + 2) 0#64].length) = C + BitVec.ofNat 64 (24 * j + 24) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_cons, List.length_nil]
    lia
  rw [e3, e1, e2]

/-! ## The CS array in one shape whatever the LPS lists' place -/

section CsLkShape

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

/-- The cells beside the CS words: BLOCK's for `.blk`, none for `.env`. -/
def nlkXc : NLk → SepProp
  | .blk b => b.cells
  | .env _ => emp

theorem csLk_eq [XHost] (C : BitVec 64) (cs : List (CValH × Nat)) (lk : NLk) :
    CsLk C cs lk = CsRO C cs (nlkLoc lk) ∗ nlkXc lk := by
  cases lk with
  | blk b => rfl
  | env E => simp only [CsLk, nlkLoc, nlkXc, sepConj_emp]

end CsLkShape

/-! ## The nine-slot frame from the slot base -/

variable [XHost] in
/-- `FrameC` from the slot base `b` (`rbp` inside the function): the return cell at `b + 104`, the saved words at
`b + 96 .. b + 72`, slot `j` at `b + 8 j`. -/
def FrameCb (ra : Int64) (t : MachineData) (sl : List (BitVec 64)) (b : BitVec 64) : SepProp :=
  ((b + 104#64) ↦₆₄ ra.toBitVec) ∗ ((b + 96#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((b + 88#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((b + 80#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((b + 72#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    (b ↦₆₄ sl.getD 0 0#64) ∗ ((b + 8#64) ↦₆₄ sl.getD 1 0#64) ∗ ((b + 16#64) ↦₆₄ sl.getD 2 0#64) ∗
    ((b + 24#64) ↦₆₄ sl.getD 3 0#64) ∗ ((b + 32#64) ↦₆₄ sl.getD 4 0#64) ∗ ((b + 40#64) ↦₆₄ sl.getD 5 0#64) ∗
    ((b + 48#64) ↦₆₄ sl.getD 6 0#64) ∗ ((b + 56#64) ↦₆₄ sl.getD 7 0#64) ∗ ((b + 64#64) ↦₆₄ sl.getD 8 0#64)

/-- `FrameC` is `FrameCb` at `b = t.rsp - 104`. -/
theorem FrameC_rel {ra : Int64} {t : MachineData} {sl : List (BitVec 64)} {b : BitVec 64}
    (hb : t.regs.rsp.toBitVec = b + 104#64) : FrameC ra t sl = FrameCb ra t sl b := by
  have e1 : b + 104#64 - 8#64 = b + 96#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 104#64 - 16#64 = b + 88#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 104#64 - 24#64 = b + 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 104#64 - 32#64 = b + 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 104#64 - 104#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : b + 104#64 - 96#64 = b + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : b + 104#64 - 88#64 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : b + 104#64 - 80#64 = b + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e9 : b + 104#64 - 72#64 = b + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e10 : b + 104#64 - 64#64 = b + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e11 : b + 104#64 - 56#64 = b + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e12 : b + 104#64 - 48#64 = b + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e13 : b + 104#64 - 40#64 = b + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [FrameC, FrameCb, hb, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]

/-! ## Calling a fuel-indexed contract -/

section CallRestrict

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost] (T : TierI)

theorem ibKWC_of_restrict {β γ : Type} {sig : ISig β γ} {wpre : β → SepProp} {m : β → EnvV → RM γ}
    {wargs P : IArgs T β → Prop} {d : Nat} {e : Int64}
    (h : (restrictC (ibKWC T sig wpre m wargs) P).Meets d e) :
    (ibKWC T sig wpre m (fun y => wargs y ∧ P y)).Meets d e := by
  intro x R ra t hcall hargs hacc hstk
  exact h x R ra t hcall ⟨⟨hargs.1, hargs.2.1⟩, hargs.2.2⟩ hacc hstk

/-- The fields contract at a bound in the callable form. -/
theorem nfdCf_callable (nd f : Nat) (h : (nfdCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_fields")) :
    (ibKWC T (nfdSig nd) (fun x => NsCells x.C x.ns ∗ memRegion x.Kp (4 * x.nF) ∗ memRegion x.Np (4 * x.nF))
      (fun x fe => @nestFieldsF2 RState T.I x.mode fe x.ctx x.fuel x.prog x.fr.hi x.nF 0 x.cur x.ns [] [])
      (fun y => nestW T (·.ns) y ∧ y.a.fuel ≤ f)).Meets 0 (Kraken.Labels.label! "ib_nest_fields") :=
  ibKWC_of_restrict T h

end CallRestrict

/-! ## The model: the fields' list lengths -/

section Model

open ConLecheX86.Model ConLecheX86.Model.Ind

/-- A bind of the model's monad that succeeds: its first part succeeded. -/
theorem am_bind_inv {σ α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ} {r : β}
    (h : (x >>= f) s = .ok (r, s')) : ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (r, s') := by
  simp only [bind, StateT.bind] at h
  cases hx : x s with
  | error e => rw [hx] at h; cases h
  | ok p => rw [hx] at h; exact ⟨p.1, p.2, rfl, h⟩

/-- `fail` never succeeds. -/
theorem fail_not_ok {σ α : Type} (e : CheckError) (s s' : σ) (r : α) : ¬ ((fail e : AM σ α) s = .ok (r, s')) := by
  intro h
  simp only [fail, throw, throwThe, MonadExceptOf.throw] at h
  cases h

theorem nestFields_len {σ : Type} [IndCtx σ] (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx) (fuel : Nat)
    (prog : List NestHole) (base : Nat) :
    ∀ (nF j : Nat) (cur : Handle) (ns : NestState) (ks : List NestFieldKind) (nds : List Handle) (s s' : σ)
      (r : List NestFieldKind × List Handle × Handle × NestState),
      nestFieldsF2 mode fe ctx fuel prog base nF j cur ns ks nds s = .ok (r, s') →
        r.1.length = ks.length + nF ∧ r.2.1.length = nds.length + nF := by
  intro nF
  induction nF with
  | zero =>
    intro j cur ns ks nds s s' r h
    rw [nestFieldsF2] at h
    simp only [Pure.pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ n ih =>
    intro j cur ns ks nds s s' r h
    rw [nestFieldsF2] at h
    obtain ⟨tg, s1, _, h⟩ := am_bind_inv h
    split at h
    · obtain ⟨vb, s2, _, h⟩ := am_bind_inv h
      split at h
      · exact absurd h (fail_not_ok _ _ _ _)
      · obtain ⟨knn, s3, _, h⟩ := am_bind_inv h
        obtain ⟨fv, s4, _, h⟩ := am_bind_inv h
        obtain ⟨b2, s5, _, h⟩ := am_bind_inv h
        have := ih _ _ _ _ _ _ _ _ h
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        lia
    · exact absurd h (fail_not_ok _ _ _ _)

/-- From field `0` with empty lists (the call of `ib_nest_ctors`): both lists have `nF` entries. -/
theorem nestFields_len0 {σ : Type} [IndCtx σ] {mode : ConLeche.CheckMode} {fe : EnvV} {ctx : NestCtx} {fuel : Nat}
    {prog : List NestHole} {base nF : Nat} {cur : Handle} {ns : NestState} {s s' : σ}
    {r : List NestFieldKind × List Handle × Handle × NestState}
    (h : nestFieldsF2 mode fe ctx fuel prog base nF 0 cur ns [] [] s = .ok (r, s')) :
    r.1.length = nF ∧ r.2.1.length = nF := by
  have := nestFields_len mode fe ctx fuel prog base nF 0 cur ns [] [] s s' r h
  simpa using this

end Model

section FrameHi

open X86WP.Mech
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F7

variable [XHost] (T : TierI)

/-- An existential of the memory into the context. -/
theorem wpS_ex {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ x, wpS p Q E s (SepProp.Satisfies (P x))) :
    wpS p Q E s (SepProp.Satisfies (∃∗ x, P x)) := by
  intro m ⟨hh, ⟨x, hx⟩, hk⟩
  exact h x m ⟨hh, hx, hk⟩

theorem words11 (F : BitVec 64) (fw : List (BitVec 64)) (h : fw.length = 11) :
    (F ↦₆₄* fw) = ((F ↦₆₄ fw.getD 0 0#64) ∗ ((F + 8#64) ↦₆₄ fw.getD 1 0#64) ∗ ((F + 16#64) ↦₆₄ fw.getD 2 0#64) ∗
      ((F + 24#64) ↦₆₄ fw.getD 3 0#64) ∗ ((F + 32#64) ↦₆₄ fw.getD 4 0#64) ∗ ((F + 40#64) ↦₆₄ fw.getD 5 0#64) ∗
      ((F + 48#64) ↦₆₄ fw.getD 6 0#64) ∗ ((F + 56#64) ↦₆₄ fw.getD 7 0#64) ∗ ((F + 64#64) ↦₆₄ fw.getD 8 0#64) ∗
      ((F + 72#64) ↦₆₄ fw.getD 9 0#64) ∗ ((F + 80#64) ↦₆₄ fw.getD 10 0#64)) := by
  rcases fw with _ | ⟨f0, _ | ⟨f1, _ | ⟨f2, _ | ⟨f3, _ | ⟨f4, _ | ⟨f5, _ | ⟨f6, _ | ⟨f7, _ | ⟨f8, _ | ⟨f9,
    _ | ⟨f10, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals (try (simp only [List.length_cons, List.length_nil] at h <;> lia))
  simp [BitVec.add_assoc]

/-- The FRAME's cells other than `FR_HI` (`F + 16`, holding `w`). -/
def FrameRest (F C P : BitVec 64) (fr : NFrame) (w : BitVec 64) : SepProp :=
  ∃∗ fw : List (BitVec 64), ⌜(fw.length = 11 ∧ fw.getD 0 0#64 = C ∧ fw.getD 1 0#64 = P ∧
      (fw.getD 2 0#64).toNat = fr.hi ∧ (fw.getD 3 0#64).toNat = fr.us ∧ (fw.getD 5 0#64).toNat = fr.ds.length ∧
      (fw.getD 7 0#64).toNat = fr.names.length ∧ fr.holes.length = fr.names.length ∧
      (fw.getD 9 0#64).toNat = fr.fuel ∧ fw.getD 10 0#64 = (if fr.root then 1#64 else 0#64) ∧ RdOK F 128) ∧
      fw.getD 2 0#64 = w⌝ ∗
    (((F ↦₆₄ fw.getD 0 0#64) ∗ ((F + 8#64) ↦₆₄ fw.getD 1 0#64) ∗
      ((F + 24#64) ↦₆₄ fw.getD 3 0#64) ∗ ((F + 32#64) ↦₆₄ fw.getD 4 0#64) ∗ ((F + 40#64) ↦₆₄ fw.getD 5 0#64) ∗
      ((F + 48#64) ↦₆₄ fw.getD 6 0#64) ∗ ((F + 56#64) ↦₆₄ fw.getD 7 0#64) ∗ ((F + 64#64) ↦₆₄ fw.getD 8 0#64) ∗
      ((F + 72#64) ↦₆₄ fw.getD 9 0#64) ∗ ((F + 80#64) ↦₆₄ fw.getD 10 0#64)) ∗
     HsRO (fw.getD 4 0#64) fr.ds ∗ HsRO (fw.getD 6 0#64) fr.names ∗ HsRO (fw.getD 8 0#64) fr.holes ∗
     Rfv.FvOwn (F + 88#64) (.keyMap fr.ds fr.holes))

theorem frame_open (F C P : BitVec 64) (fr : NFrame) :
    FrameCells F C P fr ⊢ ∃∗ w : BitVec 64, ⌜w.toNat = fr.hi ∧ RdOK F 128⌝ ∗
      (((F + 16#64) ↦₆₄ w) ∗ FrameRest F C P fr w) := by
  unfold FrameCells
  refine sepExists_elim fun fw => pure_elim fun hA => ?_
  refine entails_trans ?_ (sepExists_intro (fw.getD 2 0#64))
  refine entails_trans ?_ (pure_intro ⟨hA.2.2.2.1, hA.2.2.2.2.2.2.2.2.2.2⟩)
  unfold FrameRest
  refine entails_trans ?_ (sepConj_mono_right (sepExists_intro fw))
  refine entails_trans ?_ (sepConj_mono_right (pure_intro ⟨hA, rfl⟩))
  rw [words11 F fw hA.1]
  xent

theorem frame_close (F C P : BitVec 64) (fr : NFrame) (w : BitVec 64) :
    ((F + 16#64) ↦₆₄ w) ∗ FrameRest F C P fr w ⊢ FrameCells F C P fr := by
  unfold FrameRest FrameCells
  rw [sepConj_sepExists]
  refine sepExists_elim fun fw => ?_
  rw [sepConj_pure_left_comm]
  refine pure_elim fun hA => ?_
  refine entails_trans ?_ (sepExists_intro fw)
  refine entails_trans ?_ (pure_intro hA.1)
  rw [words11 F fw hA.1.1, hA.2]
  xent

/-- The LPS link's tie moves along an image with the same env image. -/
theorem tie_of_env {EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V} {lk : NLk} {x x' : KImg T.V} (h : x'.env = x.env)
    (ht : ConLecheX86.F2.Prove.F11.Nest.NLk.tie T EL lk x) : ConLecheX86.F2.Prove.F11.Nest.NLk.tie T EL lk x' := by
  cases lk with
  | blk b => trivial
  | env E => show EL.img x'.env = E; rw [h]; exact ht

theorem frame_hi_eq (F C P : BitVec 64) (fr : NFrame) :
    FrameCells F C P fr = ∃∗ w : BitVec 64, ⌜w.toNat = fr.hi ∧ RdOK F 128⌝ ∗
      (((F + 16#64) ↦₆₄ w) ∗ FrameRest F C P fr w) :=
  X86WP.Heap.Entails.antisymm (frame_open F C P fr) (sepExists_elim fun w => pure_elim fun _ => frame_close F C P fr w)

end FrameHi

end ConLecheX86.F2.Prove.F11.Nest.CtorsCuts
