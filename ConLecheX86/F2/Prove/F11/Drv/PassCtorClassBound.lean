import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Drv.PassCtorClassBound

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Drv.ClsCtor
open_if_ns ConLecheX86.Prove.F11.Drv.ClsCtor

open ConLecheX86.Prove.F11.Blk.RbCut.RbmAux (bind_ok bind_run pure_ok tagOf_fwd getAppFn_fwd stripPis_fwd)
open ConLecheX86.Prove.F11.G4.P4.BlockModel (Ok ok_bind ok_bind' ok_pure ok_fail ok_failDanglingE ok_mono)

variable {σ : Type} [IndCtx σ]

/-! ## 3. `targetMajorOfF2`: where a class's constructors come from -/

/-- **THE READING OF `targetMajorOf`**: every class it resolves has `ClassCtors`. The member arm gives the
left disjunct (`p.members[t]? = some ms` and `ctors := ms.ctors`), the outside arm the right one
(`ctors` is a container lookup's answer). -/
theorem ok_targetMajorOf (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape)
    (pfvs fvs : List Handle) (mty : Handle) :
    Ok (targetMajorOfF2 (σ := σ) mode fe p pfvs fvs mty) (ClassCtors (σ := σ) fe p) := by
  unfold targetMajorOfF2
  refine ok_bind' fun args => ok_bind' fun hd => ok_bind' fun t => ?_
  refine ok_ite (fun _ => ?_) (fun _ => ok_fail)
  refine ok_bind' fun oc => ?_
  split
  · exact ok_failDanglingE
  · rename_i I us
    split
    ·
      refine ok_bind (ok_unwrapOr (σ := σ) _ _) fun ms hms => ok_bind' fun blvls => ?_
      exact ok_ite (fun _ => ok_pure (Or.inl ⟨ms, List.mem_of_getElem? hms, rfl⟩)) (fun _ => ok_fail)
    ·
      refine ok_bind' fun q => ?_
      refine ok_ite (fun _ => ok_fail) (fun _ => ?_)
      refine ok_bind (ok_targetCtorsOf fe I) fun oct hoct => ?_
      cases oct with
      | none => exact ok_fail
      | some pr =>
          obtain ⟨nPc, ctors⟩ := pr
          have hrun := hoct (nPc, ctors) rfl
          refine ok_ite (fun _ => ok_fail) (fun _ => ?_)
          refine ok_bind' fun closed => ?_
          refine ok_ite (fun _ => ok_fail) (fun _ => ?_)
          refine ok_bind' fun occ => ?_
          refine ok_ite (fun _ => ?_) (fun _ => ok_fail_bind)
          refine ok_bind' fun xi => ?_
          obtain ⟨nIdx, sI⟩ := xi
          refine ok_bind' fun l1 => ok_bind' fun l2 => ?_
          refine ok_ite (fun _ => ?_) (fun _ => ok_fail_bind)
          refine ok_pure ?_
          obtain ⟨sa, sb, hsa⟩ := hrun
          exact Or.inr ⟨rfl, I, nPc, sa, sb, hsa⟩

/-! ## 4. The classes' check -/

/-- Every class `classMajors` resolves has `ClassCtors`. -/
theorem ok_classMajors (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (pfvs : List Handle) :
    ∀ keys : List ClassKey,
      Ok (classMajorsF2 (σ := σ) mode fe p pfvs keys) (fun ms => ∀ M ∈ ms, ClassCtors (σ := σ) fe p M)
  | [] => by
      rw [classMajorsF2.eq_1]
      exact ok_pure (fun M hM => absurd hM List.not_mem_nil)
  | key :: keys => by
      rw [classMajorsF2.eq_2]
      refine ok_bind' fun hd => ok_bind' fun mty => ?_
      refine ok_bind (ConLecheX86.F2.Prove.F11.Drv.ClsCtor.ok_targetMajorOf mode fe p pfvs pfvs mty) fun m hm => ?_
      refine ok_bind' fun u => ok_bind (ok_classMajors mode fe p pfvs keys) fun ms hms => ?_
      refine ok_pure fun M hM => ?_
      rcases List.mem_cons.mp hM with rfl | hM'
      · exact hm
      · exact hms M hM'

theorem classCtors_of_checkBlockClasses {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape}
    {params : List Handle} {rd : ClassRead} {ms : List TargetMajor} {s s' : σ}
    (h : (checkBlockClassesF2 (σ := σ) mode fe p params) s = .ok ((rd, ms), s')) :
    ∀ M ∈ ms, ClassCtors (σ := σ) fe p M := by
  have hok : Ok (checkBlockClassesF2 (σ := σ) mode fe p params)
      (fun v => ∀ M ∈ v.2, ClassCtors (σ := σ) fe p M) := by
    unfold checkBlockClassesF2
    refine ok_bind' fun ord => ?_
    cases ord with
    | none => exact ok_fail
    | some rd0 =>
        refine ok_bind' fun keys => ?_
        refine ok_bind (ConLecheX86.F2.Prove.F11.Drv.ClsCtor.ok_classMajors mode fe p params keys) fun ms0 hms0 => ?_
        exact ok_ite (fun _ => ok_pure hms0) (fun _ => ok_fail)
  exact hok s (rd, ms) s' h

/-! ## 5. The bound -/

theorem clsCtorPointwise_of_guarded {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape}
    {params : List Handle} {rd : ClassRead} {ms : List TargetMajor} {s s' : σ}
    (h : (checkBlockClassesF2 (σ := σ) mode fe p params) s = .ok ((rd, ms), s'))
    (hmem : ∀ m ∈ p.members, ∀ c ∈ m.ctors, 3 * c.2 < 2 ^ 32)
    (hg : ∀ M ∈ ms, M.member = none → ∀ c ∈ M.ctors, 3 * c.2 < 2 ^ 32) :
    ∀ M ∈ ms, ∀ c ∈ M.ctors, 3 * c.2 < 2 ^ 32 :=
  fun M hM => three_field_lt_of_guarded hmem (hg M hM) (ConLecheX86.F2.Prove.F11.Drv.ClsCtor.classCtors_of_checkBlockClasses h M hM)

end ConLecheX86.F2.Prove.F11.Drv.ClsCtor
