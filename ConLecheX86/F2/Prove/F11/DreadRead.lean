import ConLecheX86.M4b.ClassRead
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DreadRead

open ConLecheX86.Model
open_if_ns ConLecheX86.Model.Store
open ConLecheX86.Model.Ind

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F11.Dread
open_if_ns ConLecheX86.Prove.F11.Dread
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread

open ConLecheX86.Prove.F11.WalkPureAux

/-! ## The pure readings -/

/-! ## Facts of the pure readings on a well-formed store -/

/-! ## The runs of M4b's readers -/

variable {σ : Type} [IndCtx σ]

/-- **`classReadMinor` when the opener answers `none`.** -/
theorem classReadMinor_none {s s1 : σ} (hwf : (IndCtx.store s).WF) {nP : Nat} {mp : List Nat} {d : Nat}
    {dom : Handle} (hl : ConLecheX86.Prove.F11.Dread.LiveX (IndCtx.store s) dom) (h32 : dom < 2 ^ 32)
    (hop : (openPisAtFvarsFF2 (σ := σ) (ConLecheX86.Prove.F11.Dread.piTysP (IndCtx.store s) dom).length dom d).run s = .ok (none, s1)) :
    (classReadMinorF2 (σ := σ) nP mp d dom).run s = .ok (none, s1) := by
  rw [classReadMinorF2, StateT.run_bind, ConLecheX86.Prove.F11.Dread.piBinders_run hwf _ dom hl (lt_fuel h32), ok_bind]
  dsimp only
  rw [StateT.run_bind, hop, ok_bind]
  rfl

/-- **`classReadMinor` when the opener answers `some (fvs, concl)`**: the pure tail at the store it left. -/
theorem classReadMinor_some {s s1 : σ} (hwf : (IndCtx.store s).WF) {nP : Nat} {mp : List Nat} {d : Nat}
    {dom : Handle} (hl : ConLecheX86.Prove.F11.Dread.LiveX (IndCtx.store s) dom) (h32 : dom < 2 ^ 32) {fvs : List Handle} {concl : Handle}
    (hop : (openPisAtFvarsFF2 (σ := σ) (ConLecheX86.Prove.F11.Dread.piTysP (IndCtx.store s) dom).length dom d).run s =
      .ok (some (fvs, concl), s1))
    (hwf1 : (IndCtx.store s1).WF) (hl1 : ConLecheX86.Prove.F11.Dread.LiveX (IndCtx.store s1) concl) (hc32 : concl < 2 ^ 32)
    (hfv : ∀ f ∈ fvs, ∃ j t, (IndCtx.store s1).viewE? f = some (.fvar j t)) (hf32 : ∀ f ∈ fvs, f < 2 ^ 32)
    (hlow : ∀ sl, ConLecheX86.Prove.F11.Dread.minorTailP (IndCtx.store s1) nP mp d fvs concl = some sl →
      ∀ f ∈ fvs, ConLecheX86.Prove.F11.Dread.IhLow (IndCtx.store s1) nP mp f) :
    (classReadMinorF2 (σ := σ) nP mp d dom).run s = .ok (ConLecheX86.Prove.F11.Dread.minorTailP (IndCtx.store s1) nP mp d fvs concl, s1) := by
  rw [classReadMinorF2, StateT.run_bind, ConLecheX86.Prove.F11.Dread.piBinders_run hwf _ dom hl (lt_fuel h32), ok_bind]
  dsimp only
  rw [StateT.run_bind, hop, ok_bind]
  dsimp only
  rw [StateT.run_bind, ConLecheX86.Prove.F11.Dread.fvarHead_run hwf1 hl1 hc32, ok_bind]
  unfold ConLecheX86.Prove.F11.Dread.minorTailP at hlow ⊢
  cases hfh : ConLecheX86.Prove.F11.Dread.fvarHeadP (IndCtx.store s1) concl with
  | none => rfl
  | some p =>
    simp only [hfh] at hlow
    dsimp only
    cases hcm : Ind.classOfMotiveVar nP mp p with
    | none => rfl
    | some c =>
      simp only [hcm] at hlow
      dsimp only
      rw [StateT.run_bind, ConLecheX86.Prove.F11.Dread.getAppArgs_run hwf1 _ concl hl1 (lt_fuel hc32), ok_bind]
      dsimp only
      rw [ConLecheX86.Prove.F11.Dread.appArgsP_getLast hwf1 hl1]
      cases hla : ConLecheX86.Prove.F11.Dread.lastArgP (IndCtx.store s1) concl with
      | none => rfl
      | some last =>
        simp only [hla] at hlow
        dsimp only
        obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hl1
        have hlast : ConLecheX86.Prove.F11.Dread.LiveX (IndCtx.store s1) last ∧ last < 2 ^ 32 := by
          cases w with
          | app f a =>
            have ha : a = last := by simp only [ConLecheX86.Prove.F11.Dread.lastArgP, hv] at hla; exact Option.some.inj hla
            subst ha
            obtain ⟨-, ⟨ha, ha3⟩⟩ := kids hwf1 hv
            exact ⟨ha, Nat.lt_trans (lt3 ha3) hc32⟩
          | _ => simp only [ConLecheX86.Prove.F11.Dread.lastArgP, hv] at hla; cases hla
        rw [StateT.run_bind, ConLecheX86.Prove.F11.Dread.getAppFn_run hwf1 _ last hlast.1 (lt_fuel hlast.2), ok_bind]
        obtain ⟨hhd, -⟩ := ConLecheX86.Prove.F11.Dread.appFnP_live hwf1 last hlast.1
        obtain ⟨wh, hvh⟩ := Option.isSome_iff_exists.mp hhd
        rw [StateT.run_bind, ConLecheX86.Prove.F11.Dread.tagOf_run hvh, ok_bind]
        cases wh with
        | const n us =>
          simp only [ConLecheX86.Prove.F11.Dread.constNameP, hvh] at hlow
          have hlow' := hlow _ rfl
          simp only [ConLecheX86.Prove.F11.Dread.tagE, beq_self_eq_true, ↓reduceIte, ConLecheX86.Prove.F11.Dread.constNameP, hvh]
          rw [StateT.run_bind, ConLecheX86.Prove.F11.Dread.viewConst_run hvh, ok_bind]
          dsimp only
          rw [StateT.run_bind]
          rw [ConLecheX86.Prove.F11.Dread.filterMapM_run (g := ConLecheX86.Prove.F11.Dread.ihP (IndCtx.store s1) nP mp d) fvs ?_]
          · rfl
          intro x hx
          obtain ⟨j, t, hvx⟩ := hfv x hx
          have hx32 := hf32 x hx
          obtain ⟨ht, ht3⟩ := kids hwf1 hvx
          have ht32 : t < 2 ^ 32 := Nat.lt_trans (lt3 ht3) hx32
          rw [StateT.run_bind, ConLecheX86.Prove.F11.Dread.fvarTypeD_run hvx, ok_bind]
          have hty : ConLecheX86.Prove.F11.Dread.fvarTyP (IndCtx.store s1) x = t := by simp [ConLecheX86.Prove.F11.Dread.fvarTyP, hvx]
          rw [hty, StateT.run_bind, ConLecheX86.Prove.F11.Dread.piResult_run hwf1 _ t ht (lt_fuel ht32), ok_bind]
          obtain ⟨hr, hrle⟩ := ConLecheX86.Prove.F11.Dread.piResP_live hwf1 t ht
          have hr32 : ConLecheX86.Prove.F11.Dread.piResP (IndCtx.store s1) t < 2 ^ 32 := Nat.lt_of_le_of_lt hrle ht32
          rw [StateT.run_bind, ConLecheX86.Prove.F11.Dread.fvarHead_run hwf1 hr hr32, ok_bind]
          unfold ConLecheX86.Prove.F11.Dread.ihP
          rw [hty]
          cases hf2 : ConLecheX86.Prove.F11.Dread.fvarHeadP (IndCtx.store s1) (ConLecheX86.Prove.F11.Dread.piResP (IndCtx.store s1) t) with
          | none => rfl
          | some p2 =>
            dsimp only
            cases hcm2 : Ind.classOfMotiveVar nP mp p2 with
            | none => rfl
            | some tc =>
              dsimp only
              rw [StateT.run_bind, ConLecheX86.Prove.F11.Dread.getAppArgs_run hwf1 _ _ hr (lt_fuel hr32), ok_bind]
              dsimp only
              rw [ConLecheX86.Prove.F11.Dread.appArgsP_getLast hwf1 hr]
              cases hla2 : ConLecheX86.Prove.F11.Dread.lastArgP (IndCtx.store s1) (ConLecheX86.Prove.F11.Dread.piResP (IndCtx.store s1) t) with
              | none => rfl
              | some a =>
                dsimp only
                obtain ⟨wr, hvr⟩ := Option.isSome_iff_exists.mp hr
                have ha : ConLecheX86.Prove.F11.Dread.LiveX (IndCtx.store s1) a ∧ a < 2 ^ 32 := by
                  cases wr with
                  | app f a' =>
                    have he : a' = a := by simp only [ConLecheX86.Prove.F11.Dread.lastArgP, hvr] at hla2; exact Option.some.inj hla2
                    subst he
                    obtain ⟨-, ⟨ha, ha3⟩⟩ := kids hwf1 hvr
                    exact ⟨ha, Nat.lt_trans (lt3 ha3) hr32⟩
                  | _ => simp only [ConLecheX86.Prove.F11.Dread.lastArgP, hvr] at hla2; cases hla2
                rw [StateT.run_bind, ConLecheX86.Prove.F11.Dread.fvarHead_run hwf1 ha.1 ha.2, ok_bind]
                cases hf5 : ConLecheX86.Prove.F11.Dread.fvarHeadP (IndCtx.store s1) a with
                | none => rfl
                | some f =>
                  dsimp only
                  rw [if_pos (hlow' x hx p2 tc a f (by rw [hty]; exact hf2) hcm2 (by rw [hty]; exact hla2) hf5)]
                  rfl
        | _ => simp only [ConLecheX86.Prove.F11.Dread.tagE, ConLecheX86.Prove.F11.Dread.constNameP, hvh]; rfl

end ConLecheX86.F2.Prove.F11.Dread
