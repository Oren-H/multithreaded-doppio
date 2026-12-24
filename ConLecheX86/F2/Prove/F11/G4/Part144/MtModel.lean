-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4.P6Model
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.Part144.MtModel
open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.G4.Part144.Mt
open_if_ns ConLecheX86.Prove.F11.G4.Part144.Mt
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.Part144

variable {σ : Type} [IndCtx σ]

/-! ## The recursive fields -/

/-! ## The two equations of `ihsGo` -/

theorem ihsGo_cons (g : ClassGen) (x : ClassCtor) (d : Nat) (fvs ws : List Handle) (l : Nat)
    (i t tele : Nat) (rest : List (Nat × Nat × Nat)) :
    ClassGen.minorTy.ihsGoF2 (σ := σ) g x d fvs ws l ((i, t, tele) :: rest) = (do
      let e := d + x.nF + l
      let w ← exprGetDF2 ws i
      match ← g.ihPartsF2 t tele w e with
      | none => pure none
      | some (xs, idx) => do
        let f ← exprGetDF2 fvs i
        let fx ← mkAppNF2 f xs
        let mt ← g.motVarF2 t
        let body ← mkAppNF2 mt (idx ++ [fx])
        let bs ← xs.mapM g.binder
        let ih ← closeTelescopeF2 bs e body
        match ← ClassGen.minorTy.ihsGoF2 g x d fvs ws (l + 1) rest with
        | none => pure none
        | some ihs => pure (some (ih :: ihs))) := rfl

end ConLecheX86.F2.Prove.F11.G4.Part144.Mt

namespace ConLecheX86.F2.Prove.F11.G4.Part144.Mt
open_if_ns ConLecheX86.Prove.F11.G4.Part144.Mt
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.Part144

variable {σ : Type} [IndCtx σ]

/-! ## The model's steps -/

theorem minorTy_eq (g : ClassGen) (c : Nat) (x : ClassCtor) (d : Nat) :
    (g.minorTyF2 c x d : AM σ _) = (do
      let ci ← targetMajorAtF2 g.cls c
      match ← openPisAtFvarsFF2 x.nF x.tyD d with
      | none => pure none
      | some (fvs, res) =>
        match ← targetPiDomsWithF2 fvs x.tyN with
        | none => pure none
        | some ws =>
          match ← ClassGen.minorTy.ihsGoF2 g x d fvs ws 0 (ConLecheX86.Prove.F11.G4.Part144.Mt.recsOf x) with
          | none => pure none
          | some ihs => do
            let ra ← getAppArgs coreWalkFuel res
            let cc ← internEF2 (.const x.cv.name ci.lvls)
            let capp ← mkAppNF2 cc (ci.ds ++ fvs)
            let mc ← g.motVarF2 c
            let concl ← mkAppNF2 mc (ra.drop ci.nPc ++ [capp])
            let fbs ← fvs.mapM g.binder
            let r ← closeTelescopeF2 (fbs ++ ihs) d concl
            pure (some r)) := rfl

/-- **`openPisAtFvarsF` says `none`**: the whole model answers `none`, at that state, whatever the class
record was. The second step of `minorTy_eq`, with the first one's run passed in. -/
theorem minorTy_none_open {g : ClassGen} {c : Nat} {x : ClassCtor} {d : Nat} {s0 s1 s2 : σ}
    {ci : TargetMajor} (h1 : (targetMajorAtF2 g.cls c).run s0 = .ok (ci, s1))
    (h2 : (openPisAtFvarsFF2 x.nF x.tyD d).run s1 = .ok (none, s2)) :
    (g.minorTyF2 c x d).run s0 = .ok (none, s2) := by
  rw [minorTy_eq, StateT.run_bind, h1]
  show (do let r ← (openPisAtFvarsFF2 x.nF x.tyD d).run s1; _) = _
  rw [h2]
  rfl

/-- **`targetPiDomsWith` says `none`**: the same answer one step later. -/
theorem minorTy_none_doms {g : ClassGen} {c : Nat} {x : ClassCtor} {d : Nat} {s0 s1 s2 s3 : σ}
    {ci : TargetMajor} {fvs : List Handle} {res : Handle}
    (h1 : (targetMajorAtF2 g.cls c).run s0 = .ok (ci, s1))
    (h2 : (openPisAtFvarsFF2 x.nF x.tyD d).run s1 = .ok (some (fvs, res), s2))
    (h3 : (targetPiDomsWithF2 fvs x.tyN).run s2 = .ok (none, s3)) :
    (g.minorTyF2 c x d).run s0 = .ok (none, s3) := by
  rw [minorTy_eq, StateT.run_bind, h1]
  show (do let r ← (openPisAtFvarsFF2 x.nF x.tyD d).run s1; _) = _
  rw [h2]
  show (do let r ← (targetPiDomsWithF2 fvs x.tyN).run s2; _) = _
  rw [h3]
  rfl

/-! ## The conclusion's invariant -/

/-- **What the function has done when it reaches the copy loops** (the conclusion `concl` built, the binders
`bs` read, the hypotheses `ihs`, the state `sc`): the last step alone, `closeTelescope (bs ++ ihs) d concl`,
is a run of the whole model from the entry state. The copy loops only fill the array that step reads, so this
is what the `cp1` and `cp2` cuts carry; the conclusion's region is what proves it, out of `IDone.last` and
`binders_run`. -/
def CDone (g : ClassGen) (c : Nat) (x : ClassCtor) (d : Nat) (s0 : σ) (bs ihs : List Handle)
    (concl : Handle) (sc : σ) : Prop :=
  ∀ r s', (closeTelescopeF2 (bs ++ ihs) d concl).run sc = .ok (r, s') →
    (g.minorTyF2 c x d).run s0 = .ok (some r, s')

/-! ## The field loop's invariant -/

/-- **What the field loop has done after `l` recursive fields** (the hypotheses `ihs`, the state `sl`): every
continuation of `ihsGo` from the `l`-th recursive field is a run of the whole from the loop's first state. -/
def IDone (g : ClassGen) (x : ClassCtor) (d : Nat) (fvs ws : List Handle) (s0 : σ) (l : Nat) (sl : σ)
    (ihs : List Handle) : Prop :=
  ∀ v s', (ClassGen.minorTy.ihsGoF2 g x d fvs ws l ((ConLecheX86.Prove.F11.G4.Part144.Mt.recsOf x).drop l)).run sl = .ok (v, s') →
    (ClassGen.minorTy.ihsGoF2 g x d fvs ws 0 (ConLecheX86.Prove.F11.G4.Part144.Mt.recsOf x)).run s0 = .ok (v.map (ihs ++ ·), s')

theorem IDone.zero (g : ClassGen) (x : ClassCtor) (d : Nat) (fvs ws : List Handle) (s0 : σ) :
    IDone g x d fvs ws s0 0 s0 [] := by
  intro v s' h
  rw [List.drop_zero] at h
  rw [h]; cases v <;> rfl

/-- **One recursive field done**: its eight steps in the model's order, the entry taken from the list. -/
theorem IDone.step {g : ClassGen} {x : ClassCtor} {d : Nat} {fvs ws : List Handle} {s0 sl : σ} {l : Nat}
    {ihs : List Handle} {i t tele : Nat} {w f fx mt body ih : Handle} {xs idx bs : List Handle}
    {s1 s2 s3 s4 s5 s6 s7 s8 : σ}
    (hent : (ConLecheX86.Prove.F11.G4.Part144.Mt.recsOf x)[l]? = some (i, t, tele)) (hd : IDone g x d fvs ws s0 l sl ihs)
    (hw : (exprGetDF2 ws i).run sl = .ok (w, s1))
    (hih : (g.ihPartsF2 t tele w (d + x.nF + l)).run s1 = .ok (some (xs, idx), s2))
    (hf : (exprGetDF2 fvs i).run s2 = .ok (f, s3))
    (hfx : (mkAppNF2 f xs).run s3 = .ok (fx, s4))
    (hmt : (g.motVarF2 t).run s4 = .ok (mt, s5))
    (hbody : (mkAppNF2 mt (idx ++ [fx])).run s5 = .ok (body, s6))
    (hbs : (xs.mapM g.binder).run s6 = .ok (bs, s7))
    (hct : (closeTelescopeF2 bs (d + x.nF + l) body).run s7 = .ok (ih, s8)) :
    IDone g x d fvs ws s0 (l + 1) s8 (ihs ++ [ih]) := by
  intro v s' h
  have hl : l < (ConLecheX86.Prove.F11.G4.Part144.Mt.recsOf x).length := by
    rcases Nat.lt_or_ge l (ConLecheX86.Prove.F11.G4.Part144.Mt.recsOf x).length with hlt | hge
    · exact hlt
    · rw [List.getElem?_eq_none hge] at hent
      simp at hent
  have hdrop : (ConLecheX86.Prove.F11.G4.Part144.Mt.recsOf x).drop l = (i, t, tele) :: (ConLecheX86.Prove.F11.G4.Part144.Mt.recsOf x).drop (l + 1) := by
    rw [List.drop_eq_getElem_cons hl]
    congr 1
    rw [List.getElem?_eq_getElem hl] at hent
    exact Option.some.inj hent
  have h2 : (ClassGen.minorTy.ihsGoF2 g x d fvs ws l ((ConLecheX86.Prove.F11.G4.Part144.Mt.recsOf x).drop l)).run sl = .ok (v.map (ih :: ·), s') := by
    rw [hdrop, ihsGo_cons, StateT.run_bind, hw]
    show (do let r ← (g.ihPartsF2 t tele w (d + x.nF + l)).run s1; _) = _
    rw [hih]
    show (do let r ← (exprGetDF2 fvs i).run s2; _) = _
    rw [hf]
    show (do let r ← (mkAppNF2 f xs).run s3; _) = _
    rw [hfx]
    show (do let r ← (g.motVarF2 t).run s4; _) = _
    rw [hmt]
    show (do let r ← (mkAppNF2 mt (idx ++ [fx])).run s5; _) = _
    rw [hbody]
    show (do let r ← (xs.mapM g.binder).run s6; _) = _
    rw [hbs]
    show (do let r ← (closeTelescopeF2 bs (d + x.nF + l) body).run s7; _) = _
    rw [hct]
    show (do let r ← (ClassGen.minorTy.ihsGoF2 g x d fvs ws (l + 1) ((ConLecheX86.Prove.F11.G4.Part144.Mt.recsOf x).drop (l + 1))).run s8; _) = _
    rw [h]
    cases v <;> rfl
  rw [hd _ _ h2]
  cases v <;> simp

/-- **A field whose hypothesis is `none`**: the whole answer is `none`. -/
theorem IDone.stop {g : ClassGen} {x : ClassCtor} {d : Nat} {fvs ws : List Handle} {s0 sl : σ} {l : Nat}
    {ihs : List Handle} {i t tele : Nat} {w : Handle} {s1 s2 : σ}
    (hent : (ConLecheX86.Prove.F11.G4.Part144.Mt.recsOf x)[l]? = some (i, t, tele)) (hd : IDone g x d fvs ws s0 l sl ihs)
    (hw : (exprGetDF2 ws i).run sl = .ok (w, s1))
    (hih : (g.ihPartsF2 t tele w (d + x.nF + l)).run s1 = .ok (none, s2)) :
    (ClassGen.minorTy.ihsGoF2 g x d fvs ws 0 (ConLecheX86.Prove.F11.G4.Part144.Mt.recsOf x)).run s0 = .ok (none, s2) := by
  have hl : l < (ConLecheX86.Prove.F11.G4.Part144.Mt.recsOf x).length := by
    rcases Nat.lt_or_ge l (ConLecheX86.Prove.F11.G4.Part144.Mt.recsOf x).length with hlt | hge
    · exact hlt
    · rw [List.getElem?_eq_none hge] at hent
      simp at hent
  have hdrop : (ConLecheX86.Prove.F11.G4.Part144.Mt.recsOf x).drop l = (i, t, tele) :: (ConLecheX86.Prove.F11.G4.Part144.Mt.recsOf x).drop (l + 1) := by
    rw [List.drop_eq_getElem_cons hl]
    congr 1
    rw [List.getElem?_eq_getElem hl] at hent
    exact Option.some.inj hent
  have h2 : (ClassGen.minorTy.ihsGoF2 g x d fvs ws l ((ConLecheX86.Prove.F11.G4.Part144.Mt.recsOf x).drop l)).run sl = .ok (none, s2) := by
    rw [hdrop, ihsGo_cons, StateT.run_bind, hw]
    show (do let r ← (g.ihPartsF2 t tele w (d + x.nF + l)).run s1; _) = _
    rw [hih]; rfl
  have := hd none s2 h2
  simpa using this

/-- **Every field done**: the loop's answer is the model's list. -/
theorem IDone.last {g : ClassGen} {x : ClassCtor} {d : Nat} {fvs ws : List Handle} {s0 sn : σ}
    {ihs : List Handle} (hd : IDone g x d fvs ws s0 (ConLecheX86.Prove.F11.G4.Part144.Mt.recsOf x).length sn ihs) :
    (ClassGen.minorTy.ihsGoF2 g x d fvs ws 0 (ConLecheX86.Prove.F11.G4.Part144.Mt.recsOf x)).run s0 = .ok (some ihs, sn) := by
  have := hd (some []) sn (by rw [List.drop_length]; rfl)
  simpa using this

end ConLecheX86.F2.Prove.F11.G4.Part144.Mt
