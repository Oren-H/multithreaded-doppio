import ConLecheX86.Prove.F11.ExtKeep.M3a
import ConLecheX86.Prove.F11.ExtKeep.Infer
import ConLecheX86.F2.Prove.F11.ExtKeep.Infer
import ConLecheX86.Prove.F11.ExtKeep.Levels
import ConLecheX86.F2.Prove.F11.ExtKeep.Levels
import ConLecheX86.M3a.WhnfCore
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Spine

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.ExtKeep ConLecheX86.Prove.F11.ExtKeep.Knot
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep.Knot
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep
open ConLecheX86.Prove.F11.ExtKeep.M3c
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep.M3c
open ConLecheX86.Prove.F11.ExtKeep.Infer
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep.Infer

namespace ConLecheX86.F2.Prove.F11.ExtKeep.M3a
open_if_ns ConLecheX86.Prove.F11.ExtKeep.M3a
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

/-- M3k's level equivalence (`isEquivLH`). -/
theorem kExtKeep_isEquivLH (u v : Handle) : KExtKeep (isEquivLHF2 u v) :=
  kExtKeep_of_dkx (Levels.isEquivLH_dkX u v)

theorem internName_decl : ∀ (n : ConLeche.Name) (st : Store) (h : Handle) (st' : Store),
    Red.internNameF2 st n = some (h, st') → ExtTop st st' := by
  intro n
  induction n with
  | anonymous => intro st h st' hr; exact intern_extTop hr
  | str p s ih =>
    intro st h st' hr
    rw [Red.internNameF2] at hr
    obtain ⟨⟨hp, st1⟩, h1, hr1⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨⟨hs, st2⟩, h2, hr2⟩ := Option.bind_eq_some_iff.mp hr1
    exact ((ih st hp st1 h1).trans' (intern_extTop (v := .s _) h2)).trans' (intern_extTop hr2)
  | num p k ih =>
    intro st h st' hr
    rw [Red.internNameF2] at hr
    obtain ⟨⟨hp, st1⟩, h1, hr1⟩ := Option.bind_eq_some_iff.mp hr
    exact (ih st hp st1 h1).trans' (intern_extTop hr1)

/-- `Red.nameH`: the handle of a con-leche name. -/
theorem kExtKeep_Red_nameH (n : ConLeche.Name) : KExtKeep (Red.nameHF2 n) := by
  unfold Red.nameHF2
  exact kExtKeep_runW (fun st h st' hr => internName_decl n st h st' hr)

/-- `Red.findName`: intern the name, then read the environment view. -/
theorem kExtKeep_Red_findName (fe : EnvV) (n : ConLeche.Name) :
    KExtKeep (Red.findNameF2 fe n) := by
  unfold Red.findNameF2
  exact kExtKeep_bind (kExtKeep_Red_nameH n)
    (fun _ => kExtKeep_of_stateSame (kStateSame_Red_findC fe _))

/-- `Red.natLitH`: three lookups, each interning its name. -/
theorem kExtKeep_Red_natLitH (fe : EnvV) : KExtKeep (Red.natLitHF2 fe) := by
  unfold Red.natLitHF2
  refine kExtKeep_bind (kExtKeep_Red_findName fe _) (fun _ => ?_)
  refine kExtKeep_bind (kExtKeep_Red_findName fe _) (fun _ => ?_)
  refine kExtKeep_bind (kExtKeep_Red_findName fe _) (fun _ => ?_)
  exact kExtKeep_pure _

/-- `Red.strLitH`: a read. -/
theorem kExtKeep_Red_strLitH (fe : EnvV) : KExtKeep (Red.strLitH fe) :=
  kExtKeep_of_stateSame (kStateSame_Red_strLitH fe)

/-- `Red.byteLitH`: a read. -/
theorem kExtKeep_Red_byteLitH (fe : EnvV) : KExtKeep (Red.byteLitH fe) :=
  kExtKeep_of_stateSame (kStateSame_Red_byteLitH fe)

/-! ## The spine reads and the application builders -/

/-- `Red.mkAppRange`: one `mkApp` per argument of the range (on the range's own measure). -/
theorem kExtKeep_Red_mkAppRangeF (args : Array Handle) :
    ∀ (n i j : Nat) (f : Handle), j - i ≤ n → KExtKeep (Red.mkAppRangeF2 f args i j) := by
  intro n
  induction n with
  | zero =>
    intro i j f hn
    unfold Red.mkAppRangeF2
    split
    · rename_i h; exact absurd h.1 (by lia)
    · exact kExtKeep_pure _
  | succ n ih =>
    intro i j f hn
    unfold Red.mkAppRangeF2
    split
    · rename_i h
      exact kExtKeep_bind (M3c.kExtKeep_Red_mkApp _ _) (fun _ => ih (i + 1) j _ (by lia))
    · exact kExtKeep_pure _

theorem kExtKeep_Red_mkAppRange (f : Handle) (args : Array Handle) (i j : Nat) :
    KExtKeep (Red.mkAppRangeF2 f args i j) :=
  kExtKeep_Red_mkAppRangeF args (j - i) i j f (Nat.le_refl _)

/-! ## Literals to constructors -/

/-- `Red.const0 n` = `Expr.const n []`. -/
theorem kExtKeep_Red_const0 (n : ConLeche.Name) : KExtKeep (Red.const0F2 n) := by
  unfold Red.const0F2
  refine kExtKeep_bind (kExtKeep_Red_nameH n) (fun _ => ?_)
  exact kExtKeep_bind kExtKeep_Red_lsNil (fun _ => M3c.kExtKeep_Red_mkE _)

/-- `Red.constZ n` = `Expr.const n [zero]`. -/
theorem kExtKeep_Red_constZ (n : ConLeche.Name) : KExtKeep (Red.constZF2 n) := by
  unfold Red.constZF2
  refine kExtKeep_bind (kExtKeep_runW (fun st h st' hr => intern_extTop hr)) (fun _ => ?_)
  refine kExtKeep_bind (kExtKeep_Red_nameH n) (fun _ => ?_)
  exact kExtKeep_bind (kExtKeep_Red_mkLs _) (fun _ => M3c.kExtKeep_Red_mkE _)

/-- `Red.natLitToCtor`: `Nat.zero`, or `Nat.succ` applied to the literal below. -/
theorem kExtKeep_Red_natLitToCtor (n : Nat) : KExtKeep (Red.natLitToCtorMkF2 n) := by
  unfold Red.natLitToCtorMkF2
  split
  · exact kExtKeep_Red_const0 _
  · refine kExtKeep_bind (kExtKeep_Red_const0 _) (fun _ => ?_)
    exact kExtKeep_bind (M3c.kExtKeep_Red_mkEMk _) (fun _ => M3c.kExtKeep_Red_mkApp _ _)

/-- `Red.strLitToCtor`: the character list built from the back. -/
theorem kExtKeep_Red_strLitToCtor (s : String) : KExtKeep (Red.strLitToCtorF2 s) := by
  unfold Red.strLitToCtorF2
  refine kExtKeep_bind (kExtKeep_Red_constZ _) (fun _ => ?_)
  refine kExtKeep_bind (kExtKeep_Red_const0 _) (fun _ => ?_)
  refine kExtKeep_bind (kExtKeep_Red_const0 _) (fun _ => ?_)
  refine kExtKeep_bind (kExtKeep_Red_constZ _) (fun _ => ?_)
  refine kExtKeep_bind (M3c.kExtKeep_Red_mkApp _ _) (fun _ => ?_)
  refine kExtKeep_bind (M3c.kExtKeep_Red_mkApp _ _) (fun _ => ?_)
  refine kExtKeep_bind (kExtKeep_foldrM ?_ _ _) (fun _ => ?_)
  · intro c e
    refine kExtKeep_bind (kExtKeep_Red_mkE _) (fun _ => ?_)
    refine kExtKeep_bind (M3c.kExtKeep_Red_mkApp _ _) (fun _ => ?_)
    exact kExtKeep_bind (M3c.kExtKeep_Red_mkApp _ _) (fun _ => M3c.kExtKeep_Red_mkApp _ _)
  · exact kExtKeep_bind (kExtKeep_Red_const0 _) (fun _ => M3c.kExtKeep_Red_mkApp _ _)

/-- `Red.byteLitDataH`: the byte list built from the back. -/
theorem kExtKeep_Red_byteLitDataH (b : ByteArray) : KExtKeep (Red.byteLitDataHF2 b) := by
  unfold Red.byteLitDataHF2
  refine kExtKeep_bind (kExtKeep_Red_constZ _) (fun _ => ?_)
  refine kExtKeep_bind (kExtKeep_Red_const0 _) (fun _ => ?_)
  refine kExtKeep_bind (kExtKeep_Red_constZ _) (fun _ => ?_)
  refine kExtKeep_bind (kExtKeep_Red_const0 _) (fun _ => ?_)
  refine kExtKeep_bind (kExtKeep_Red_constZ _) (fun _ => ?_)
  refine kExtKeep_bind (M3c.kExtKeep_Red_mkApp _ _) (fun _ => ?_)
  refine kExtKeep_bind (M3c.kExtKeep_Red_mkApp _ _) (fun _ => ?_)
  refine kExtKeep_bind (M3c.kExtKeep_Red_mkApp _ _) (fun _ => ?_)
  refine kExtKeep_bind (kExtKeep_foldrM ?_ _ _) (fun _ => M3c.kExtKeep_Red_mkApp _ _)
  intro c e
  refine kExtKeep_bind (kExtKeep_Red_mkE _) (fun _ => ?_)
  refine kExtKeep_bind (M3c.kExtKeep_Red_mkApp _ _) (fun _ => ?_)
  exact kExtKeep_bind (M3c.kExtKeep_Red_mkApp _ _) (fun _ => M3c.kExtKeep_Red_mkApp _ _)

/-- `Red.litProjH`: a literal's projection. -/
theorem kExtKeep_Red_litProjH (fe : EnvV) (sn : Handle) (i w : Nat) : KExtKeep (Red.litProjHF2 fe sn i w) := by
  unfold Red.litProjHF2
  repeat' (first
    | with_reducible exact kExtKeep_pure _
    | with_reducible exact kExtKeep_throw _
    | with_reducible exact kExtKeep_of_stateSame kStateSame_get
    | with_reducible exact kExtKeep_Red_strLitH _
    | with_reducible exact kExtKeep_Red_byteLitH _
    | with_reducible exact kExtKeep_of_stateSame (kStateSame_Red_bytesOf _)
    | with_reducible exact kExtKeep_Red_byteLitDataH _
    | with_reducible exact kExtKeep_Red_mkE _
    | with_reducible refine kExtKeep_bind ?_ (fun _ => ?_)
    | split)

/-- `Red.ofListTyH`, `Red.charOfNatTyH`, `Red.sortOneH`: the three expected types. -/
theorem kExtKeep_Red_ofListTyH : KExtKeep Red.ofListTyHF2 := by
  unfold Red.ofListTyHF2
  refine kExtKeep_bind (kExtKeep_Red_constZ _) (fun _ => ?_)
  refine kExtKeep_bind (kExtKeep_Red_const0 _) (fun _ => ?_)
  refine kExtKeep_bind (M3c.kExtKeep_Red_mkApp _ _) (fun _ => ?_)
  exact kExtKeep_bind (kExtKeep_Red_const0 _) (fun _ => M3c.kExtKeep_Red_mkE _)

theorem kExtKeep_Red_charOfNatTyH : KExtKeep Red.charOfNatTyHF2 := by
  unfold Red.charOfNatTyHF2
  refine kExtKeep_bind (kExtKeep_Red_const0 _) (fun _ => ?_)
  exact kExtKeep_bind (kExtKeep_Red_const0 _) (fun _ => M3c.kExtKeep_Red_mkE _)

theorem kExtKeep_Red_sortOneH : KExtKeep Red.sortOneHF2 := by
  unfold Red.sortOneHF2
  refine kExtKeep_bind (kExtKeep_runW (fun st h st' hr => intern_extTop hr)) (fun _ => ?_)
  refine kExtKeep_bind (kExtKeep_runW (fun st h st' hr => intern_extTop hr)) (fun _ => ?_)
  exact kExtKeep_Red_mkE _

/-- `Red.ofListOnH`: the guard of the old string-literal rule. -/
theorem kExtKeep_Red_ofListOnH (fe : EnvV) : KExtKeep (Red.ofListOnHF2 fe) := by
  unfold Red.ofListOnHF2
  repeat' (first
    | with_reducible exact kExtKeep_pure _
    | with_reducible exact kExtKeep_of_stateSame kStateSame_get
    | with_reducible exact kExtKeep_Red_ofListTyH
    | with_reducible exact kExtKeep_Red_charOfNatTyH
    | with_reducible exact kExtKeep_Red_sortOneH
    | with_reducible refine kExtKeep_bind ?_ (fun _ => ?_)
    | split)

/-- `Red.strOfListExpandH`: the old string-literal rule. -/
theorem kExtKeep_Red_strOfListExpandH (fe : EnvV) (a b : Handle) : KExtKeep (Red.strOfListExpandHF2 fe a b) := by
  unfold Red.strOfListExpandHF2
  repeat' (first
    | with_reducible exact kExtKeep_pure _
    | with_reducible exact kExtKeep_of_stateSame (kStateSame_Red_view _)
    | with_reducible exact kExtKeep_of_stateSame (kStateSame_Red_lsLen _)
    | with_reducible exact kExtKeep_of_stateSame (kStateSame_Red_strOf _)
    | with_reducible exact kExtKeep_Red_ofListOnH _
    | with_reducible exact kExtKeep_Red_strLitToCtor _
    | with_reducible refine kExtKeep_bind ?_ (fun _ => ?_)
    | split)

/-- `instSpineChainW`: one `inst1W` per argument. -/
theorem instSpineChainW_decl : ∀ (as : List Handle) (st : Store) (t : Nat) (e r : Handle)
    (st' : Store), instSpineChainWF2 st as t e = some (r, st') → ExtTop st st' := by
  intro as
  induction as with
  | nil =>
    intro st t e r st' hr
    rw [instSpineChainWF2] at hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, rfl⟩ := hr
    exact ExtTop.refl _
  | cons a as ih =>
    intro st t e r st' hr
    rw [instSpineChainWF2] at hr
    cases h1 : inst1WF2 st e a t with
    | none => rw [h1] at hr; cases hr
    | some q =>
      obtain ⟨e', st1⟩ := q
      rw [h1] at hr
      exact (inst1W_ext h1).trans' (ih st1 (t - 1) e' r st' hr)

/-- `instSpineW`: the bulk walk where the spine is full, the chain otherwise. -/
theorem instSpineW_decl {u : MemoPolicy} {st st' : Store} {args : List Handle} {t : Nat}
    {e r : Handle} (hr : instSpineWF2 u st args t e = some (r, st')) : ExtTop st st' := by
  unfold instSpineWF2 at hr
  split at hr
  · exact instRevW_decl hr
  · exact instSpineChainW_decl args st t e r st' hr

/-- `instListAccW`: the bulk walk on the reversed accumulator. -/
theorem instListAccW_decl {u : MemoPolicy} {st st' : Store} {acc : List Handle} {e r : Handle}
    (hr : instListAccWF2 u st e acc = some (r, st')) : ExtTop st st' := by
  unfold instListAccWF2 at hr
  exact instRevW_decl hr

/-- `piResidualAccW`: ∀ binders peeled, the accumulator flushed by `instListAccW`. -/
theorem piResidualAccW_decl (u : MemoPolicy) : ∀ (as acc : List Handle) (st : Store) (e : Handle)
    (r : Option Handle) (st' : Store), piResidualAccWF2 u st acc e as = some (r, st') →
    ExtTop st st' := by
  intro as
  induction as with
  | nil =>
    intro acc st e r st' hr
    unfold piResidualAccWF2 at hr
    cases h1 : instListAccWF2 u st e acc with
    | none => rw [h1] at hr; cases hr
    | some q =>
      obtain ⟨r', st1⟩ := q
      rw [h1] at hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨-, rfl⟩ := hr
      exact instListAccW_decl h1
  | cons a as ih =>
    have base : ∀ (st : Store) (e : Handle) (r : Option Handle) (st' : Store),
        piResidualAccWF2 u st [] e (a :: as) = some (r, st') → ExtTop st st' := by
      intro st e r st' hr
      unfold piResidualAccWF2 at hr
      split at hr
      · cases hr
      · exact ih (a :: []) st _ r st' hr
      · simp only [Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨-, rfl⟩ := hr
        exact ExtTop.refl _
      · simp only [Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨-, rfl⟩ := hr
        exact ExtTop.refl _
    intro acc
    induction acc with
    | nil => exact base
    | cons hd tl _ =>
      intro st e r st' hr
      unfold piResidualAccWF2 at hr
      split at hr
      · cases hr
      · exact ih (a :: hd :: tl) st _ r st' hr
      · cases h1 : instListAccWF2 u st e (hd :: tl) with
        | none => simp only [h1] at hr; cases hr
        | some q =>
          obtain ⟨e', st1⟩ := q
          simp only [h1] at hr
          exact (instListAccW_decl h1).trans' (base st1 e' r st' hr)
      · simp only [Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨-, rfl⟩ := hr
        exact ExtTop.refl _

/-- `piResidualW`. -/
theorem piResidualW_decl {u : MemoPolicy} {st st' : Store} {e : Handle} {args : List Handle}
    {r : Option Handle} (hr : piResidualWF2 u st e args = some (r, st')) : ExtTop st st' := by
  unfold piResidualWF2 at hr
  exact piResidualAccW_decl u args [] st e r st' hr

theorem kExtKeep_askRangeH (t : Handle) (args : Array Handle) (s i : Nat) : KExtKeep (askRangeHF2 t args s i) :=
  kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => kExtKeep_asksIf (kExtKeep_Red_instRevRange _ _ _ _ _))

theorem kExtKeep_askBetaH (e t : Handle) (args : Array Handle) (s i : Nat) : KExtKeep (askBetaHF2 e t args s i) :=
  kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => kExtKeep_asksIf (kExtKeep_Red_instRevRange _ _ _ _ _))

/-- `betaPeelH`: the λ binders peeled, then one bulk substitution from the spine. -/
theorem kExtKeep_betaPeelF (e : Handle) (args : Array Handle) :
    ∀ (n i s : Nat) (t : Handle), args.size - i ≤ n → KExtKeep (betaPeelHF2 e t s args i) := by
  intro n
  induction n with
  | zero =>
    intro i s t hn
    unfold betaPeelHF2
    split
    · rename_i hi; exact absurd hi (by lia)
    · exact kExtKeep_bind (kExtKeep_askBetaH _ _ _ _ _) (fun _ => kExtKeep_pure _)
  | succ n ih =>
    intro i s t hn
    unfold betaPeelHF2
    split
    · rename_i hi
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view t)) (fun v => ?_)
      split
      · exact ih (i + 1) s _ (by lia)
      · refine kExtKeep_bind (kExtKeep_askBetaH _ _ _ _ _) (fun _ => ?_)
        exact kExtKeep_bind (kExtKeep_Red_mkAppRange _ _ _ _) (fun _ => kExtKeep_pure _)
    · exact kExtKeep_bind (kExtKeep_askBetaH _ _ _ _ _) (fun _ => kExtKeep_pure _)

theorem kExtKeep_betaPeelH (e t : Handle) (s : Nat) (args : Array Handle) (i : Nat) :
    KExtKeep (betaPeelHF2 e t s args i) :=
  kExtKeep_betaPeelF e args (args.size - i) i s t (Nat.le_refl _)

/-- `reduceProjCoreH`: the field of a constructor application, with the projection certificate. -/
theorem kExtKeep_reduceProjCoreH (fe : EnvV) (sn : Handle) (i : Nat) (c : Handle) :
    KExtKeep (reduceProjCoreHF2 fe sn i c) := by
  unfold reduceProjCoreHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view c)) (fun v => ?_)
  split
  · exact kExtKeep_Red_litProjH _ _ _ _
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_findProj fe sn i)) (fun en => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appFn c)) (fun hd => ?_)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view hd)) (fun hv => ?_)
      split
      · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appArgs c)) (fun as => ?_)
        refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_lsLen _)) (fun nus => ?_)
        split
        · split
          · refine kExtKeep_bind (kExtKeep_pure _) (fun _ => ?_)
            refine kExtKeep_bind (kExtKeep_projCertH fe _ as) (fun _ => ?_)
            split
            · exact kExtKeep_pure _
            · exact kExtKeep_pure _
          · refine kExtKeep_bind (kExtKeep_Red_mkE _) (fun _ => ?_)
            refine kExtKeep_bind (kExtKeep_projCertH fe _ as) (fun _ => ?_)
            split
            · exact kExtKeep_pure _
            · exact kExtKeep_pure _
        · exact kExtKeep_pure _
      · exact kExtKeep_pure _
    · exact kExtKeep_pure _

end ConLecheX86.F2.Prove.F11.ExtKeep.M3a
