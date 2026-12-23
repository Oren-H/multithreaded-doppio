import ConLecheX86.Prove.F11.KnotKeepInfer
import ConLecheX86.Prove.F11.DgenDeclKeepB
import ConLecheX86.M3a.WhnfCore

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.KnotKeepM3c
open ConLecheX86.Prove.F11.KnotKeepInfer

namespace ConLecheX86.Prove.F11.KnotKeepM3a

theorem kDeclKeep_of_dkp {α : Type} {c : RM α}
    (h : DgenDeclKeepB.DKP RState.store c) : KDeclKeep c :=
  fun s s' a hr => h s a s' hr

/-- M3k's level simplification (`simplifyLH`). -/
theorem kDeclKeep_simplifyLH (u : Handle) : KDeclKeep (simplifyLH u) :=
  kDeclKeep_of_dkp (DgenDeclKeepB.simplifyLH_dk u)

/-- M3k's level comparison (`leqCoreLH`). -/
theorem kDeclKeep_leqCoreLH (n : Nat) (l r : Handle) (d : Int) : KDeclKeep (leqCoreLH n l r d) :=
  kDeclKeep_of_dkp (DgenDeclKeepB.leq_dk n l r d)

/-- M3k's level equivalence (`isEquivLH`). -/
theorem kDeclKeep_isEquivLH (u v : Handle) : KDeclKeep (isEquivLH u v) :=
  kDeclKeep_of_dkp (DgenDeclKeepB.isEquivLH_dk u v)

/-- M3k's level substitution (`substSimpLH`). -/
theorem kDeclKeep_substSimpLH (p z u : Handle) : KDeclKeep (substSimpLH p z u) :=
  kDeclKeep_of_dkp (DgenDeclKeepB.substSimpLH_dk p z u)

theorem kDeclKeep_foldrM {α β : Type} {f : α → β → RM β} (hf : ∀ a b, KDeclKeep (f a b)) :
    ∀ (l : List α) (b : β), KDeclKeep (l.foldrM f b) := by
  intro l
  induction l with
  | nil => intro b; simpa [List.foldrM] using kDeclKeep_pure b
  | cons a as ih =>
    intro b
    simp only [List.foldrM_cons]
    exact kDeclKeep_bind (ih b) (fun x => hf a x)

theorem internName_decl : ∀ (n : ConLeche.Name) (st : Store) (h : Handle) (st' : Store),
    Red.internName st n = some (h, st') → DeclFlags st st' := by
  intro n
  induction n with
  | anonymous => intro st h st' hr; exact intern_flags hr
  | str p s ih =>
    intro st h st' hr
    unfold Red.internName at hr
    obtain ⟨⟨hp, st1⟩, h1, hr1⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨⟨hs, st2⟩, h2, hr2⟩ := Option.bind_eq_some_iff.mp hr1
    exact ((ih st hp st1 h1).trans' (intern_flags h2)).trans' (intern_flags hr2)
  | num p k ih =>
    intro st h st' hr
    unfold Red.internName at hr
    obtain ⟨⟨hp, st1⟩, h1, hr1⟩ := Option.bind_eq_some_iff.mp hr
    exact (ih st hp st1 h1).trans' (intern_flags hr1)

/-- `Red.nameH`: the handle of a con-leche name. -/
theorem kDeclKeep_Red_nameH (n : ConLeche.Name) : KDeclKeep (Red.nameH n) := by
  unfold Red.nameH
  exact kDeclKeep_runW (fun st h st' hr => internName_decl n st h st' hr)

/-- `Red.findName`: intern the name, then read the environment view. -/
theorem kDeclKeep_Red_findName (fe : EnvV) (n : ConLeche.Name) :
    KDeclKeep (Red.findName fe n) := by
  unfold Red.findName
  exact kDeclKeep_bind (kDeclKeep_Red_nameH n)
    (fun _ => kDeclKeep_of_stateSame (kStateSame_Red_findC fe _))

/-- `Red.findTable`: a pure read of the environment view. -/
theorem kStateSame_Red_findTable (fe : EnvV) (T : Handle) :
    KStateSame (Red.findTable fe T) := by
  unfold Red.findTable
  exact kStateSame_bind kStateSame_get (fun _ => kStateSame_pure _)

/-- `Red.natLitH`: three lookups, each interning its name. -/
theorem kDeclKeep_Red_natLitH (fe : EnvV) : KDeclKeep (Red.natLitH fe) := by
  unfold Red.natLitH
  refine kDeclKeep_bind (kDeclKeep_Red_findName fe _) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_Red_findName fe _) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_Red_findName fe _) (fun _ => ?_)
  exact kDeclKeep_pure _

/-- `Red.strLitH`: a read. -/
theorem kDeclKeep_Red_strLitH (fe : EnvV) : KDeclKeep (Red.strLitH fe) :=
  kDeclKeep_of_stateSame (kStateSame_Red_strLitH fe)

/-- `Red.byteLitH`: a read. -/
theorem kDeclKeep_Red_byteLitH (fe : EnvV) : KDeclKeep (Red.byteLitH fe) :=
  kDeclKeep_of_stateSame (kStateSame_Red_byteLitH fe)

/-! ## The spine reads and the application builders -/

/-- `Red.appArgsArr`: the list read, turned into an array. -/
theorem kStateSame_Red_appArgsArr (h : Handle) : KStateSame (Red.appArgsArr h) := by
  unfold Red.appArgsArr
  exact kStateSame_bind (kStateSame_Red_appArgs h) (fun _ => kStateSame_pure _)

/-- `Red.isStuckHead`: a read and a test on the node. -/
theorem kStateSame_Red_isStuckHead (h : Handle) : KStateSame (Red.isStuckHead h) := by
  unfold Red.isStuckHead
  exact kStateSame_bind (kStateSame_Red_view h) (fun _ => kStateSame_pure _)

/-- `Red.strOf`: a read. -/
theorem kStateSame_Red_strOf (sh : Handle) : KStateSame (Red.strOf sh) :=
  kStateSame_readS _

/-- `Red.mkAppRange`: one `mkApp` per argument of the range (on the range's own measure). -/
theorem kDeclKeep_Red_mkAppRangeF (args : Array Handle) :
    ∀ (n i j : Nat) (f : Handle), j - i ≤ n → KDeclKeep (Red.mkAppRange f args i j) := by
  intro n
  induction n with
  | zero =>
    intro i j f hn
    unfold Red.mkAppRange
    split
    · rename_i h; exact absurd h.1 (by omega)
    · exact kDeclKeep_pure _
  | succ n ih =>
    intro i j f hn
    unfold Red.mkAppRange
    split
    · rename_i h
      exact kDeclKeep_bind (kDeclKeep_Red_mkApp _ _) (fun _ => ih (i + 1) j _ (by omega))
    · exact kDeclKeep_pure _

theorem kDeclKeep_Red_mkAppRange (f : Handle) (args : Array Handle) (i j : Nat) :
    KDeclKeep (Red.mkAppRange f args i j) :=
  kDeclKeep_Red_mkAppRangeF args (j - i) i j f (Nat.le_refl _)

/-! ## Literals to constructors -/

/-- `Red.const0 n` = `Expr.const n []`. -/
theorem kDeclKeep_Red_const0 (n : ConLeche.Name) : KDeclKeep (Red.const0 n) := by
  unfold Red.const0
  refine kDeclKeep_bind (kDeclKeep_Red_nameH n) (fun _ => ?_)
  exact kDeclKeep_bind kDeclKeep_Red_lsNil (fun _ => kDeclKeep_Red_mkE _)

/-- `Red.constZ n` = `Expr.const n [zero]`. -/
theorem kDeclKeep_Red_constZ (n : ConLeche.Name) : KDeclKeep (Red.constZ n) := by
  unfold Red.constZ
  refine kDeclKeep_bind (kDeclKeep_runW (fun st h st' hr => intern_flags hr)) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_Red_nameH n) (fun _ => ?_)
  exact kDeclKeep_bind (kDeclKeep_Red_mkLs _) (fun _ => kDeclKeep_Red_mkE _)

/-- `Red.natLitToCtor`: `Nat.zero`, or `Nat.succ` applied to the literal below. -/
theorem kDeclKeep_Red_natLitToCtor (n : Nat) : KDeclKeep (Red.natLitToCtor n) := by
  unfold Red.natLitToCtor
  split
  · exact kDeclKeep_Red_const0 _
  · refine kDeclKeep_bind (kDeclKeep_Red_const0 _) (fun _ => ?_)
    exact kDeclKeep_bind (kDeclKeep_Red_mkE _) (fun _ => kDeclKeep_Red_mkApp _ _)

/-- `Red.strLitToCtor`: the character list built from the back. -/
theorem kDeclKeep_Red_strLitToCtor (s : String) : KDeclKeep (Red.strLitToCtor s) := by
  unfold Red.strLitToCtor
  refine kDeclKeep_bind (kDeclKeep_Red_constZ _) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_Red_const0 _) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_Red_const0 _) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_Red_constZ _) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_Red_mkApp _ _) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_Red_mkApp _ _) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_foldrM ?_ _ _) (fun _ => ?_)
  · intro c e
    refine kDeclKeep_bind (kDeclKeep_Red_mkE _) (fun _ => ?_)
    refine kDeclKeep_bind (kDeclKeep_Red_mkApp _ _) (fun _ => ?_)
    exact kDeclKeep_bind (kDeclKeep_Red_mkApp _ _) (fun _ => kDeclKeep_Red_mkApp _ _)
  · exact kDeclKeep_bind (kDeclKeep_Red_const0 _) (fun _ => kDeclKeep_Red_mkApp _ _)

/-- `Red.byteLitDataH`: the byte list built from the back. -/
theorem kDeclKeep_Red_byteLitDataH (b : ByteArray) : KDeclKeep (Red.byteLitDataH b) := by
  unfold Red.byteLitDataH
  refine kDeclKeep_bind (kDeclKeep_Red_constZ _) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_Red_const0 _) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_Red_constZ _) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_Red_const0 _) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_Red_constZ _) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_Red_mkApp _ _) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_Red_mkApp _ _) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_Red_mkApp _ _) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_foldrM ?_ _ _) (fun _ => kDeclKeep_Red_mkApp _ _)
  intro c e
  refine kDeclKeep_bind (kDeclKeep_Red_mkE _) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_Red_mkApp _ _) (fun _ => ?_)
  exact kDeclKeep_bind (kDeclKeep_Red_mkApp _ _) (fun _ => kDeclKeep_Red_mkApp _ _)

/-- `Red.litProjH`: a literal's projection. -/
theorem kDeclKeep_Red_litProjH (fe : EnvV) (sn : Handle) (i w : Nat) : KDeclKeep (Red.litProjH fe sn i w) := by
  unfold Red.litProjH
  repeat' (first
    | with_reducible exact kDeclKeep_pure _
    | with_reducible exact kDeclKeep_throw _
    | with_reducible exact kDeclKeep_of_stateSame kStateSame_get
    | with_reducible exact kDeclKeep_Red_strLitH _
    | with_reducible exact kDeclKeep_Red_byteLitH _
    | with_reducible exact kDeclKeep_of_stateSame (kStateSame_Red_bytesOf _)
    | with_reducible exact kDeclKeep_Red_byteLitDataH _
    | with_reducible exact kDeclKeep_Red_mkE _
    | with_reducible refine kDeclKeep_bind ?_ (fun _ => ?_)
    | split)

/-- `Red.ofListTyH`, `Red.charOfNatTyH`, `Red.sortOneH`: the three expected types. -/
theorem kDeclKeep_Red_ofListTyH : KDeclKeep Red.ofListTyH := by
  unfold Red.ofListTyH
  refine kDeclKeep_bind (kDeclKeep_Red_constZ _) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_Red_const0 _) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_Red_mkApp _ _) (fun _ => ?_)
  exact kDeclKeep_bind (kDeclKeep_Red_const0 _) (fun _ => kDeclKeep_Red_mkE _)

theorem kDeclKeep_Red_charOfNatTyH : KDeclKeep Red.charOfNatTyH := by
  unfold Red.charOfNatTyH
  refine kDeclKeep_bind (kDeclKeep_Red_const0 _) (fun _ => ?_)
  exact kDeclKeep_bind (kDeclKeep_Red_const0 _) (fun _ => kDeclKeep_Red_mkE _)

theorem kDeclKeep_Red_sortOneH : KDeclKeep Red.sortOneH := by
  unfold Red.sortOneH
  refine kDeclKeep_bind (kDeclKeep_runW (fun st h st' hr => intern_flags hr)) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_runW (fun st h st' hr => intern_flags hr)) (fun _ => ?_)
  exact kDeclKeep_Red_mkE _

/-- `Red.ofListOnH`: the guard of the old string-literal rule. -/
theorem kDeclKeep_Red_ofListOnH (fe : EnvV) : KDeclKeep (Red.ofListOnH fe) := by
  unfold Red.ofListOnH
  repeat' (first
    | with_reducible exact kDeclKeep_pure _
    | with_reducible exact kDeclKeep_of_stateSame kStateSame_get
    | with_reducible exact kDeclKeep_Red_ofListTyH
    | with_reducible exact kDeclKeep_Red_charOfNatTyH
    | with_reducible exact kDeclKeep_Red_sortOneH
    | with_reducible refine kDeclKeep_bind ?_ (fun _ => ?_)
    | split)

/-- `Red.strOfListExpandH`: the old string-literal rule. -/
theorem kDeclKeep_Red_strOfListExpandH (fe : EnvV) (a b : Handle) : KDeclKeep (Red.strOfListExpandH fe a b) := by
  unfold Red.strOfListExpandH
  repeat' (first
    | with_reducible exact kDeclKeep_pure _
    | with_reducible exact kDeclKeep_of_stateSame (kStateSame_Red_view _)
    | with_reducible exact kDeclKeep_of_stateSame (kStateSame_Red_lsLen _)
    | with_reducible exact kDeclKeep_of_stateSame (kStateSame_Red_strOf _)
    | with_reducible exact kDeclKeep_Red_ofListOnH _
    | with_reducible exact kDeclKeep_Red_strLitToCtor _
    | with_reducible refine kDeclKeep_bind ?_ (fun _ => ?_)
    | split)

/-- `instSpineChainW`: one `inst1W` per argument. -/
theorem instSpineChainW_decl : ∀ (as : List Handle) (st : Store) (t : Nat) (e r : Handle)
    (st' : Store), instSpineChainW st as t e = some (r, st') → DeclFlags st st' := by
  intro as
  induction as with
  | nil =>
    intro st t e r st' hr
    unfold instSpineChainW at hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, rfl⟩ := hr
    exact DeclFlags.refl' _
  | cons a as ih =>
    intro st t e r st' hr
    unfold instSpineChainW at hr
    cases h1 : inst1W st e a t with
    | none => rw [h1] at hr; cases hr
    | some q =>
      obtain ⟨e', st1⟩ := q
      rw [h1] at hr
      exact (inst1W_decl h1).trans' (ih st1 (t - 1) e' r st' hr)

/-- `instSpineW`: the bulk walk where the spine is full, the chain otherwise. -/
theorem instSpineW_decl {u : MemoPolicy} {st st' : Store} {args : List Handle} {t : Nat}
    {e r : Handle} (hr : instSpineW u st args t e = some (r, st')) : DeclFlags st st' := by
  unfold instSpineW at hr
  split at hr
  · exact instRevW_decl hr
  · exact instSpineChainW_decl args st t e r st' hr

/-- `instListAccW`: the bulk walk on the reversed accumulator. -/
theorem instListAccW_decl {u : MemoPolicy} {st st' : Store} {acc : List Handle} {e r : Handle}
    (hr : instListAccW u st e acc = some (r, st')) : DeclFlags st st' := by
  unfold instListAccW at hr
  exact instRevW_decl hr

/-- `piResidualAccW`: ∀ binders peeled, the accumulator flushed by `instListAccW`. -/
theorem piResidualAccW_decl (u : MemoPolicy) : ∀ (as acc : List Handle) (st : Store) (e : Handle)
    (r : Option Handle) (st' : Store), piResidualAccW u st acc e as = some (r, st') →
    DeclFlags st st' := by
  intro as
  induction as with
  | nil =>
    intro acc st e r st' hr
    unfold piResidualAccW at hr
    cases h1 : instListAccW u st e acc with
    | none => rw [h1] at hr; cases hr
    | some q =>
      obtain ⟨r', st1⟩ := q
      rw [h1] at hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨-, rfl⟩ := hr
      exact instListAccW_decl h1
  | cons a as ih =>
    have base : ∀ (st : Store) (e : Handle) (r : Option Handle) (st' : Store),
        piResidualAccW u st [] e (a :: as) = some (r, st') → DeclFlags st st' := by
      intro st e r st' hr
      unfold piResidualAccW at hr
      split at hr
      · cases hr
      · exact ih (a :: []) st _ r st' hr
      · simp only [Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨-, rfl⟩ := hr
        exact DeclFlags.refl' _
      · simp only [Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨-, rfl⟩ := hr
        exact DeclFlags.refl' _
    intro acc
    induction acc with
    | nil => exact base
    | cons hd tl _ =>
      intro st e r st' hr
      unfold piResidualAccW at hr
      split at hr
      · cases hr
      · exact ih (a :: hd :: tl) st _ r st' hr
      · cases h1 : instListAccW u st e (hd :: tl) with
        | none => simp only [h1] at hr; cases hr
        | some q =>
          obtain ⟨e', st1⟩ := q
          simp only [h1] at hr
          exact (instListAccW_decl h1).trans' (base st1 e' r st' hr)
      · simp only [Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨-, rfl⟩ := hr
        exact DeclFlags.refl' _

/-- `piResidualW`. -/
theorem piResidualW_decl {u : MemoPolicy} {st st' : Store} {e : Handle} {args : List Handle}
    {r : Option Handle} (hr : piResidualW u st e args = some (r, st')) : DeclFlags st st' := by
  unfold piResidualW at hr
  exact piResidualAccW_decl u args [] st e r st' hr

/-- `projCertH`: the constructor's stored type peeled, a pure read. -/
theorem kDeclKeep_projCertH (fe : EnvV) (c : Handle) (args : List Handle) :
    KDeclKeep (projCertH fe c args) := by
  unfold projCertH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_findC fe c)) (fun ci => ?_)
  split
  · exact kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => kDeclKeep_pure _)
  · exact kDeclKeep_pure _

/-- `betaPeelH`: the λ binders peeled, then one bulk substitution from the spine. -/
theorem kDeclKeep_betaPeelF (args : Array Handle) :
    ∀ (n i s : Nat) (t : Handle), args.size - i ≤ n → KDeclKeep (betaPeelH t s args i) := by
  intro n
  induction n with
  | zero =>
    intro i s t hn
    unfold betaPeelH
    split
    · rename_i hi; exact absurd hi (by omega)
    · exact kDeclKeep_bind (kDeclKeep_Red_instRevRange _ _ _ _ _) (fun _ => kDeclKeep_pure _)
  | succ n ih =>
    intro i s t hn
    unfold betaPeelH
    split
    · rename_i hi
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_view t)) (fun v => ?_)
      split
      · exact ih (i + 1) s _ (by omega)
      · refine kDeclKeep_bind (kDeclKeep_Red_instRevRange _ _ _ _ _) (fun _ => ?_)
        exact kDeclKeep_bind (kDeclKeep_Red_mkAppRange _ _ _ _) (fun _ => kDeclKeep_pure _)
    · exact kDeclKeep_bind (kDeclKeep_Red_instRevRange _ _ _ _ _) (fun _ => kDeclKeep_pure _)

theorem kDeclKeep_betaPeelH (t : Handle) (s : Nat) (args : Array Handle) (i : Nat) :
    KDeclKeep (betaPeelH t s args i) :=
  kDeclKeep_betaPeelF args (args.size - i) i s t (Nat.le_refl _)

/-- `reduceProjCoreH`: the field of a constructor application, with the projection certificate. -/
theorem kDeclKeep_reduceProjCoreH (fe : EnvV) (sn : Handle) (i : Nat) (c : Handle) :
    KDeclKeep (reduceProjCoreH fe sn i c) := by
  unfold reduceProjCoreH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_view c)) (fun v => ?_)
  split
  · exact kDeclKeep_Red_litProjH _ _ _ _
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_findProj fe sn i)) (fun en => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appFn c)) (fun hd => ?_)
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_view hd)) (fun hv => ?_)
      split
      · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appArgs c)) (fun as => ?_)
        refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_lsLen _)) (fun nus => ?_)
        split
        · split
          · refine kDeclKeep_bind (kDeclKeep_pure _) (fun _ => ?_)
            refine kDeclKeep_bind (kDeclKeep_projCertH fe _ as) (fun _ => ?_)
            split
            · exact kDeclKeep_pure _
            · exact kDeclKeep_pure _
          · refine kDeclKeep_bind (kDeclKeep_Red_mkE _) (fun _ => ?_)
            refine kDeclKeep_bind (kDeclKeep_projCertH fe _ as) (fun _ => ?_)
            split
            · exact kDeclKeep_pure _
            · exact kDeclKeep_pure _
        · exact kDeclKeep_pure _
      · exact kDeclKeep_pure _
    · exact kDeclKeep_pure _

end ConLecheX86.Prove.F11.KnotKeepM3a
