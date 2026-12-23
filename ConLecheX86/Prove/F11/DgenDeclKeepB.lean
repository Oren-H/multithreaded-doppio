import ConLecheX86.M4b.GenRec
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.Prove.F11.DgenDeclKeepA
import ConLecheX86.Prove.F11.G4.P3Spec

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.DeclKeepA (KeepsFlags)

namespace ConLecheX86.Prove.F11.DgenDeclKeepB

/-! ## The predicate and its closure -/

/-- **A run of `m` keeps the declaration words** of the store `st` reads off the state. -/
def DKP {σ α : Type} (st : σ → Store) (m : StateT σ (Except Exit) α) : Prop :=
  ∀ s v s', m s = .ok (v, s') → DeclFlags (st s) (st s')

section Closure

variable {σ : Type} {st : σ → Store}

theorem dkb_bind_ok {α β : Type} {x : StateT σ (Except Exit) α} {f : α → StateT σ (Except Exit) β} {s s' : σ}
    {r : β} (h : (x >>= f) s = .ok (r, s')) : ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (r, s') := by
  simp only [bind, StateT.bind] at h
  cases hx : x s with
  | error e => rw [hx] at h; cases h
  | ok p => rw [hx] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem DKP_pure {α : Type} (a : α) : DKP st (pure a : StateT σ (Except Exit) α) := by
  intro s v s' h
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  rfl

theorem DKP_bind {α β : Type} {x : StateT σ (Except Exit) α} {f : α → StateT σ (Except Exit) β}
    (hx : DKP st x) (hf : ∀ a, DKP st (f a)) : DKP st (x >>= f) := by
  intro s v s' h
  obtain ⟨a, s₁, h1, h2⟩ := dkb_bind_ok h
  exact (hf a _ _ _ h2).trans (hx _ _ _ h1)

theorem DKP_throw {α : Type} (e : Exit) : DKP st (throw e : StateT σ (Except Exit) α) := by
  intro s v s' h
  cases h

theorem DKP_get : DKP st (get : StateT σ (Except Exit) σ) := by
  intro s v s' h
  simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  rfl

theorem DKP_modify {f : σ → σ} (hf : ∀ s, DeclFlags (st s) (st (f s))) :
    DKP st (modify f : StateT σ (Except Exit) PUnit) := by
  intro s v s' h
  simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure,
    Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact hf s

end Closure

/-- **The closure tactic**: `pure`, `bind`, `throw`, `get`, `fail`, the case splits and `let`s, then the leaf lemmas
given in the list (tried by `exact`). -/
local syntax "dkb" ("[" term,* "]")? : tactic
local macro_rules
  | `(tactic| dkb) => `(tactic| dkb [])
  | `(tactic| dkb [$ts,*]) => do
    let mut alt ← `(Lean.Parser.Tactic.tacticSeq| fail "dkb: no rule")
    for t in ts.getElems.reverse do
      alt ← `(Lean.Parser.Tactic.tacticSeq| first | exact $t | $alt)
    `(tactic| repeat' (first
      | with_reducible exact DKP_pure _
      | with_reducible exact DKP_throw _
      | with_reducible exact DKP_get
      | with_reducible refine DKP_bind ?_ (fun _ => ?_)
      | dsimp only
      | split
      | $alt))

/-! ## The store: an intern keeps `decl` -/

theorem sintern_decl {st st' : Store} {v : Node} {h : Handle} (hi : st.intern v = some (h, st')) :
    DeclFlags st st' := intern_flags hi

/-- M3a's `Level.subst` on handles only interns. -/
theorem substLW_decl {ks us : List Handle} :
    ∀ (h : Handle) (st : Store) (r : Handle) (st1 : Store), substLW st ks us h = some (r, st1) →
      DeclFlags st st1 := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro st r st1 hrun
  rw [substLW.eq_def] at hrun
  split at hrun
  · simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨-, rfl⟩ := hrun
    rfl
  · split at hrun
    · cases hrun
    · simp only [Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨-, rfl⟩ := hrun
      rfl
    · split at hrun
      · split at hrun
        · cases hrun
        · rename_i hu _ u' st2 h2
          exact (sintern_decl hrun).trans (ih _ hu _ _ _ h2)
      · cases hrun
    · split at hrun
      · split at hrun
        · split at hrun
          · cases hrun
          · rename_i hu hv _ u' st2 h2
            split at hrun
            · cases hrun
            · rename_i v' st3 h3
              exact ((sintern_decl hrun).trans (ih _ hv _ _ _ h3)).trans (ih _ hu _ _ _ h2)
        · cases hrun
      · cases hrun
    · split at hrun
      · split at hrun
        · split at hrun
          · cases hrun
          · rename_i hu hv _ u' st2 h2
            split at hrun
            · cases hrun
            · rename_i v' st3 h3
              exact ((sintern_decl hrun).trans (ih _ hv _ _ _ h3)).trans (ih _ hu _ _ _ h2)
        · cases hrun
      · cases hrun
    · simp only [Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨-, rfl⟩ := hrun
      rfl

/-! ## M3k's level functions (`RM`, the state's own store) -/

section Lvl

local notation "DKR" => DKP (σ := RState) RState.store

theorem internLH_dk (v : NodeL) : DKR (internLH v) := by
  intro s r s' h
  unfold internLH at h
  cases hi : s.store.intern (.l v) with
  | none =>
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hi, throw, throwThe,
      MonadExceptOf.throw, Except.bind, pure, Except.pure] at h
    cases h
  | some p =>
    obtain ⟨a, st'⟩ := p
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hi, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure, Except.pure, Except.bind] at h
    cases h
    exact sintern_decl hi

theorem modify_lsimp_dk (f : RState → Memo Handle Handle) :
    DKR (modify fun s => { s with lsimp := f s } : RM PUnit) := DKP_modify (fun _ => rfl)

theorem modify_eqv_dk (k : Handle × Handle) (b : Bool) :
    DKR (modify fun s => s.putEqv k b : RM PUnit) := DKP_modify (fun _ => rfl)

theorem combiningLH_dk : ∀ (la : ConLeche.Level) (a b : Handle), DKR (combiningLH la a b) := by
  intro la
  induction la with
  | succ la' ih =>
    intro a b
    rw [combiningLH]
    dkb [ih _ _, internLH_dk _]
  | _ =>
    intro a b
    rw [combiningLH]
    dkb [internLH_dk _]

theorem simp_dk : ∀ (l : ConLeche.Level) (u : Handle), DKR (simpWalkLH l u) ∧ DKR (simpCallLH l u) := by
  intro l
  induction l with
  | zero =>
    intro u
    have hw : DKR (simpWalkLH (.zero) u) := by
      rw [simpWalkLH.eq_def]
      refine DKP_bind DKP_get (fun s => ?_)
      cases s.store.viewL? u with
      | none => dkb
      | some x => cases x <;> dkb [internLH_dk _]
    refine ⟨hw, ?_⟩
    rw [simpCallLH.eq_def]
    dkb [hw, modify_lsimp_dk _]
  | param n =>
    intro u
    have hw : DKR (simpWalkLH (.param n) u) := by
      rw [simpWalkLH.eq_def]
      refine DKP_bind DKP_get (fun s => ?_)
      cases s.store.viewL? u with
      | none => dkb
      | some x => cases x <;> dkb [internLH_dk _]
    refine ⟨hw, ?_⟩
    rw [simpCallLH.eq_def]
    dkb [hw, modify_lsimp_dk _]
  | succ l' ih =>
    intro u
    have hw : DKR (simpWalkLH (.succ l') u) := by
      rw [simpWalkLH.eq_def]
      refine DKP_bind DKP_get (fun s => ?_)
      cases s.store.viewL? u with
      | none => dkb
      | some x => cases x <;> dkb [(ih _).1, internLH_dk _]
    refine ⟨hw, ?_⟩
    rw [simpCallLH.eq_def]
    dkb [hw, modify_lsimp_dk _]
  | max la lb iha ihb =>
    intro u
    have hw : DKR (simpWalkLH (.max la lb) u) := by
      rw [simpWalkLH.eq_def]
      refine DKP_bind DKP_get (fun s => ?_)
      cases s.store.viewL? u with
      | none => dkb
      | some x => cases x <;> dkb [(iha _).2, (ihb _).2, combiningLH_dk _ _ _]
    refine ⟨hw, ?_⟩
    rw [simpCallLH.eq_def]
    dkb [hw, modify_lsimp_dk _]
  | imax la lb iha ihb =>
    intro u
    have hw : DKR (simpWalkLH (.imax la lb) u) := by
      rw [simpWalkLH.eq_def]
      refine DKP_bind DKP_get (fun s => ?_)
      cases s.store.viewL? u with
      | none => dkb
      | some x => cases x <;> dkb [(iha _).2, (ihb _).2, combiningLH_dk _ _ _, internLH_dk _]
    refine ⟨hw, ?_⟩
    rw [simpCallLH.eq_def]
    dkb [hw, modify_lsimp_dk _]

theorem simplifyLH_dk (u : Handle) : DKR (simplifyLH u) := by
  unfold simplifyLH
  dkb [(simp_dk _ _).2]

theorem substSimpLH_dk (p z u : Handle) : DKR (substSimpLH p z u) := by
  intro s r s' h
  unfold substSimpLH at h
  cases hi : substLW s.store [p] [z] u with
  | none =>
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hi, throw, throwThe,
      MonadExceptOf.throw, Except.bind, pure, Except.pure] at h
    cases h
  | some q =>
    obtain ⟨a, st'⟩ := q
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hi, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure, Except.bind] at h
    exact (simplifyLH_dk _ _ _ _ h).trans (substLW_decl _ _ _ _ hi)

theorem leq_dk : ∀ (n : Nat), (∀ l r d, DKR (leqCoreLH n l r d)) := by
  intro n
  induction n with
  | zero =>
    intro l r d
    rw [leqCoreLH.eq_def]
    dkb
  | succ n ih =>
    have hb : ∀ q p l r d, DKR (byCasesLH n q p l r d) := by
      intro q p l r d
      rw [byCasesLH.eq_def]
      dkb [internLH_dk _, substSimpLH_dk _ _ _, ih _ _ _]
    have hi : ∀ l r vl vr d, DKR (imaxRulesLH n l r vl vr d) := by
      intro l r vl vr d
      rw [imaxRulesLH.eq_def]
      dkb [hb _ _ _ _ _, internLH_dk _, simplifyLH_dk _, ih _ _ _]
    have hr : ∀ l r vl vr d, DKR (restLH n l r vl vr d) := by
      intro l r vl vr d
      rw [restLH.eq_def]
      dkb [ih _ _ _, hi _ _ _ _ _]
    intro l r d
    rw [leqCoreLH.eq_def]
    dkb [hr _ _ _ _ _]

theorem leqSplit_dk : ∀ (n : Nat) (l r : Handle), DKR (leqSplitLH n l r) := by
  intro n
  induction n with
  | zero =>
    intro l r
    rw [leqSplitLH.eq_def]
    dkb [leq_dk _ _ _ _]
  | succ n ih =>
    intro l r
    rw [leqSplitLH.eq_def]
    dkb [leq_dk _ _ _ _, internLH_dk _, substSimpLH_dk _ _ _, ih _ _]

theorem isEquivLH_dk (u v : Handle) : DKR (isEquivLH u v) := by
  unfold isEquivLH
  dkb [simplifyLH_dk _, leqSplit_dk _ _ _, modify_eqv_dk _ _]

end Lvl

/-! ## M4b's functions on the path of `classesNfs`, at any `IndCtx` whose slots keep `decl` -/

section Gen

variable {σ : Type} [IndCtx σ]

/-- The state's `setStore` puts the store it is given (so its `decl`). -/
def SetLaw (σ : Type) [IndCtx σ] : Prop :=
  ∀ (s : σ) (st : Store), DeclFlags st (IndCtx.store (IndCtx.setStore s st))

/-- **What `classesNfs` needs of the context**: `setStore` as `SetLaw`, and the three slots it reaches (the core's
`infer` and `defeq`, the level comparison `isEquivL`) keep `decl`. -/
structure Law (σ : Type) [IndCtx σ] : Prop where
  set : SetLaw σ
  infer : ∀ fe d e, DKP IndCtx.store (IndCtx.infer (σ := σ) fe d e)
  defeq : ∀ fe d a b, DKP IndCtx.store (IndCtx.defeq (σ := σ) fe d a b)
  isEquivL : ∀ u v, DKP IndCtx.store (IndCtx.isEquivL (σ := σ) u v)

local notation "DKI" => DKP (σ := σ) IndCtx.store

theorem fail_dk {α : Type} (e : CheckError) : DKI (fail e : AM σ α) := DKP_throw _

theorem failDanglingE_dk {α : Type} : DKI (failDanglingE : AM σ α) := DKP_throw _

theorem failDanglingLs_dk {α : Type} : DKI (failDanglingLs : AM σ α) := DKP_throw _

theorem getStore_dk : DKI (getStore : AM σ Store) := by
  unfold getStore
  dkb

theorem intern_dk (hs : SetLaw σ) (v : Node) : DKI (intern v : AM σ Handle) := by
  intro s r s' h
  unfold intern at h
  cases hi : (IndCtx.store s).intern v with
  | none =>
    simp only [bind, StateT.bind, getStore, get, getThe, MonadStateOf.get, StateT.get, hi, fail, throw,
      throwThe, MonadExceptOf.throw, Except.bind, pure, StateT.pure, Except.pure] at h
    cases h
  | some q =>
    obtain ⟨a, st'⟩ := q
    simp only [bind, StateT.bind, getStore, get, getThe, MonadStateOf.get, StateT.get, hi, setStore, modify,
      modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure, Except.pure, Except.bind] at h
    cases h
    exact (hs s st').trans (sintern_decl hi)

theorem view_dk (h : Handle) : DKI (view h : AM σ NodeE) := by
  unfold view
  dkb [getStore_dk, fail_dk _]

theorem viewLs_dk (h : Handle) : DKI (viewLs h : AM σ (List Handle)) := by
  unfold viewLs
  dkb [getStore_dk, failDanglingLs_dk]

/-! ### The read-only walks -/

theorem bvarBoundGoSh_dk : ∀ (fuel : Nat) (memo : Std.HashMap Handle Nat) (h : Handle),
    DKI (bvarBoundGoSh memo fuel h : AM σ (Nat × Std.HashMap Handle Nat)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro memo h
    rw [bvarBoundGoSh.eq_def]
    dkb [fail_dk _]
  | succ n ih =>
    intro memo h
    rw [bvarBoundGoSh.eq_def]
    dkb [ih _ _, view_dk _]

theorem fvarRangeGoSh_dk : ∀ (fuel : Nat) (memo : Std.HashMap Handle Nat) (h : Handle),
    DKI (fvarRangeGoSh memo fuel h : AM σ (Nat × Std.HashMap Handle Nat)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro memo h
    rw [fvarRangeGoSh.eq_def]
    dkb [fail_dk _]
  | succ n ih =>
    intro memo h
    rw [fvarRangeGoSh.eq_def]
    dkb [ih _ _, view_dk _]

theorem bvarB_dk (fuel : Nat) (e : Handle) : DKI (bvarB fuel e : AM σ Nat) := by
  unfold bvarB
  dkb [getStore_dk, failDanglingE_dk, bvarBoundGoSh_dk _ _ _]

theorem fvarB_dk (fuel : Nat) (e : Handle) : DKI (fvarB fuel e : AM σ Nat) := by
  unfold fvarB
  dkb [fvarRangeGoSh_dk _ _ _]

/-! ### The walks that intern -/

theorem fvMapAt_canon_dk (pfvs : List Handle) (i : Nat) :
    DKI (fvMapAt (.canon pfvs) i : AM σ (Option Handle)) := by
  rw [fvMapAt.eq_def]
  dkb

variable (L : Law σ)
include L

theorem replaceFVarsGo_canon_dk (pfvs : List Handle) : ∀ (fuel : Nat) (memo : Std.HashMap Handle Handle)
    (h : Handle), DKI (replaceFVarsGo (.canon pfvs) memo fuel h : AM σ (Handle × Std.HashMap Handle Handle)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro memo h
    rw [replaceFVarsGo.eq_def]
    dkb [fail_dk _]
  | succ n ih =>
    intro memo h
    rw [replaceFVarsGo.eq_def]
    dkb [ih _ _, view_dk _, fvMapAt_canon_dk _ _, intern_dk L.set _]

theorem targetCanonParams_dk (pfvs : List Handle) (e : Handle) :
    DKI (targetCanonParams pfvs e : AM σ Handle) := by
  unfold targetCanonParams
  rw [replaceFVars.eq_def]
  dkb [replaceFVarsGo_canon_dk L _ _ _ _]

theorem targetAbsGo_dk (names : List Handle) (lvls : Handle) (holes : List Handle) :
    ∀ (fuel : Nat) (memo : Std.HashMap Handle Handle) (h : Handle),
      DKI (targetAbsGo names lvls holes memo fuel h : AM σ (Handle × Std.HashMap Handle Handle)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro memo h
    rw [targetAbsGo.eq_def]
    dkb [fail_dk _]
  | succ n ih =>
    intro memo h
    rw [targetAbsGo.eq_def]
    dkb [ih _ _, view_dk _, intern_dk L.set _]

theorem targetAbs_dk (names : List Handle) (lvls : Handle) (holes : List Handle) (e : Handle) :
    DKI (targetAbs names lvls holes e : AM σ Handle) := by
  unfold targetAbs
  dkb [targetAbsGo_dk L _ _ _ _ _ _]

theorem targetHoles_dk : ∀ (tys : List Handle) (base : Nat), DKI (targetHoles tys base : AM σ (List Handle)) := by
  intro tys
  induction tys with
  | nil =>
    intro base
    rw [targetHoles.eq_def]
    dkb
  | cons ty tys ih =>
    intro base
    rw [targetHoles.eq_def]
    dkb [ih _, intern_dk L.set _]

theorem paramLevels_go_dk : ∀ (lps : List Handle), DKI (paramLevels.go lps : AM σ (List Handle)) := by
  intro lps
  induction lps with
  | nil =>
    rw [paramLevels.go.eq_def]
    dkb
  | cons n ns ih =>
    rw [paramLevels.go.eq_def]
    dkb [ih, intern_dk L.set _]

theorem paramLevels_dk (lps : List Handle) : DKI (paramLevels lps : AM σ Handle) := by
  unfold paramLevels
  dkb [paramLevels_go_dk L _, intern_dk L.set _]

/-! ### The comparisons -/

theorem lvlsEqH_dk : ∀ (us vs : List Handle), DKI (lvlsEqH? us vs : AM σ (Option Bool)) := by
  intro us
  induction us with
  | nil =>
    intro vs
    cases vs <;> (rw [lvlsEqH?.eq_def]; dkb)
  | cons u us ih =>
    intro vs
    cases vs <;> (rw [lvlsEqH?.eq_def]; dkb [ih _, L.isEquivL _ _])

theorem lvlsEq_dk (us vs : Handle) : DKI (lvlsEq? us vs : AM σ (Option Bool)) := by
  unfold lvlsEq?
  dkb [viewLs_dk _, lvlsEqH_dk L _ _]

theorem targetParamsDefEq_dk (mode : ConLeche.CheckMode) (fe : EnvV) (d : Nat) (names : List Handle) (lvls : Handle)
    (holes pfvs : List Handle) : ∀ (as bs : List Handle),
      DKI (targetParamsDefEq mode fe d names lvls holes pfvs as bs : AM σ Bool) := by
  intro as
  induction as with
  | nil =>
    intro bs
    cases bs <;> (rw [targetParamsDefEq.eq_def]; dkb)
  | cons a as ih =>
    intro bs
    cases bs <;> rw [targetParamsDefEq.eq_def] <;> dkb [ih _, bvarB_dk _ _, fvarB_dk _ _, targetCanonParams_dk L _ _, targetAbs_dk L _ _ _ _, L.infer _ _ _,
      L.defeq _ _ _ _]

theorem targetClassMatch_dk (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (formerTys pfvs : List Handle)
    (us : Handle) (ds : List Handle) (lvls : Handle) (eds : List Handle) :
    DKI (targetClassMatch mode fe p formerTys pfvs us ds lvls eds : AM σ Bool) := by
  unfold targetClassMatch
  dkb [lvlsEq_dk L _ _, paramLevels_dk L _, targetHoles_dk L _ _, targetParamsDefEq_dk L _ _ _ _ _ _ _ _ _]

theorem targetMajorNfs_dk (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (formerTys pfvs : List Handle)
    (us : Handle) (ds : List Handle) (ctors : List (CValH × Nat)) : ∀ (es : List NestCtorNf),
      DKI (targetMajorNfs mode fe p formerTys pfvs us ds ctors es : AM σ (List NestCtorNf)) := by
  intro es
  induction es with
  | nil =>
    rw [targetMajorNfs.eq_def]
    dkb
  | cons e es ih =>
    rw [targetMajorNfs.eq_def]
    dkb [ih, targetClassMatch_dk L _ _ _ _ _ _ _ _ _]

theorem classesNfs_dk (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (formerTys : List Handle)
    (tbl : List NestCtorNf) : ∀ (ms : List TargetMajor),
      DKI (classesNfs mode fe p formerTys tbl ms : AM σ (List TargetMajor)) := by
  intro ms
  induction ms with
  | nil =>
    rw [classesNfs.eq_def]
    dkb
  | cons m ms ih =>
    rw [classesNfs.eq_def]
    dkb [ih, targetMajorNfs_dk L _ _ _ _ _ _ _ _ _]

end Gen

/-! ## At the tier: the four lemmas -/

section Tier

variable (T : TierI)

theorem dk_T {α : Type} {m : RM α} (h : DKP RState.store m) : DKP (@IndCtx.store RState T.I) m := by
  intro s v s' hm
  rw [T.store_eq, T.store_eq]
  exact h _ _ _ hm

theorem dk_of_T {α : Type} {m : RM α} (h : DKP (@IndCtx.store RState T.I) m) {σ σ' : RState} {v : α}
    (hm : m σ = .ok (v, σ')) : DeclFlags σ.store σ'.store := by
  have := h _ _ _ hm
  rwa [T.store_eq, T.store_eq] at this

theorem setLaw_T : @SetLaw RState T.I := by
  intro s st
  rw [T.setStore_eq, T.store_eq]

theorem law_T (hT : KeepsFlags T) : @Law RState T.I := by
  refine @Law.mk RState T.I (setLaw_T T) ?_ ?_ ?_
  · intro fe d e
    rw [show (@IndCtx.infer RState T.I fe d e) = (T.K fe ConLecheX86.Prove.F7.fuelTop false).infer d e from T.infer_eq fe d e]
    exact dk_T T (fun s v s' h => (hT.1 fe ConLecheX86.Prove.F7.fuelTop false).1 d e s v s' h)
  · intro fe d a b
    rw [show (@IndCtx.defeq RState T.I fe d a b) = (T.K fe ConLecheX86.Prove.F7.fuelTop false).defeq d a b from T.defeq_eq fe d a b]
    exact dk_T T (fun s v s' h => (hT.1 fe ConLecheX86.Prove.F7.fuelTop false).2.1 d a b s v s' h)
  · intro u v
    rw [show (@IndCtx.isEquivL RState T.I u v) = isEquivLH u v from T.isEquivL_eq u v]
    exact dk_T T (isEquivLH_dk u v)

end Tier

/-- **`st_mk_lparam` declares nothing**: `Leaf.mkLParamK`'s model `internLNode (.param n)` at `T.I` keeps `decl`. -/
theorem mk_lparam_decl {T : TierI} {n : Handle} {σ σ' : RState} {v : Handle}
    (h : @internLNode RState T.I (.param n) σ = .ok (v, σ')) : DeclFlags σ.store σ'.store :=
  dk_of_T T (@intern_dk RState T.I (setLaw_T T) _) h

/-- **`st_mk_lzero` declares nothing**: `Leaf.mkLZeroK`'s model `zeroLevel` at `T.I` keeps `decl`. -/
theorem mk_lzero_decl {T : TierI} {σ σ' : RState} {v : Handle}
    (h : @zeroLevel RState T.I σ = .ok (v, σ')) : DeclFlags σ.store σ'.store :=
  dk_of_T T (@intern_dk RState T.I (setLaw_T T) _) h

/-- **`ib_alloc` declares nothing**: it has no model state (`pure ()`). -/
theorem alloc_decl {σ σ' : RState} {v : Unit} (h : (pure () : RM Unit) σ = .ok (v, σ')) :
    DeclFlags σ.store σ'.store :=
  DKP_pure (st := RState.store) () σ v σ' h

/-- **`classesNfs` declares nothing, given the tier's law** (`hT`; its knot conjuncts for `infer` and `defeq` are
the ones used). -/
theorem classesNfs_decl {T : TierI} (hT : KeepsFlags T) {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape}
    {formerTys : List Handle} {tbl : List NestCtorNf} {ms : List TargetMajor} {σ σ' : RState}
    {v : List TargetMajor} (h : @classesNfs RState T.I mode fe p formerTys tbl ms σ = .ok (v, σ')) :
    DeclFlags σ.store σ'.store :=
  dk_of_T T (@classesNfs_dk RState T.I (law_T T hT) mode fe p formerTys tbl ms) h

/-- **`ib_classes_nfs` declares nothing, given the tier's law**: its contract's model `P3.ClassesNfs.model T a fe`
(`nfsC T nd = ibC T (sig nd) (model T)`) keeps `decl`. -/
theorem ib_classes_nfs_decl {T : TierI} (hT : KeepsFlags T) {a : G4.P3.ClassesNfs.Args} {fe : EnvV}
    {σ σ' : RState} {v : List TargetMajor} (h : G4.P3.ClassesNfs.model T a fe σ = .ok (v, σ')) :
    DeclFlags σ.store σ'.store :=
  classesNfs_decl hT h

end ConLecheX86.Prove.F11.DgenDeclKeepB
