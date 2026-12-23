import ConLecheX86.Prove.F11.LeafForm
import ConLecheX86.Prove.F11.WalkArena

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Leaf.StructDoms

open ConLecheX86.Prove.F11.Leaf

/-! ## The two M4b walks are the `Bool` walk -/

section Walks

variable {σ : Type} [IndCtx σ]

end Walks

/-! ## The pure reads -/

/-- The type of an fvar leaf, the handle itself otherwise (what `fvarTypeD` answers on a live handle). -/
def fvarTy (st : Store) (h : Handle) : Handle :=
  match st.viewE? h with
  | some (.fvar _ ty) => ty
  | _ => h

theorem fvarTy_of_fvar {st : Store} {h ty : Handle} {i : Nat} (hv : st.viewE? h = some (.fvar i ty)) :
    fvarTy st h = ty := by
  unfold fvarTy; rw [hv]

theorem fvarTy_of_not {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hn : ∀ i ty, v ≠ .fvar i ty) : fvarTy st h = h := by
  unfold fvarTy; rw [hv]
  cases v <;> first | rfl | exact absurd rfl (hn _ _)

/-- `fvarTy` of a live handle is unchanged in an extension of the store. -/
theorem fvarTy_ext {st st' : Store} {h : Handle} (hx : st.Ext st') (hl : LiveE st h) :
    fvarTy st' h = fvarTy st h := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  unfold fvarTy; rw [hx.viewE? hv, hv]

/-- The type of a live fvar is live; a live handle that is no fvar is itself. -/
theorem fvarTy_live {st : Store} {h : Handle} (hwf : st.WF) (hl : LiveE st h) : LiveE st (fvarTy st h) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  unfold fvarTy; rw [hv]
  cases v with
  | fvar i ty => exact (ConLecheX86.Prove.F11.echildF hwf hv).1
  | _ => exact hl

section Reads

variable {σ : Type} [IndCtx σ]

/-- **`fvarTypeD` on a live handle** answers `fvarTy` and leaves the state as it is. -/
theorem fvarTypeD_live (s : σ) {h : Handle} (hl : LiveE (IndCtx.store s) h) :
    fvarTypeD h s = .ok (fvarTy (IndCtx.store s) h, s) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  cases v <;>
    simp [fvarTypeD, Ind.tagOf, viewFVarTy, getStore, hv, fvarTy, bind, StateT.bind, get, getThe,
      MonadStateOf.get, StateT.get, pure, StateT.pure, Except.bind, Except.pure]

/-- **`fvarTypeDs` on live handles** answers their `fvarTy` and leaves the state as it is. -/
theorem fvarTypeDs_live (s : σ) {gs : List Handle} (hl : ∀ h ∈ gs, LiveE (IndCtx.store s) h) :
    fvarTypeDs gs s = .ok (gs.map (fvarTy (IndCtx.store s)), s) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have h1 := fvarTypeD_live s (hl g (List.mem_cons_self ..))
    have h2 := ih (fun h hm => hl h (List.mem_cons_of_mem _ hm))
    show (do let t ← fvarTypeD g; let ts ← fvarTypeDs gs; pure (t :: ts) : AM σ (List Handle)) s = _
    simp only [bind, StateT.bind, h1, h2, Except.bind, pure, StateT.pure, Except.pure, List.map_cons]

end Reads

/-! ## The walk, step by step -/

section Steps

variable {σ : Type} [IndCtx σ]

/-- **One step of the walk** from the runs of its parts: the two entries, the type read (state unchanged), the
defeq call; on `true` the walk goes on from the defeq's state, on `false` it answers `false` there. -/
theorem structDomsB_succ {mode : ConLeche.CheckMode} {fe : EnvV} {off : Nat} {fvs doms : List Handle} {j : Nat}
    {s s' : σ} {a b aT : Handle} {v : Bool} (ha : fvs[j]? = some a) (hb : doms[j]? = some b)
    (hT : fvarTypeD a s = .ok (aT, s)) (hd : isDefEqCore mode fe checkFuel (off + j) aT b s = .ok (v, s')) :
    structDomsB mode fe off fvs doms (j + 1) s =
      (if v then structDomsB mode fe off fvs doms j s' else .ok (false, s')) := by
  simp only [structDomsB, ha, hb, unwrapOr, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, hT,
    hd]
  cases v <;> rfl

/-- **The model's first step**: on live handles, `doms` is `gs.map (fvarTy st0)`, the state unchanged. -/
theorem structDomsM_live {mode : ConLeche.CheckMode} {fe : EnvV} {off : Nat} {fvs gs : List Handle} {n : Nat}
    (s : σ) (hl : ∀ h ∈ gs, LiveE (IndCtx.store s) h) :
    structDomsM mode fe off fvs gs n s =
      structDomsB mode fe off fvs (gs.map (fvarTy (IndCtx.store s))) n s := by
  show (do let doms ← fvarTypeDs gs; structDomsB mode fe off fvs doms n : AM σ Bool) s = _
  simp only [bind, StateT.bind, fvarTypeDs_live s hl, Except.bind]

/-- The end of the walk: no entry left. -/
theorem structDomsB_zero {mode : ConLeche.CheckMode} {fe : EnvV} {off : Nat} {fvs doms : List Handle} (s : σ) :
    structDomsB mode fe off fvs doms 0 s = .ok (true, s) := rfl

end Steps

end ConLecheX86.Prove.F11.Leaf.StructDoms
