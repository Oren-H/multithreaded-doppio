import ConLecheX86.M2.ResOK
import ConLecheX86.M4a.Env

open ConLeche ConLecheX86.Model ConLecheX86.Link.Kept

namespace ConLecheX86.Prove.View

/-- **The store's R bits are sound at the base table**, read under no open variable (`st.withCtx []`: the clause says nothing of what is open now, `RBase.withCtx`): the
base table (with the view's well-known names) decodes to
`env`, every set R bit's node resolves at `env`, every name word denotes a constant of `env`, and the two literal bits
are `env`'s literal flags. -/
def RBase (st : Store) (fe : EnvV) : Prop :=
  ∃ env, EnvOKV (st.withCtx []) (EnvV.ofT fe.base fe.wk) env ∧ Store.ResOK env (st.withCtx []) ∧ DeclRes (st.withCtx []) env ∧
    LitRes (st.withCtx []) env

/-- **The clause says nothing of what is open now.** -/
theorem RBase.withCtx {st : Store} {fe : EnvV} (h : RBase st fe) (G : List Handle) : RBase (st.withCtx G) fe := h

/-- Where nothing is open the clause speaks of the store itself. -/
theorem RBase.closed {st : Store} {fe : EnvV} (h : RBase st fe) (hc : st.ctx = []) :
    ∃ env, EnvOKV st (EnvV.ofT fe.base fe.wk) env ∧ Store.ResOK env st ∧ DeclRes st env ∧ LitRes st env := by
  have e : st.withCtx [] = st := by rw [← hc]; rfl
  unfold RBase at h
  rwa [e] at h

/-- Where nothing is open the clause is made of the store itself. -/
theorem RBase.of_closed {st : Store} {fe : EnvV} (hc : st.ctx = [])
    (h : ∃ env, EnvOKV st (EnvV.ofT fe.base fe.wk) env ∧ Store.ResOK env st ∧ DeclRes st env ∧ LitRes st env) : RBase st fe := by
  have e : st.withCtx [] = st := by rw [← hc]; rfl
  unfold RBase
  rwa [e]

def StoreStepR (st st' : Store) : Prop :=
  ∀ (E : EnvT) (wk : Wk) (env : Env), EnvOKV (st.withCtx []) (EnvV.ofT E wk) env → Store.ResOK env (st.withCtx []) →
    DeclRes (st.withCtx []) env → LitRes (st.withCtx []) env → EnvOKV (st'.withCtx []) (EnvV.ofT E wk) env ∧ Store.ResOK env (st'.withCtx [])

/-- **`kept_step` for the field**: a `StoreStep` (its `Ext`, `decl` and flag equalities, and its R clause) keeps
`RBase`. -/
theorem RBase.step {st st' : Store} {fe : EnvV} (h : RBase st fe) (hx : Store.Ext st st')
    (hdecl : st'.decl = st.decl) (hn : st'.natRes = st.natRes) (hs : st'.strRes = st.strRes)
    (hR : StoreStepR st st') : RBase st' fe := by
  obtain ⟨env, hv, hr, hd, hl⟩ := h
  obtain ⟨hv', hr'⟩ := hR _ _ env hv hr hd hl
  exact ⟨env, hv', hr', hd.ext (hx.withCtx []) hdecl, hl.ext hn hs⟩

/-- **An overlay change keeps it**: `RBase` reads the view only through its table and its well-known names. -/
theorem RBase.of_view {st : Store} {fe fe' : EnvV} (hb : fe'.base = fe.base) (hw : fe'.wk = fe.wk)
    (h : RBase st fe) : RBase st fe' := by
  unfold RBase at h ⊢
  rw [hb, hw]
  exact h

/-- The R clause of a step that changes nothing. -/
theorem StoreStepR.refl (st : Store) : StoreStepR st st :=
  fun _ _ _ hv hr _ _ => ⟨hv, hr⟩

/-- The R clauses of two steps compose. -/
theorem StoreStepR.trans {a b c : Store} (hx : Store.Ext a b) (hdecl : b.decl = a.decl)
    (hn : b.natRes = a.natRes) (hs : b.strRes = a.strRes) (h₁ : StoreStepR a b) (h₂ : StoreStepR b c) :
    StoreStepR a c := by
  intro E wk env hv hr hd hl
  obtain ⟨hv₁, hr₁⟩ := h₁ E wk env hv hr hd hl
  exact h₂ E wk env hv₁ hr₁ (hd.ext (hx.withCtx []) hdecl) (hl.ext hn hs)

end ConLecheX86.Prove.View
