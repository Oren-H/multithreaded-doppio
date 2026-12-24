import ConLecheX86.Prove.View.RBitsDef
import ConLecheX86.Prove.View.RBitsCtx
import ConLecheX86.Prove.F9.PinsC.QRepStep
import ConLecheX86.M4a.PinnedLink
import ConLecheX86.M2.ResOK

open Kraken.X64

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Link.Kept

namespace ConLecheX86.Prove.View

/-! ## The R clause from M2's `Grows` -/

/-- A nonzero name word is a name node's (from `DeclRes`: it decodes to a name). -/
theorem hdn_of_declRes {st : Store} {env : Env} (hd : DeclRes st env) :
    ∀ h, st.declOf h ≠ 0 → ∃ v, st.node? h = some (.n v) := by
  intro h hn
  obtain ⟨N, hN, -⟩ := hd h hn
  obtain ⟨v, hv, -⟩ := decodeN_view hN
  refine ⟨v, ?_⟩
  unfold Store.viewN? at hv
  split at hv
  · rename_i v' hv'
    cases hv
    exact hv'
  · exact nomatch hv

theorem storeStepR_of_grows {st st' : Store} (hwf : st.WF) (hwf' : st'.WF) (g : Grows st st') :
    StoreStepR st st' :=
  fun _ _ env hv hr hd hl =>
    ⟨ConLecheX86.Prove.F9.PinsC.EnvOKV.grow' (hdn_of_declRes hd) (wf_withCtx hwf []) hv (wf_withCtx hwf' []) (g.ext.withCtx []) g.decl,
      (grows_withCtx hwf hwf' g []).res env hr hd hl⟩

section Pre

variable {st : Store} {v : Node} {c : Handle}

end Pre

/-! ## The four store facts of a walk made of interns -/

/-- **What a walk made of interns keeps**: the name words, the two literal bits, and the R clause. A walk's own
growth lemma (`GrowsTo`, `Re`) carries `WF` and `Ext`; this is the rest of a `StoreStep`'s store half. -/
def RStep (st st1 : Store) : Prop :=
  st1.decl = st.decl ∧ st1.natRes = st.natRes ∧ st1.strRes = st.strRes ∧ StoreStepR st st1

theorem RStep.refl (st : Store) : RStep st st := ⟨rfl, rfl, rfl, StoreStepR.refl st⟩

theorem RStep.trans {a b c : Store} (hx : Ext a b) (h₁ : RStep a b) (h₂ : RStep b c) : RStep a c :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1,
    StoreStepR.trans hx h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2 h₂.2.2.2⟩

end ConLecheX86.Prove.View
