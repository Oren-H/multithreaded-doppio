import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.M1.LinkIntern
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Roots.Prove.View.RBitsIntern
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.View
open ConLecheX86.Prove.F7 (KSig KnotWords fuelTop cacheWords)
open ConLecheX86.Prove.F11 (resName)
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View

namespace ConLecheX86.F2.Compose.Bridge.MakerK

/-! ## One intern: the store step, the growth, the model run -/

/-- An `intern2`'s fields: it keeps the declaration words and the literal results. -/
theorem intern2_fields {st st' : Store} {v : Node} {h : Handle} (hint : st.intern2 v = some (h, st')) :
    st'.decl = st.decl ∧ st'.natRes = st.natRes ∧ st'.strRes = st.strRes := by
  rcases ConLecheX86.Link.intern2_cases hint with ⟨-, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

/-- An intern's store step, second form (its image grew, the made node's cache words are 0, `decl` unchanged). -/
theorem storeStep_of_intern {st st' : Store} {img img' : StoreImg2} {v : Node} {h : Handle}
    (hok : StoreImgOK2 st img) (hk : st.KidsOK v) (hint : st.intern2 v = some (h, st'))
    (hf : ∀ w ∈ cacheWords v, Fresh02 img img' h w) (hgr : Grow2 img img') :
    ConLecheX86.F2.Prove.F7.StoreStep2 st st' img img' := by
  have hfl := intern2_fields hint
  refine ⟨hgr, ?_, hfl.1, hfl.2.1, hfl.2.2, ConLecheX86.F2.Prove.View.storeStepR_intern hok.wf hk hint⟩
  intro g ent hg hn w hw
  have hw' : w ∈ cacheWords ent.node := by
    unfold ConLecheX86.F2.Prove.F7.cacheWords2 at hw; split at hw
    · simp at hw
    · exact hw
  rcases ConLecheX86.Link.intern2_cases hint with ⟨-, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
  · rw [hg] at hn; exact absurd hn (by simp)
  · rw [ConLecheX86.Link.addNode2_nodes] at hg
    split at hg
    · rename_i htop
      subst htop
      cases hg
      exact hf w hw' (by rw [hok.top]; exact ConLecheX86.Model.top_le_place st.top v)
    · rw [hg] at hn; exact absurd hn (by simp)

/-- An intern grows the store. -/
theorem ext_of_intern {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF)
    (hint : st.intern2 v = some (h, st')) : st.Ext st' := by
  rcases ConLecheX86.Link.intern2_cases hint with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact Store.Ext.refl _
  · exact ConLecheX86.Link.addNode2_ext hwf v

/-- The model's `Red.runW f` runs `.ok` with `f`'s answer, the state's store replaced. -/
theorem runW_of {f : Store → Option (Handle × Store)} {σ : RState} {h : Handle} {st' : Store}
    (hf : f σ.store = some (h, st')) : ConLecheX86.Model.Red.runW f σ = .ok (h, { σ with store := st' }) := by
  simp [ConLecheX86.Model.Red.runW, hf, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, set,
    MonadStateOf.set, StateT.set, Pure.pure, StateT.pure, Except.pure, Except.bind]

theorem intern_runF2 {σ : Type} [ConLecheX86.Model.Ind.IndCtx σ] {s : σ} {v : Node} {h : Handle} {st' : Store}
    (hv : (ConLecheX86.Model.Ind.IndCtx.store s).internC2 v = some (h, st'))
    (hv2 : (ConLecheX86.Model.Ind.IndCtx.store s).intern2 v = some (h, st')) :
    ConLecheX86.Model.Ind.internF2 v s = .ok (h, ConLecheX86.Model.Ind.IndCtx.setStore s st') := by
  simp [ConLecheX86.Model.Ind.internF2, ConLecheX86.Model.Ind.getStore, ConLecheX86.Model.Ind.setStore, hv, hv2,
    bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, Pure.pure, StateT.pure, Except.pure, Except.bind]

/-- The tier's `internF2 v` runs `.ok` with the store's `intern2` answer, the state's store replaced (a fixed kind:
`internC2 v = intern2 v`). -/
theorem intern_of (T : ConLecheX86.F2.Prove.F11.TierI) {σ : RState} {v : Node} {h : Handle} {st' : Store}
    (hfix : v.chunk2 = false) (hint : σ.store.intern2 v = some (h, st')) :
    @ConLecheX86.Model.Ind.internF2 RState T.I v σ = .ok (h, { σ with store := st' }) := by
  have hc : (T.I.store σ).internC2 v = some (h, st') := by
    rw [T.store_eq]; exact (ConLecheX86.Model.Store.internC2_fixed hfix).trans hint
  have hc2 : (T.I.store σ).intern2 v = some (h, st') := by rw [T.store_eq]; exact hint
  rw [@intern_runF2 RState T.I σ v h st' hc hc2, T.setStore_eq]

variable [XHost]

end ConLecheX86.F2.Compose.Bridge.MakerK
