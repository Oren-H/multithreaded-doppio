import X86WP.Mech.Conseq
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.Prove.F7.Infer.Sig
import ConLecheX86.Prove.Store.FixMakers
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.Prove.Store.BvarView
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.Compose.Bridge.MakerKFacts
import ConLecheX86.M1.LinkIntern
import ConLecheX86.M2.ResOK
import ConLecheX86.M3b.Runs
import ConLecheX86.Prove.View.RBitsIntern

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.View

namespace ConLecheX86.Compose.Bridge.MakerKnot

/-! ## One intern: the store step and the growth -/

/-- An intern's store step (its image grew, the made node's cache words are 0, `decl` unchanged). -/
theorem storeStep_of_intern {st st' : Store} {img img' : StoreImg} {v : Node} {h : Handle}
    (hok : StoreImgOK st img) (hint : st.intern v = some (h, st'))
    (hf : ∀ w ∈ cacheWords v, Fresh0 img img' h w) (hgr : Grow img img') (hwf' : st'.WF) :
    StoreStep st st' img img' := by
  have hfl := ConLecheX86.Link.Kept.intern_fields hint
  refine ⟨hgr, ?_, hfl.1, hfl.2.1, hfl.2.2, ConLecheX86.Prove.View.storeStepR_intern' hok.wf hwf' hint⟩
  intro g ent hg hn w hw
  rcases ConLecheX86.Link.intern_cases hint with ⟨-, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
  · rw [hg] at hn; exact absurd hn (by simp)
  · rw [ConLecheX86.Link.addNode_nodes] at hg
    split at hg
    · rename_i htop
      subst htop
      cases hg
      exact hf w hw (Nat.le_of_eq hok.top)
    · rw [hg] at hn; exact absurd hn (by simp)

/-- An intern grows the store. -/
theorem ext_of_intern {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF)
    (hint : st.intern v = some (h, st')) : st.Ext st' := by
  rcases ConLecheX86.Link.intern_cases hint with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact Store.Ext.refl _
  · exact ConLecheX86.Link.addNode_ext hwf v

variable [XHost]

end ConLecheX86.Compose.Bridge.MakerKnot
