import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.Prove.Store.FixMakers
import ConLecheX86.Prove.Store.BvarView
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.M1.LinkIntern
import ConLecheX86.M2.ResOK
import ConLecheX86.M3b.Runs
import ConLecheX86.Prove.View.RBitsIntern
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.RepairResOK
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenMade2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Compose.Bridge.MakerKFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (LiveE KnotWords HNH)
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View

namespace ConLecheX86.F2.Compose.Bridge.L10

/-! ## One intern: the store step, the growth, the made node -/

/-- An intern's store step (second form: its image grew, the made node's cache words are 0, `decl` unchanged), for
a node of a fixed kind (`chunk2 = false`) whose kids decode. -/
theorem storeStep_of_intern' {st st' : Store} {img img' : StoreImg2} {v : Node} {h : Handle}
    (hok : StoreImgOK2 st img) (hk : st.KidsOK v) (hg : v.chunk2 = false) (hint : st.intern2 v = some (h, st'))
    (hf : ∀ w ∈ ConLecheX86.F2.Prove.F7.cacheWords2 v, Fresh02 img img' h w) (hgr : Grow2 img img') :
    ConLecheX86.F2.Prove.F7.StoreStep2 st st' img img' := by
  have hfl := ConLecheX86.Link.Kept.intern_fieldsF2 hint
  refine ⟨hgr, ?_, hfl.1, hfl.2.1, hfl.2.2, ConLecheX86.Prove.View.storeStepR_intern2 hok.wf hk hg hint⟩
  intro g ent hg' hn w hw
  rcases ConLecheX86.Link.intern2_cases hint with ⟨-, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
  · rw [hg'] at hn; exact absurd hn (by simp)
  · rw [ConLecheX86.Link.addNode2_nodes] at hg'
    split at hg'
    · rename_i htop
      subst htop
      cases hg'
      exact hf w hw (by rw [hok.top]; exact top_le_place _ _)
    · rw [hg'] at hn; exact absurd hn (by simp)

/-- An intern grows the store. -/
theorem ext_of_intern' {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF)
    (hint : st.intern2 v = some (h, st')) : st.Ext st' := by
  rcases ConLecheX86.Link.intern2_cases hint with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact Store.Ext.refl _
  · exact ConLecheX86.Link.addNode2_ext hwf v

/-- An expression intern's answer is a live expression node. -/
theorem liveE_of_internE {st st' : Store} {v : NodeE} {h : Handle} (hwf : st.WF)
    (hint : st.internE2 v = some (h, st')) : LiveE st' h :=
  ConLecheX86.F2.Compose.Bridge.liveE_of_internE2 hwf hint

theorem bvarOK_of_intern2 {st st' : Store} {b : BvarImg} (hwf : st.WF) (hb : BvarOK st b) {v : Node}
    (hv : ∀ i, v ≠ .e (.bvar i)) {h : Handle} (hi : st.intern2 v = some (h, st')) : BvarOK st' b := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact hb
  · have hX := ConLecheX86.Link.addNode2_ext hwf v
    refine ⟨hb.len, fun i hi hs => hX.node? (hb.sound i hi hs), fun g i hg => ?_⟩
    rw [ConLecheX86.Link.addNode2_node?] at hg
    split at hg
    · exact absurd (Option.some.inj hg) (hv i)
    · exact hb.complete g i hg

/-- `st_mk_proj`'s `mkProj2` keeps the bvar table. -/
theorem bvarOK_of_mkProj2 {st st' : Store} {b : BvarImg} (hwf : st.WF) (hb : BvarOK st b) {sn e h : Handle}
    {i : Nat} (hi : st.mkProj2 sn i e = some (h, st')) : BvarOK st' b :=
  bvarOK_of_intern2 hwf hb (fun _ e => by cases e) hi

/-! ## The bridge -/

variable [XHost]

end ConLecheX86.F2.Compose.Bridge.L10
