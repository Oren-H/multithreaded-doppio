import ConLecheX86.Prove.F11.ExtKeep.ClassWalk
import ConLecheX86.Prove.F11.ExtKeep.NestAnchRead
import ConLecheX86.Prove.F11.ClassLive259
import ConLecheX86.Prove.F11.SlotLive259

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ConLecheX86.Prove.F11.ExtKeep.ClassLiveRun

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Link ConLecheX86.Link.Ind
open ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.ExtKeep
open ConLecheX86.Prove.F11.ExtKeep.TierLaw (KeepsExtTop)
open ConLecheX86.Prove.F11.ExtKeep.DKA
open scoped ConLecheX86.Prove.F11.ExtKeep.DKA
open scoped ConLecheX86.Prove.F11.ExtKeep.Shared
open scoped ConLecheX86.Prove.F11.ExtKeep.Replace
open ConLecheX86.Prove.F11.ExtKeep.NestWalk (dkx_allM)
open scoped ConLecheX86.Prove.F11.ExtKeep.NestWalk
open ConLecheX86.Prove.F11.ExtKeep.NestAnchRead (liveE_ext internX_node)
open ConLecheX86.Prove.F11.ExtKeep.ClassWalk (dkx_classRead dkx_classKeyCanon dkx_classKeyOf
  dkx_classMajors dkx_checkBlockClasses dkx_targetMajorOf dkx_targetMajorPins)
open ConLecheX86.Prove.F11.ClassLive259 (SpineRev viewE_of_node_w259 viewE_ext_w259
  targetMajorOf_tmLiveG_shallow_w259)
open ConLecheX86.Prove.F11.SlotLive259 (classRead_slotLive_w259)
open ConLecheX86.Prove.F11.G4.Part144.EntryModel (emptyLaw_w90)
open ConLeche (CheckMode)

variable (T : TierI)

/-! ## 1. The two anchors of one class key, without well-formedness -/

/-! ## 2. The canonical key's parameters are live, from the pass's own closedness test -/

theorem allM_live_of_view {f : Handle → AM RState Bool}
    (hf : ∀ (x : Handle) {σ σ' : RState} {b : Bool}, f x σ = .ok (b, σ') → LiveE σ.store x)
    (hd : ∀ x, DKX (f x)) :
    ∀ (l : List Handle) {σ σ' : RState} {b : Bool}, StOK σ.store →
      (l.allM f) σ = .ok (b, σ') → b = true → ∀ x ∈ l, LiveE σ'.store x := by
  intro l
  induction l with
  | nil => intro σ σ' b hok hrun hb x hx; exact absurd hx List.not_mem_nil
  | cons a l ih =>
    intro σ σ' b hok hrun hb x hx
    unfold List.allM at hrun
    obtain ⟨c, σ1, h1, h2⟩ := dkA_bind_ok hrun
    have hxa := hf a h1
    have hx1 := hd a _ _ _ h1
    obtain ⟨hok1, hext1⟩ := hx1 hok
    cases c with
    | false =>
      exfalso
      first
        | (dsimp only at h2)
        | skip
      obtain ⟨hb1, -⟩ := dkA_pure_ok h2
      exact absurd (hb1 ▸ hb) (by simp)
    | true =>
      first
        | (dsimp only at h2)
        | skip
      have hx2 := dkx_allM hd l _ _ _ h2
      obtain ⟨hok2, hext2⟩ := hx2 hok1
      rcases List.mem_cons.mp hx with rfl | hx
      · exact liveE_ext hext2.toExt (liveE_ext hext1.toExt hxa)
      · exact ih hok1 h2 hb x hx

/-- **A class key's three facts at a store**: its name decodes, its levels decode, its parameters are
expressions of the store. This is `Dgen.SlotLive` of the motive slot the key comes from, and the part of
`TmLiveG` the per-key lemma asks of its caller. -/
def KeyLive (st : Store) (k : ClassKey) : Prop :=
  Leaf.LiveNm st k.ind ∧ (st.decodeLs k.lvls).isSome ∧ ∀ d ∈ k.ds, LiveE st d

theorem KeyLive.ext {st st' : Store} (hx : Store.Ext st st') {k : ClassKey} (h : KeyLive st k) :
    KeyLive st' k :=
  ⟨Dgen.gm_LiveNm_ext hx h.1, Dgen.gm_decodeLs_ext hx h.2.1,
    fun d hd => liveE_ext hx (h.2.2 d hd)⟩

/-! ## 3. The loop: every resolved class is `TmLiveG` at the loop's exit -/

/-! ## 4. The pass -/

end ConLecheX86.Prove.F11.ExtKeep.ClassLiveRun
