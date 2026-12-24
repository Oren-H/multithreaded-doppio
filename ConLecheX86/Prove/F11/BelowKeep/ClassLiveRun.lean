import ConLecheX86.Prove.F11.BelowKeep.ClassWalk
import ConLecheX86.Prove.F11.BelowKeep.NestAnchRead
import ConLecheX86.Prove.F11.ClassLive259
import ConLecheX86.Prove.F11.SlotLive259

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace ConLecheX86.Prove.F11.BelowKeep.ClassLiveRun

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Link ConLecheX86.Link.Ind
open ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.BelowKeep
open ConLecheX86.Prove.F11.BelowKeep.TierLaw (KeepsExtTop)
open ConLecheX86.Prove.F11.BelowKeep.DKA
open scoped ConLecheX86.Prove.F11.BelowKeep.DKA
open scoped ConLecheX86.Prove.F11.BelowKeep.Shared
open scoped ConLecheX86.Prove.F11.BelowKeep.Replace
open ConLecheX86.Prove.F11.BelowKeep.NestWalk (dkx_allM)
open scoped ConLecheX86.Prove.F11.BelowKeep.NestWalk
open ConLecheX86.Prove.F11.BelowKeep.NestAnchRead (liveE_ext)
open ConLecheX86.Prove.F11.BelowKeep.ClassWalk (dkx_classRead dkx_classKeyCanon dkx_classKeyOf
  dkx_classMajors dkx_checkBlockClasses dkx_targetMajorOf dkx_targetMajorPins)
open ConLecheX86.Prove.F11.ClassLive259 (SpineRev viewE_of_node_part259 viewE_ext_part259)
open ConLecheX86.Prove.F11.G4.Part144.EntryModel (emptyLaw_w90)
open ConLeche (CheckMode)

variable (T : TierI)

/-! ## 1. The two anchors of one class key, without well-formedness -/

/-! ## 2. The canonical key's parameters are live, from the pass's own closedness test -/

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

end ConLecheX86.Prove.F11.BelowKeep.ClassLiveRun
