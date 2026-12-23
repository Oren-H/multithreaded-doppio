import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.TopNameHit
import ConLecheX86.F2.Prove.View.Whole

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F11.Iota

/-- **`HNames` at any view whose H area means at least `HOKW`**, under the context law. -/
theorem hnames_of_hokw (V : ConLecheX86.F2.Prove.F7.KView) [I : IndCtx RState]
    (hss : ∀ s : RState, IndCtx.setStore s (IndCtx.store s) = s)
    (hh : ∀ fe st hs, V.hOK fe st hs → ConLecheX86.Prove.View.HOKW fe st hs) : HNames V := by
  unfold HNames
  intro fe st hs hok hwf
  have h := hh fe st hs hok
  have slot : ∀ k : WkN, st.decodeN (hs.getD k.idx 0#32).toNat = some k.name := fun k => by
    rw [(h.wk k).2]; exact h.wkOK k
  refine ⟨h.bi.1, fun σ hσ => ?_⟩
  subst hσ
  exact ⟨topName_hit_of hss σ "optParam" _ hwf (slot .optParamName),
    topName_hit_of hss σ "autoParam" _ hwf (slot .autoParamName),
    topName_hit_of hss σ "outParam" _ hwf (slot .outParamName),
    topName_hit_of hss σ "semiOutParam" _ hwf (slot .semiOutParamName)⟩

end ConLecheX86.F2.Prove.F11.Iota
