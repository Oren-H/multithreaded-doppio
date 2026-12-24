import ConLecheX86.Prove.Walk.LiftModel

namespace ConLecheX86.Prove.F5.InstLift

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Walk

/-! ## The memo-free walk on stores -/

/-- The values decode in the store. -/
def VsOK (st : Store) (vs : Array Handle) : Prop :=
  ∀ (i : Nat) (hi : i < vs.size), (st.decodeE vs[i]).isSome

theorem VsOK.mono {st st' : Store} {vs : Array Handle} (h : VsOK st vs) (hx : Ext st st') : VsOK st' vs :=
  fun i hi => isSome_ext hx (h i hi)

/-! ## The value lift `lwTop` -/

/-! ## `ilw` keeps `WF`, grows the store, and its result decodes -/

/-! ## The rewalk: a run that succeeded succeeds again, unchanged, on every larger store -/

/-! ## The policy: `instLiftGo p` with a stable memo gives `ilw`'s handle and store -/

/-! ## The top: `instLiftW` does not depend on the memo policy -/

end ConLecheX86.Prove.F5.InstLift
