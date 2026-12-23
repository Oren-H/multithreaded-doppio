import ConLecheX86.Prove.F11.G4.LitShapeHit

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.View
open X86WP X86WP.Heap

namespace ConLecheX86.Prove.F11.G4.LitShapeChain

variable (T : TierI)

theorem name_iff {fe : EnvV} {st : Store} {hs : List (BitVec 32)} {s : RState}
    {cv : CValH} {v : ConLeche.ConstantVal}
    (h : HOKW fe st hs) (hx : st.Ext s.store) (hwf : s.store.WF)
    (hn : s.store.decodeN cv.name = some v.name) (k : WkN) :
    cv.name = fe.wk.get k ↔ v.name = k.name := by
  have hwkd := ConLecheX86.Link.WkOK.ext hx h.wkOK
  constructor
  · intro hc
    rw [hc, hwkd k] at hn
    exact (Option.some.inj hn).symm
  · intro hv
    rw [hv] at hn
    exact ConLecheX86.Link.decodeN_inj hwf hn (hwkd k)

end ConLecheX86.Prove.F11.G4.LitShapeChain
