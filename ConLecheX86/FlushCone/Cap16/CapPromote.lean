module
public import ConLecheX86.M4a.Env
public import ConLecheX86.M2.FlushEnv
public import ConLecheX86.FlushCone.Cap16.DecodeCongr

@[expose] public section

namespace ConLecheX86.Model.Cap16

open ConLeche ConLecheX86.Model

def Persistent (b : Handle) (hs : List Handle) : Prop := ∀ h ∈ hs, h < b

/-! ## The contract -/

structure Spec (b promoTop promoLimit : Handle) (src : Store) (cs : List CInfoH) (ts : List ProjTableH)
    (tgt : Store) (cs' : List CInfoH) (ts' : List ProjTableH) : Prop where
  low : NodesAgree src tgt promoTop
  wf : tgt.WF
  grows : promoTop ≤ tgt.top
  top_le : tgt.top ≤ promoLimit
  decodes_c : cs'.map tgt.decCI = cs.map src.decCI
  decodes_t : ts'.map tgt.decPT = ts.map src.decPT
  persistent_c : ∀ c ∈ cs', Persistent tgt.top (CInfoH.hs c)
  persistent_t : ∀ t ∈ ts', Persistent tgt.top (ProjTableH.hs t)

namespace Spec

variable {b promoTop promoLimit : Handle} {src tgt : Store} {cs cs' : List CInfoH}
  {ts ts' : List ProjTableH}

end Spec

end ConLecheX86.Model.Cap16
