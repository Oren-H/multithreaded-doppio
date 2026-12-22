module

public import ConLeche.Verify.Rules.Bridge
public import ConLeche.Verify.Inductives.RecCheckScope
public import ConLecheX86.M3b.Hyp

public section

namespace ConLecheX86.Hand.Models.InferClosed

open ConLeche ConLecheX86.Model

/-- con-leche's pure full-grade inference, on either tower, accepts only closed subjects. -/
theorem inferTypeCore_closed {env : Env} {eager : Bool} {d : Nat} {e t : Expr}
    (h : inferTypeCore .verified eager env d e = .ok t) : e.looseBVarsBounded 0 = true :=
  infer_full_bvarClosed ((Rules.bridgeAt env eager).2.2.2.1 h)

/-- The infer slot of the pure record accepts only closed subjects. -/
theorem pureFns_infer_closed (env : Env) (eager : Bool) :
    ∀ {d : Nat} {e t : Expr}, (pureFns CheckMode.verified eager env).infer d e = .ok t →
      e.looseBVarsBounded 0 = true :=
  fun h => inferTypeCore_closed h

end ConLecheX86.Hand.Models.InferClosed

end
