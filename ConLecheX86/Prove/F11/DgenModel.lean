import ConLecheX86.M4b.BlockTail
import ConLecheX86.M4b.Ovl

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.Prove.F11.Dgen

section Monad

variable {σ : Type}

/-! ## The monad: a successful bind is a successful first step and a successful rest -/

end Monad

section Stages

variable {σ : Type} {I : IndCtx σ}

/-! ## S2: `classStreamRecs`' value -/

/-! ## S5: `classesNfs` keeps the classes, fills their table entries -/

/-! ## S6: `classesCtors`, one list per class -/

/-! ## S9, S10: the elimination level -/

/-! ## S14: `classRecTysOk`, one generated constant per recursor -/

end Stages

/-! ## S15, S17: the rule-less recursors pushed, and popped again -/

/-! ## S12: the prefix, `|params| + |slots|` binders -/

section Prefix

variable {σ : Type} {I : IndCtx σ}

end Prefix

end ConLecheX86.Prove.F11.Dgen
