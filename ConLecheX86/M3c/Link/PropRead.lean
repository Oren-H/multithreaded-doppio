module

public import ConLecheX86.M3c.Link.Readers
public import ConLecheX86.M3c.Link.PropPW

@[expose] public section

namespace ConLecheX86.Link.M3c

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link Std.WP

variable {P env : Env} {fe : EnvV} {s₀ : RState}

theorem proofPWLH_step {a : H} {A : Expr} (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A) :
    Step P env fe s₀ (proofPWLH fe a) (fun o _ => o = proofPW env.find? env.findTable? A) :=
  step_of_runs (proofPWLH_spec hs ha)

end ConLecheX86.Link.M3c
