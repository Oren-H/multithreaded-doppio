import ConLecheX86.Prove.F11.Nest.PiChainBound
import ConLecheX86.M4b.Proof.Facts.ExprOps
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.Prove.F7.Knot

open Kraken.X64

namespace ConLecheX86.Prove.F11.Nest.PiChainRun

open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Link ConLecheX86.Link.Ind.Facts
open ConLecheX86.Prove.F11.Nest.PiChainBound (stripPis_lt)

/-- **Any context**: a run of `stripPis n h` that answers `some` from a well-formed store, `h` decoding, has
`3 * n < 2^32`. -/
theorem stripPis_run_lt_gen {σ : Type} [IndCtx σ] {n : Nat} {s s' : σ} {h : Handle}
    {p : List Handle × Handle} (hwf : (IndCtx.store s).WF) (hd : ((IndCtx.store s).decodeE h).isSome)
    (hr : (Ind.stripPis n h : AM σ _) s = .ok (some p, s')) : 3 * n < 2 ^ 32 := by
  obtain ⟨-, hrel⟩ := ExprOpsAux.stripPis_run n hwf hr
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨xs, x, -, -, hq⟩ := ExprOpsAux.denoteBP_some (hrel E hE)
  exact stripPis_lt hwf hE hq

end ConLecheX86.Prove.F11.Nest.PiChainRun
