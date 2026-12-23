import ConLecheX86.Prove.F11.Nest.PiChainRun
import ConLecheX86.Prove.F11.Nest.PiChainBound
import ConLecheX86.M4b.Proof.Facts.ExprOps
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Prove.F11.Nest.PiChainRun
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Link ConLecheX86.Link.Ind.Facts
open ConLecheX86.Prove.F11.Nest.PiChainBound (stripPis_lt)

/-- **On the knot's state** (`RState`, the tier's context `T.I`), with the handle live: the form
`ib_check_tele`'s proof holds at the strip. -/
theorem stripPis_run_lt (T : F2.Prove.F11.TierI) {n : Nat} {h : Handle} {σ1 σ2 : RState}
    {p : List Handle × Handle} (hwf : σ1.store.WF) (hl : ConLecheX86.Prove.F7.LiveE σ1.store h)
    (hs : @Ind.stripPis RState T.I n h σ1 = .ok (some p, σ2)) : 3 * n < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  have hwfI : (@IndCtx.store RState T.I σ1).WF := by rw [T.store_eq]; exact hwf
  have hdI : ((@IndCtx.store RState T.I σ1).decodeE h).isSome := by
    rw [T.store_eq]; exact decodeE_isSome_of_view hwf hv
  exact @ConLecheX86.Prove.F11.Nest.PiChainRun.stripPis_run_lt_gen RState T.I n σ1 σ2 h p hwfI hdI hs

end ConLecheX86.F2.Prove.F11.Nest.PiChainRun
