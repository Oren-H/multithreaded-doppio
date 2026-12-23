import ConLecheX86.FlushCone.Cap16.PromoteGo
import ConLecheX86.M1.LinkHC
import ConLecheX86.M1.LinkInternAux

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Link

set_option linter.unusedVariables false

namespace ConLecheX86.Prove.Cap16.TopCanon74

/-- **Canonicity.** `h1` is `h`'s promotion into `st1`, `h2` its promotion into a later `st2` (`st1 ≤ st2`, both
read against the same store `st0`). If `h` is a node of `st0` and `st2` is well formed, then `h1 = h2`. -/
theorem agree_canon {st0 st1 st2 : Store} {h h1 h2 : Handle} {v : Node}
    (hwf0 : st0.WF) (hn : st0.node? h = some v) (hwf2 : st2.WF) (hx : Store.Ext st1 st2)
    (ha1 : ConLecheX86.Cap16.denoteAgree st0 st1 h h1)
    (ha2 : ConLecheX86.Cap16.denoteAgree st0 st2 h h2) : h1 = h2 := by
  have hd := hwf0.decodes_node hn
  obtain ⟨aE, aL, aLs, aN, aS, aB⟩ := ha1
  obtain ⟨bE, bL, bLs, bN, bS, bB⟩ := ha2
  cases v with
  | e _ =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hd
    rw [hy] at aE bE
    exact decodeE_inj hwf2 (decodeE_ext hx aE) bE
  | l _ =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hd
    rw [hy] at aL bL
    exact decodeL_inj hwf2 (decodeL_ext hx aL) bL
  | ls _ =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hd
    rw [hy] at aLs bLs
    exact decodeLs_inj hwf2 (decodeLs_ext hx aLs) bLs
  | n _ =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hd
    rw [hy] at aN bN
    exact decodeN_inj hwf2 (decodeN_ext hx aN) bN
  | s y =>
    have hy : st0.decodeS h = some y := by
      simp only [Store.decodeS, Store.viewS?, hn]
    rw [hy] at aS bS
    exact decodeS_inj hwf2 (decodeS_ext hx aS) bS
  | bs y =>
    have hy : st0.decodeB h = some y := by
      simp only [Store.decodeB, Store.viewB?, hn]
    rw [hy] at aB bB
    exact decodeB_inj hwf2 (decodeB_ext hx aB) bB

theorem promoted_canon {src st1 st1' st2 : Store} {sb h h1 h2 : Handle} {v : Node}
    (hwf0 : src.WF) (hn : src.node? h = some v) (hx : Store.Ext st1 st1')
    (ha1 : ConLecheX86.Cap16.denoteAgree src st1 h h1)
    (hp : ConLecheX86.Prove.Cap16.Promoted src st1' st2 sb h h2) : h1 = h2 :=
  agree_canon hwf0 hn hp.wf (hx.trans hp.ext) ha1 hp.agree

end ConLecheX86.Prove.Cap16.TopCanon74
