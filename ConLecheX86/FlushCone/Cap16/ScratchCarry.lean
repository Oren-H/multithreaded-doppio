import ConLecheX86.Prove.Store.GenView
import ConLecheX86.Prove.Env.Push

open Kraken.X64

set_option linter.unusedVariables false

set_option hygiene false in
/-- `omega` after unfolding the `Handle` abbreviation in the hypotheses. -/
macro "hom" : tactic => `(tactic| ((try delta Handle at *); omega))

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Cap16.Scratch

/-- The one-directional agreement survives any store extension (a maker call's `Ext`). -/
theorem srcAgree_ext {src st st' : Store} {sb : Nat}
    (hag : ∀ (h : Handle) (ent : Entry), h < sb → src.nodes[h]? = some ent → st.nodes[h]? = some ent)
    (hx : st.Ext st') :
    ∀ (h : Handle) (ent : Entry), h < sb → src.nodes[h]? = some ent → st'.nodes[h]? = some ent :=
  fun h ent hh he => hx.nodes h ent (hag h ent hh he)

end ConLecheX86.Prove.Cap16.Scratch
