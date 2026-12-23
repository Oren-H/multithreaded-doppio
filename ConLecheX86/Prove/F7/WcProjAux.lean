import ConLecheX86.Prove.F7.WcR2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLeche

set_option linter.unusedSimpArgs false

namespace ConLecheX86.Prove.F7.WhnfCore.ProjAux

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore

/-- A live `proj` node's index fits 64 bits (the machine's field limit, `Node.fits`). -/
theorem proj_fit {st : Store} (hwf : st.WF) {h sn i pe : Nat} (hv : st.viewE? h = some (.proj sn i pe)) :
    i < 2 ^ 64 := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  have := hwf.fits h ent hent
  rw [hev] at this
  simpa [Node.fits] using this

/-- A live `proj` node's structure name decodes (the store's `decodes`: `decodeE` of a `proj` asks `decodeN sn`). -/
theorem proj_name {st : Store} (hwf : st.WF) {h sn i pe : Nat} (hv : st.viewE? h = some (.proj sn i pe)) :
    (st.decodeN sn).isSome := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  have hd := hwf.decodes h ent hent
  rw [hev] at hd
  change (st.decodeE h).isSome at hd
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  rw [Store.decodeE.eq_def, hv] at hE
  simp only at hE
  split at hE
  · obtain ⟨Nn, X, hN, hX, -⟩ := ConLecheX86.Link.opt2_eq_some.mp hE
    rw [(ConLecheX86.Link.below_eq_some.mp hN).2]; rfl
  · cases hE

section ModelProj
variable {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {c : Bool} {mf : Nat} {P : List Handle} {cur : Handle}
  {σ : RState}

end ModelProj

end ConLecheX86.Prove.F7.WhnfCore.ProjAux
