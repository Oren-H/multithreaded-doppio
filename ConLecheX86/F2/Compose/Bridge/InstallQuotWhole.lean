import ConLecheX86.Compose.Bridge.InstallQuotWhole
import ConLecheX86.F2.M4a.PinnedLink

open Kraken.X64

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms

namespace ConLecheX86.F2.Compose.Bridge.QuotWhole

theorem iq_nameNode {st : Store} {h : Handle} (hd : (st.decodeN h).isSome) : ∃ v, st.node? h = some (.n v) :=
  ConLecheX86.Compose.Bridge.QuotWhole.iq_nameNode hd

/-- The install's store step keeps every node (`setDecl`, `setLitRes`): `Store.Ext`. -/
theorem iq_ext_instStep (st : Store) (E : EnvT) (wk : Wk) (c : CInfoH) :
    st.Ext (ConLecheX86.Prove.Env.Block.instStep wk (st, E) c).1 :=
  ConLecheX86.Compose.Bridge.QuotWhole.iq_ext_instStep st E wk c

/-- `ConstantInfo.atLps` renames the level parameters only: the name stays. -/
theorem iq_atLps_name (ci : ConstantInfo) (ps : List Name) : (ci.atLps ps).name = ci.name :=
  ConLecheX86.Compose.Bridge.QuotWhole.iq_atLps_name ci ps

theorem iq_litNameH_false {st st1 : Store} {wk : Wk} {q : QuotKind} {cv : CValH} {c : CInfoH} (hw : st.WF2)
    (hq : quotAtHF2 st q cv = some (c, st1)) (hwk : WkOK st1 wk) : litNameH wk c.cv.name = false := by
  simp only [quotAtHF2, ConLecheX86.Link.obind_eq_some] at hq
  obtain ⟨b, -, ps, -, hi⟩ := hq
  have hd := ConLecheX86.Link.NatPins.decCI_name (ConLecheX86.F2.Link.internCIT_spec hw hi).2.2
  rw [iq_atLps_name] at hd
  have hne : ∀ k : WkN, (quotPinOf b q).name ≠ k.name → (c.cv.name == wk.get k) = false := by
    intro k hk
    cases he : (c.cv.name == wk.get k) with
    | false => rfl
    | true =>
      exfalso
      have h2 := hwk k
      rw [← beq_iff_eq.mp he, hd] at h2
      exact hk (Option.some.inj h2)
  have h : ∀ k ∈ ConLecheX86.Prove.View.natWk ++ ConLecheX86.Prove.View.byteWk ++ ConLecheX86.Prove.View.strWk,
      (c.cv.name == wk.get k) = false := by
    intro k hk
    apply hne
    simp only [ConLecheX86.Prove.View.natWk, ConLecheX86.Prove.View.byteWk, ConLecheX86.Prove.View.strWk, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases b <;> cases q <;> decide
  unfold litNameH nameIs
  simp only [h .natName (by decide), h .natZeroName (by decide), h .natSuccName (by decide),
    h .byteArrayName (by decide), h .byteArrayMkName (by decide), h .arrayName (by decide),
    h .arrayMkName (by decide), h .uint8Name (by decide), h .uint8OfNatName (by decide),
    h .listName (by decide), h .listNilName (by decide), h .listConsName (by decide),
    h .stringName (by decide), h .stringOfByteArrayName (by decide), h .charOfNatName (by decide), Bool.or_self]

end ConLecheX86.F2.Compose.Bridge.QuotWhole
