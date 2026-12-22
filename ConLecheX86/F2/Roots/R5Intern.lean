import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.M3b.Runs
import X86WP.Policy

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

namespace ConLecheX86.F2.Roots

local macro "hom" : tactic => `(tactic| ((try simp only [ConLecheX86.Model.Handle] at *); omega))

/-! ## Facts used below -/

/-- A node `internC2` finds or adds fits the machine's fields. -/
theorem internC2_fits {st st' : ConLecheX86.Model.Store} (hwf : st.WF) {v : ConLecheX86.Model.Node}
    {h : ConLecheX86.Model.Handle} (hi : st.internC2 v = some (h, st')) : v.fits = true := by
  rcases internC2_cases hi with ⟨hx, -⟩ | ⟨-, hf, -⟩
  · obtain ⟨ent, he, hen⟩ := ConLecheX86.Prove.Store.node?_eq_some ((hwf.index v h).mp hx)
    have := hwf.fits h ent he
    rw [hen] at this; exact this
  · exact hf

/-! ## `Cap16.GoLeaf.intern_keeps` -/

/-- Image over `internC2`: TRUE (found: the store or its pad, whose nodes are the old ones; added at
`placeU st.top v ≥ st.top`). -/
theorem Prove.Cap16.GoLeaf.intern_keepsC2 :
    ∀ {st st' : ConLecheX86.Model.Store} {v : ConLecheX86.Model.Node} {h : ConLecheX86.Model.Handle},
      st.internC2 v = some (h, st') → ∀ {k : ConLecheX86.Model.Handle}, k < st.top → st'.nodes[k]? = st.nodes[k]? := by
  intro st st' v h hi k hk
  rcases internC2_cases hi with ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩⟩ | ⟨_, _, _, _, rfl⟩
  · rfl
  · rfl
  · have hp := top_le_place st.top v
    rw [ConLecheX86.Link.addNode2_nodes, ite_eq_right_iff.mpr (fun h => absurd h (by hom))]

theorem Prove.Cap16.GoLeaf.intern_keeps2 :
    ∀ {st st' : ConLecheX86.Model.Store} {v : ConLecheX86.Model.Node} {h : ConLecheX86.Model.Handle},
      st.intern2 v = some (h, st') → ∀ {k : ConLecheX86.Model.Handle}, k < st.top → st'.nodes[k]? = st.nodes[k]? := by
  intro st st' v h hi k hk
  rcases ConLecheX86.Link.intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · rfl
  · have hp := top_le_place st.top v
    rw [ConLecheX86.Link.addNode2_nodes, ite_eq_right_iff.mpr (fun h => absurd h (by hom))]

/-! ## `F11.Replace.RfvAux.intern_found` (F11 RfvPolicy; 11 theorems alone, 67 wait) -/

/-! ## `F7.M2c.RegionD.intern_decl` (7 wait) -/

/-! ## `Env.InstallQuot.rc_intern_node` (4 wait), `rc_intern_lt` (3 wait) -/

/-! ## `F9.PinsC.ReducePin.rpid_intern_node` (8 wait), `PinsC16.Entry.ArmLvl.intern_node` (7 wait) -/

/-- Image of `F7.Infer.Body.LetIO.fvar_lt_of_mkE` (11 wait): TRUE (the node fits: found nodes fit by `WF`). -/
theorem Prove.F7.Infer.Body.LetIO.fvar_lt_of_mkEC2 :
    ∀ {σ σ' : ConLecheX86.Model.RState} {d : Nat} {ty r : ConLecheX86.Model.Handle},
      σ.store.WF → ConLecheX86.Model.mkEF2 (ConLecheX86.Model.NodeE.fvar d ty) σ = Except.ok (r, σ') →
        d < 2 ^ 32 := by
  intro σ σ' d ty r hwf h
  obtain ⟨st', hi, _⟩ := ConLecheX86.Link.liftW_ok.1 h
  have hfit : (Node.e (.fvar d ty)).fits = true := internC2_fits hwf hi
  exact of_decide_eq_true (hfit : decide (d < 2 ^ 32) = true)

/-- Image of `F7.Binders.mkFVar_fits` (5 wait): TRUE. -/
theorem Prove.F7.Binders.mkFVar_fitsC2 :
    ∀ {σ σ' : ConLecheX86.Model.RState} {D dom : Nat} {fv : ConLecheX86.Model.H},
      σ.store.WF → ConLecheX86.Model.M3c.mkFVarHF2 D dom σ = Except.ok (fv, σ') → D < 2 ^ 32 := by
  intro σ σ' D dom fv hwf h
  have h' : ConLecheX86.Model.mkEF2 (ConLecheX86.Model.NodeE.fvar D dom) σ = Except.ok (fv, σ') := h
  exact Prove.F7.Infer.Body.LetIO.fvar_lt_of_mkEC2 hwf h'

theorem Prove.Nat.Binop.mk_selfC2 {st : ConLecheX86.Model.Store} {h n : Nat} (hn64 : n < 2 ^ 64) (hwf : st.WF)
    (hn : st.node? h = some (ConLecheX86.Model.Node.e (ConLecheX86.Model.NodeE.natLit n))) :
    st.mkNatLitC2 n = some (h, st) := by
  rw [mkNatLitC2_small hn64]
  unfold Store.mkNatLit2 Store.internE2 Store.intern2
  rw [(hwf.index _ _).mpr hn]

end ConLecheX86.F2.Roots
