import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.M3b.Runs
import X86WP.Policy

open Kraken.X64

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

namespace ConLecheX86.F2.Roots

local macro "hom" : tactic => `(tactic| ((try simp only [ConLecheX86.Model.Handle] at *); omega))

/-! ## Facts used below -/

/-! ## `Cap16.GoLeaf.intern_keeps` -/

theorem Prove.Cap16.GoLeaf.intern_keeps2 :
    ∀ {st st' : ConLecheX86.Model.Store} {v : ConLecheX86.Model.Node} {h : ConLecheX86.Model.Handle},
      st.intern2 v = some (h, st') → ∀ {k : ConLecheX86.Model.Handle}, k < st.top → st'.nodes[k]? = st.nodes[k]? := by
  intro st st' v h hi k hk
  rcases ConLecheX86.Link.intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · rfl
  · have hp := top_le_place st.top v
    rw [ConLecheX86.Link.addNode2_nodes, ite_eq_right_iff.mpr (fun h => absurd h (by hom))]

/-! ## `F11.Replace.RfvAux.intern_found` (F11 RfvPolicy; 11 theorems alone, 67 wait) -/

theorem Prove.Nat.Binop.mk_selfC2 {st : ConLecheX86.Model.Store} {h n : Nat} (hn64 : n < 2 ^ 64) (hwf : st.WF)
    (hn : st.node? h = some (ConLecheX86.Model.Node.e (ConLecheX86.Model.NodeE.natLit n))) :
    st.mkNatLitC2 n = some (h, st) := by
  rw [mkNatLitC2_small hn64]
  unfold Store.mkNatLit2 Store.internE2 Store.intern2
  rw [(hwf.index _ _).mpr hn]

end ConLecheX86.F2.Roots
