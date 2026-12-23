import ConLecheX86.Prove.F9.UcFacts
import ConLecheX86.Prove.F9.LpShape
import ConLecheX86.Prove.F10.B3Read

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F9.Lp (kid1_read kid2_read kid3_read)

namespace ConLecheX86.Prove.F9.Uc

/-! ## 1. `uc_go`'s children are `lp_go`'s on `uc_go`'s family -/

/-! ## 2. The reads -/

theorem proj_name_lt {st : Store} (hwf : st.WF) {h sn e : Handle} {i : Nat}
    (hv : st.node? h = some (.e (.proj sn i e))) : sn < h := by
  have hve : st.viewE? h = some (.proj sn i e) := ConLecheX86.Link.viewE_of_node hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 (ConLecheX86.Link.decodeE_isSome_of_view hwf hve)
  have hE' := hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hve] at hE'
  obtain ⟨N, PE, -, -, rfl⟩ := ConLecheX86.Link.opt2_eq_some.mp hE'
  obtain ⟨nh, eh, hv2, hn, -, -, -⟩ := ConLecheX86.Link.decodeE_proj_inv hE
  rw [hve] at hv2
  cases hv2
  exact hn

/-! ## 3. Every child `uc_go` calls is an expression node -/

theorem kid1_nodeE {st : Store} (hwf : st.WF) {h : Handle} {v : Node} (hv : st.node? h = some v) (hk : K1 v) :
    ∃ w, st.node? (kid1 v) = some (.e w) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_)
  all_goals first | exact False.elim hk | skip
  · obtain ⟨-, -, ⟨x, hx⟩, -⟩ := ConLecheX86.Prove.F9.Lp.kidE_app hwf hv
    exact ⟨x, ConLecheX86.Link.node?_of_viewE hx⟩
  · obtain ⟨-, -, ⟨x, hx⟩, -⟩ := ConLecheX86.Prove.F9.Lp.kidE_lam hwf hv
    exact ⟨x, ConLecheX86.Link.node?_of_viewE hx⟩
  · obtain ⟨-, -, ⟨x, hx⟩, -⟩ := ConLecheX86.Prove.F9.Lp.kidE_forallE hwf hv
    exact ⟨x, ConLecheX86.Link.node?_of_viewE hx⟩
  · obtain ⟨-, -, -, ⟨x, hx⟩, -, -⟩ := ConLecheX86.Prove.F9.Lp.kidE_letE hwf hv
    exact ⟨x, ConLecheX86.Link.node?_of_viewE hx⟩

theorem kid2_nodeE {st : Store} (hwf : st.WF) {h : Handle} {v : Node} (hv : st.node? h = some v)
    (hk : Compound v) : ∃ w, st.node? (kid2 v) = some (.e w) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_)
  all_goals first | exact False.elim hk | skip
  · obtain ⟨-, ⟨x, hx⟩⟩ := ConLecheX86.Prove.F9.Lp.kidE_fvar hwf hv
    exact ⟨x, ConLecheX86.Link.node?_of_viewE hx⟩
  · obtain ⟨-, -, -, ⟨x, hx⟩⟩ := ConLecheX86.Prove.F9.Lp.kidE_app hwf hv
    exact ⟨x, ConLecheX86.Link.node?_of_viewE hx⟩
  · obtain ⟨-, -, -, ⟨x, hx⟩⟩ := ConLecheX86.Prove.F9.Lp.kidE_lam hwf hv
    exact ⟨x, ConLecheX86.Link.node?_of_viewE hx⟩
  · obtain ⟨-, -, -, ⟨x, hx⟩⟩ := ConLecheX86.Prove.F9.Lp.kidE_forallE hwf hv
    exact ⟨x, ConLecheX86.Link.node?_of_viewE hx⟩
  · obtain ⟨-, -, -, -, ⟨x, hx⟩, -⟩ := ConLecheX86.Prove.F9.Lp.kidE_letE hwf hv
    exact ⟨x, ConLecheX86.Link.node?_of_viewE hx⟩
  · obtain ⟨-, ⟨x, hx⟩⟩ := ConLecheX86.Prove.F9.Lp.kidE_proj hwf hv
    exact ⟨x, ConLecheX86.Link.node?_of_viewE hx⟩

theorem kid3_nodeE {st : Store} (hwf : st.WF) {h : Handle} {v : Node} (hv : st.node? h = some v)
    (hk : isLet v = true) : ∃ w, st.node? (kid3 v) = some (.e w) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_)
  all_goals first | exact Bool.noConfusion hk | skip
  obtain ⟨-, -, -, -, -, ⟨x, hx⟩⟩ := ConLecheX86.Prove.F9.Lp.kidE_letE hwf hv
  exact ⟨x, ConLecheX86.Link.node?_of_viewE hx⟩

end ConLecheX86.Prove.F9.Uc
