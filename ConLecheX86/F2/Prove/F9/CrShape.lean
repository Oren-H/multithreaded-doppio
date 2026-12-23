import ConLecheX86.F2.Prove.F9.CrCuts
import ConLecheX86.Prove.F9.LpShape
import ConLecheX86.Prove.F9.LpModel
import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk

namespace ConLecheX86.F2.Prove.F9.Cr
open_if_ns ConLecheX86.Prove.F9.Cr ConLecheX86.Prove.F9 ConLecheX86.Prove

open ConLecheX86.Prove.F9.Lp (andA node_of_viewE viewE_of_node kidE_fvar kidE_app kidE_lam
  kidE_forallE kidE_letE kidE_proj)

def K1 : NodeE → Prop
  | .app .. | .lam .. | .forallE .. | .letE .. => True
  | _ => False

/-- A `let` (tag 8): the text reads a third child. -/
def isLet : NodeE → Bool
  | .letE .. => true
  | _ => false

/-! ## The tags -/

theorem fvar_of_tag {v : NodeE} (h : tagOf (.e v) = 2) : ∃ i ty, v = .fvar i ty := by
  cases v <;> simp [tagOf] at h ⊢

theorem proj_of_tag {v : NodeE} (h : tagOf (.e v) = 11) : ∃ sn i e, v = .proj sn i e := by
  cases v <;> simp [tagOf] at h ⊢

/-- A compound node that is neither an `fvar` (tag 2) nor a `proj` (tag 11) has a first child. -/
theorem k1_of_tag {v : NodeE} (hc : Compound v) (h2 : tagOf (.e v) ≠ 2) (h11 : tagOf (.e v) ≠ 11) : K1 v := by
  cases v <;> first | exact True.intro | exact False.elim hc | exact (h2 rfl).elim | exact (h11 rfl).elim

theorem isLet_eq (v : NodeE) : isLet v = (tagOf (.e v) == 8) := by
  cases v <;> rfl

/-- The words of a compound node: three, four for a `let` and a `proj`. -/
theorem words_ge {v : NodeE} (hc : Compound v) : 3 ≤ (Node.e v).words := by
  cases v <;> first | exact False.elim hc | exact Nat.le_refl _ | exact Nat.le_succ _

theorem compound_units {v : NodeE} (hc : Compound v) : (Node.e v).units = 2 * (Node.e v).words := by
  cases v <;> first | exact False.elim hc | rfl

theorem words_let {v : NodeE} (hk : isLet v = true) : 4 ≤ (Node.e v).words := by
  cases v <;> first | exact Bool.noConfusion hk | exact Nat.le_refl _

/-! ## Helpers -/

/-- A projection's structure-name handle is a live NAME node below the node. -/
theorem proj_name {st : Store} (hwf : st.WF) {h sn e : Handle} {i : Nat}
    (hv : st.node? h = some (.e (.proj sn i e))) : sn < h ∧ ∃ w, st.node? sn = some (.n w) := by
  have hve : st.viewE? h = some (.proj sn i e) := viewE_of_node hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 (ConLecheX86.Link.decodeE_isSome_of_view hwf hve)
  have hE' := hE
  rw [ConLecheX86.Link.decodeE_of_view hwf hve] at hE'
  obtain ⟨N, PE, -, -, rfl⟩ := ConLecheX86.Link.opt2_eq_some.mp hE'
  obtain ⟨nh, eh, hv2, hn, -, hdn, -⟩ := ConLecheX86.Link.decodeE_proj_inv hE
  rw [hve] at hv2
  cases hv2
  obtain ⟨w, -, hw⟩ := ConLecheX86.Prove.F10.B3.node_of_decodeN hdn
  exact ⟨hn, w, hw⟩

/-- An fvar's index fits in 32 bits (`Node.fits`). -/
theorem fvar_idx_lt {st : Store} (hwf : st.WF) {h i ty : Handle}
    (hv : st.node? h = some (.e (.fvar i ty))) : i < 2 ^ 32 := by
  obtain ⟨ent, hent, he⟩ := node?_eq_some hv
  have hf := hwf.fits h ent hent
  rw [he] at hf
  exact of_decide_eq_true hf

/-! ## The children the text reads -/

theorem rd_fields2 {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) : FieldsOK2 us h v := by
  obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
  exact (har.node h ent hent).2

theorem kid1_read {st : Store} {us : List (BitVec 32)} (hwf : st.WF) (har : ArenaOK2 st us) {h : Handle}
    {v : NodeE} (hv : st.node? h = some (.e v)) (hc : Compound v) (hk : K1 v) :
    us.getD (h + 2) 0#32 = BitVec.ofNat 32 (kid1 v) ∧ kid1 v < h ∧
      ∃ w, st.node? (kid1 v) = some (.e w) := by
  have hb := handle_bounds hwf hv
  rcases v with _ | _ | _ | _ | _ | _ | _ | ⟨t, w, b⟩ | _ | _ | _
  all_goals first | exact False.elim hk | exact False.elim hc | skip
  obtain ⟨h1, h2, -, ⟨x1, hx1⟩, -, -⟩ := kidE_letE hwf hv
  have hf : u64At us (h + 2) = pack t w ∧ u64At us (h + 6) = pack b 0 := rd_fields2 har hv
  exact ⟨(u64At_pack hf.1 (Nat.lt_trans h1 hb.2) (Nat.lt_trans h2 hb.2)).1, h1, x1, node_of_viewE hx1⟩

/-- **A `proj`'s structure name** (`movl 8(%r15,%rbp,4),%edi` at `cr_go__proj`): unit `h + 2`, the low half of
word 1, a live NAME node below `h`. -/
theorem kid1_read_proj {st : Store} {us : List (BitVec 32)} (hwf : st.WF) (har : ArenaOK2 st us) {h : Handle}
    {v : NodeE} (hv : st.node? h = some (.e v)) (ht : tagOf (.e v) = 11) :
    us.getD (h + 2) 0#32 = BitVec.ofNat 32 (kid1 v) ∧ kid1 v < h ∧
      ∃ w, st.node? (kid1 v) = some (.n w) := by
  have hb := handle_bounds hwf hv
  obtain ⟨sn, i, e, rfl⟩ := proj_of_tag ht
  obtain ⟨h1, hn⟩ := proj_name hwf hv
  obtain ⟨h2, -⟩ := kidE_proj hwf hv
  have hf : u64At us (h + 2) = pack sn e ∧ u64At us (h + 6) = BitVec.ofNat 64 i := rd_fields2 har hv
  exact ⟨(u64At_pack hf.1 (Nat.lt_trans h1 hb.2) (Nat.lt_trans h2 hb.2)).1, h1, hn⟩

/-- **The second child** (`movl 12(%r15,%rbp,4),%edi` at `cr_go__second`): unit `h + 3`, the high half of word 1
(`fvar`, `letE`, `proj`). -/
theorem kid2_read {st : Store} {us : List (BitVec 32)} (hwf : st.WF) (har : ArenaOK2 st us) {h : Handle}
    {v : NodeE} (hv : st.node? h = some (.e v)) (hc : Compound v) :
    us.getD (h + 3) 0#32 = BitVec.ofNat 32 (kid2 v) ∧ kid2 v < h ∧
      ∃ w, st.node? (kid2 v) = some (.e w) := by
  have hb := handle_bounds hwf hv
  rcases v with _ | ⟨i, ty⟩ | _ | _ | _ | _ | _ | ⟨t, w, b⟩ | _ | _ | ⟨sn, i, e⟩
  all_goals first | exact False.elim hc | skip
  · obtain ⟨h2, ⟨x2, hx2⟩⟩ := kidE_fvar hwf hv
    have hf : u64At us (h + 2) = pack i ty := rd_fields2 har hv
    exact ⟨(u64At_pack hf (fvar_idx_lt hwf hv) (Nat.lt_trans h2 hb.2)).2, h2, x2, node_of_viewE hx2⟩
  · obtain ⟨h1, h2, -, -, ⟨x2, hx2⟩, -⟩ := kidE_letE hwf hv
    have hf : u64At us (h + 2) = pack t w ∧ u64At us (h + 6) = pack b 0 := rd_fields2 har hv
    exact ⟨(u64At_pack hf.1 (Nat.lt_trans h1 hb.2) (Nat.lt_trans h2 hb.2)).2, h2, x2, node_of_viewE hx2⟩
  · obtain ⟨h2, ⟨x2, hx2⟩⟩ := kidE_proj hwf hv
    have h1 := (proj_name hwf hv).1
    have hf : u64At us (h + 2) = pack sn e ∧ u64At us (h + 6) = BitVec.ofNat 64 i := rd_fields2 har hv
    exact ⟨(u64At_pack hf.1 (Nat.lt_trans h1 hb.2) (Nat.lt_trans h2 hb.2)).2, h2, x2, node_of_viewE hx2⟩

/-- **A `let`'s body** (`movl 24(%r15,%rbp,4),%edi`): unit `h + 6`, the low half of word 3. -/
theorem kid3_read {st : Store} {us : List (BitVec 32)} (hwf : st.WF) (har : ArenaOK2 st us) {h : Handle}
    {v : NodeE} (hv : st.node? h = some (.e v)) (hk : isLet v = true) :
    us.getD (h + 6) 0#32 = BitVec.ofNat 32 (kid3 v) ∧ kid3 v < h ∧
      ∃ w, st.node? (kid3 v) = some (.e w) := by
  have hb := handle_bounds hwf hv
  rcases v with _ | _ | _ | _ | _ | _ | _ | ⟨t, w, b⟩ | _ | _ | _
  all_goals first | exact Bool.noConfusion hk | skip
  obtain ⟨-, -, h3, -, -, ⟨x3, hx3⟩⟩ := kidE_letE hwf hv
  have hf : u64At us (h + 2) = pack t w ∧ u64At us (h + 6) = pack b 0 := rd_fields2 har hv
  exact ⟨(u64At_pack hf.2 (Nat.lt_trans h3 hb.2) (by decide)).1, h3, x3, node_of_viewE hx3⟩

theorem kid1_read3 {st : Store} {us : List (BitVec 32)} (hwf : st.WF) (har : ArenaOK2 st us) {h : Handle}
    {v : NodeE} (hv : st.node? h = some (.e v)) (hc : Compound3 v) :
    us.getD (h + 1) 0#32 = BitVec.ofNat 32 (kid1 v) ∧ kid1 v < h ∧
      ∃ w, st.node? (kid1 v) = some (.e w) := by
  rcases v with _ | _ | _ | _ | ⟨f, a⟩ | ⟨t, b⟩ | ⟨t, b⟩ | _ | _ | _ | _
  all_goals first | exact False.elim hc | skip
  · obtain ⟨h1, -, ⟨x1, hx1⟩, -⟩ := kidE_app hwf hv
    exact ⟨(rd_fields2 har hv).1, h1, x1, node_of_viewE hx1⟩
  · obtain ⟨h1, -, ⟨x1, hx1⟩, -⟩ := kidE_lam hwf hv
    exact ⟨(rd_fields2 har hv).1, h1, x1, node_of_viewE hx1⟩
  · obtain ⟨h1, -, ⟨x1, hx1⟩, -⟩ := kidE_forallE hwf hv
    exact ⟨(rd_fields2 har hv).1, h1, x1, node_of_viewE hx1⟩

theorem kid2_read3 {st : Store} {us : List (BitVec 32)} (hwf : st.WF) (har : ArenaOK2 st us) {h : Handle}
    {v : NodeE} (hv : st.node? h = some (.e v)) (hc : Compound3 v) :
    us.getD (h + 2) 0#32 = BitVec.ofNat 32 (kid2 v) ∧ kid2 v < h ∧
      ∃ w, st.node? (kid2 v) = some (.e w) := by
  rcases v with _ | _ | _ | _ | ⟨f, a⟩ | ⟨t, b⟩ | ⟨t, b⟩ | _ | _ | _ | _
  all_goals first | exact False.elim hc | skip
  · obtain ⟨-, h2, -, ⟨x2, hx2⟩⟩ := kidE_app hwf hv
    exact ⟨(rd_fields2 har hv).2, h2, x2, node_of_viewE hx2⟩
  · obtain ⟨-, h2, -, ⟨x2, hx2⟩⟩ := kidE_lam hwf hv
    exact ⟨(rd_fields2 har hv).2, h2, x2, node_of_viewE hx2⟩
  · obtain ⟨-, h2, -, ⟨x2, hx2⟩⟩ := kidE_forallE hwf hv
    exact ⟨(rd_fields2 har hv).2, h2, x2, node_of_viewE hx2⟩

/-- A 12-byte node's answer: both children. -/
theorem step_c3 {st : Store} {V : EnvV} {ln : Bool} {ls : Bool × Bool} {ans : Handle → Option Bool} {v : NodeE}
    (hc : Compound3 v) : stepC st V ln ls ans v = andA (ans (kid1 v)) (ans (kid2 v)) := by
  cases v <;> first | exact False.elim hc | rfl

/-! ## The answer, split the way the text runs -/

/-- A node with a first child: the first child's answer, then the rest (`app`, `lam`, `forallE`, `letE`). -/
theorem step_k1 {st : Store} {V : EnvV} {ln : Bool} {ls : Bool × Bool} {ans : Handle → Option Bool} {v : NodeE} (hk : K1 v) :
    stepC st V ln ls ans v = andA (ans (kid1 v)) (rest2 ans v) := by
  cases v <;> first | exact False.elim hk | rfl

/-- An `fvar`: its type's answer (the second child). -/
theorem step_fvar {st : Store} {V : EnvV} {ln : Bool} {ls : Bool × Bool} {ans : Handle → Option Bool} {v : NodeE}
    (ht : tagOf (.e v) = 2) : stepC st V ln ls ans v = rest2 ans v := by
  obtain ⟨_, _, rfl⟩ := fvar_of_tag ht
  rfl

/-- A `proj`: the structure name is found, then the second child's answer. -/
theorem step_proj {st : Store} {V : EnvV} {ln : Bool} {ls : Bool × Bool} {ans : Handle → Option Bool} {v : NodeE}
    (ht : tagOf (.e v) = 11) :
    stepC st V ln ls ans v = if findB st V (kid1 v) then rest2 ans v else some false := by
  obtain ⟨_, _, _, rfl⟩ := proj_of_tag ht
  rfl

/-- The rest at `cr_go__second`: the second child, then a `let`'s body. -/
theorem rest2_eq (ans : Handle → Option Bool) (v : NodeE) :
    rest2 ans v = andA (ans (kid2 v)) (if isLet v then ans (kid3 v) else some true) := by
  cases v <;> first | rfl | exact (ConLecheX86.Prove.F9.Lp.andA_some_true _).symm

end ConLecheX86.F2.Prove.F9.Cr
