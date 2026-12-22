module
public import ConLecheX86.M1.LinkRestrict

@[expose] public section

namespace ConLecheX86.Model.Cap16

open ConLecheX86.Model

variable {st st' : Store} {P : Handle}

/-- The node maps agree below `P`, as entries: `capPromote_keeps_low`'s first conjunct, with handle `0`
included (under `Store.WF` no entry lies there). -/
def NodesAgree (st st' : Store) (P : Handle) : Prop :=
  ∀ h : Handle, h < P → st'.nodes[h]? = st.nodes[h]?

theorem nodes_zero (W : Store.WF st) : st.nodes[0]? = none := by
  cases hn : st.nodes[0]? with
  | none => rfl
  | some ent =>
    have h1 : 1 ≤ (0 : Handle) := (W.span 0 ent hn).1
    exact absurd h1 (by simp)

/-- The `1 <= h` form of that conjunct gives `NodesAgree` when both stores are well formed. -/
theorem nodesAgree_of_pos (W : Store.WF st) (W' : Store.WF st')
    (h : ∀ k : Handle, 1 ≤ k → k < P → st'.nodes[k]? = st.nodes[k]?) : NodesAgree st st' P := by
  intro k hk
  match k with
  | 0 => rw [nodes_zero W, nodes_zero W']
  | (n + 1) => exact h (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) hk

theorem node_congr (hag : NodesAgree st st' P) {h : Handle} (hh : h < P) :
    st'.node? h = st.node? h := by
  simp [Store.node?, hag h hh]

/-! ## The five decoders on the prefix, as instances of `ConLecheX86.Link`'s congruence -/

private theorem nodeK (hag : NodesAgree st st' P) :
    ∀ k : Handle, (fun h => decide (h < P)) k = true → st'.node? k = st.node? k := by
  intro k hk
  exact node_congr hag (by simpa using hk)

theorem decodeS_below (hag : NodesAgree st st' P) {h : Handle} (hh : h < P) :
    st'.decodeS h = st.decodeS h :=
  ConLecheX86.Link.decodeS_congr (K := fun h => decide (h < P)) (nodeK hag) (by simpa using hh)

theorem decodeB_below (hag : NodesAgree st st' P) {h : Handle} (hh : h < P) :
    st'.decodeB h = st.decodeB h :=
  ConLecheX86.Link.decodeB_congr (K := fun h => decide (h < P)) (nodeK hag) (by simpa using hh)

theorem decodeN_below (hwf : st.WF) (hag : NodesAgree st st' P) {h : Handle} (hh : h < P) :
    st'.decodeN h = st.decodeN h :=
  ConLecheX86.Link.decodeN_congr hwf (ConLecheX86.Link.childClosed_lt hwf P) (nodeK hag) h
    (by simpa using hh)

theorem decodeL_below (hwf : st.WF) (hag : NodesAgree st st' P) {h : Handle} (hh : h < P) :
    st'.decodeL h = st.decodeL h :=
  ConLecheX86.Link.decodeL_congr hwf (ConLecheX86.Link.childClosed_lt hwf P) (nodeK hag) h
    (by simpa using hh)

theorem decodeLs_below (hwf : st.WF) (hag : NodesAgree st st' P) {h : Handle} (hh : h < P) :
    st'.decodeLs h = st.decodeLs h :=
  ConLecheX86.Link.decodeLs_congr hwf (ConLecheX86.Link.childClosed_lt hwf P) (nodeK hag)
    (by simpa using hh)

theorem decodeE_below (hwf : st.WF) (hag : NodesAgree st st' P) {h : Handle} (hh : h < P) :
    st'.decodeE h = st.decodeE h :=
  ConLecheX86.Link.decodeE_congr hwf (ConLecheX86.Link.childClosed_lt hwf P) (nodeK hag) h
    (by simpa using hh)

end ConLecheX86.Model.Cap16
