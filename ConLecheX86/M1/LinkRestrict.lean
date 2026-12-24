module

public import ConLecheX86.M1.LinkIntern

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

/-! ## The definitions -/

/-- The store cut down to the handles of `K`, with the top `t` and the capacity `c`. -/
def _root_.ConLecheX86.Model.Store.restrict (st : Store) (K : Handle → Bool) (t c : Nat) : Store where
  nodes := st.nodes.filter (fun h _ => K h)
  index := st.index.filter (fun _ h => K h)
  top := t
  cap := c
  res := st.res.filter K
  decl := st.decl.filter (fun h _ => K h)
  natRes := st.natRes
  strRes := st.strRes
  ctx := st.ctx

/-- Every child of a node at a handle of `K` is in `K`. -/
def _root_.ConLecheX86.Model.Store.ChildClosed (st : Store) (K : Handle → Bool) : Prop :=
  ∀ (h : Handle) (v : Node), K h = true → st.node? h = some v → ∀ c ∈ v.kids, K c = true

/-! ## The fields of the restricted store -/

section Fields

variable (st : Store) (K : Handle → Bool) (t c : Nat)

theorem restrict_nodes (h : Handle) :
    (st.restrict K t c).nodes[h]? = if K h = true then st.nodes[h]? else none := by
  simp only [Store.restrict, Std.HashMap.getElem?_filter']
  cases hk : K h <;> cases st.nodes[h]? <;> simp [Option.filter]

theorem restrict_node? (h : Handle) :
    (st.restrict K t c).node? h = if K h = true then st.node? h else none := by
  unfold node?; rw [restrict_nodes]; split <;> rfl

theorem restrict_index (v : Node) :
    (st.restrict K t c).index[v]? = (st.index[v]?).filter K := by
  simp only [Store.restrict, Std.HashMap.getElem?_filter']

theorem restrict_resBit (g : Handle) :
    (st.restrict K t c).resBit g = (K g && st.resBit g) := by
  unfold resBit
  simp only [Store.restrict]
  cases h : (st.res.filter K).contains g <;> cases hk : K g <;> cases hm : st.res.contains g <;>
    simp_all [Std.HashSet.mem_filter]

theorem restrict_declOf (n : Handle) :
    (st.restrict K t c).declOf n = if K n = true then st.declOf n else 0 := by
  unfold declOf
  simp only [Store.restrict, Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_filter']
  cases hk : K n <;> cases st.decl[n]? <;> simp [Option.filter]

theorem restrict_top : (st.restrict K t c).top = t := rfl
theorem restrict_cap : (st.restrict K t c).cap = c := rfl
theorem restrict_natRes : (st.restrict K t c).natRes = st.natRes := rfl
theorem restrict_strRes : (st.restrict K t c).strRes = st.strRes := rfl

theorem restrict_hdrD {g : Handle} (hg : K g = true) : (st.restrict K t c).hdrD g = st.hdrD g := by
  unfold hdrD hdr?; rw [restrict_nodes, ite_eq_left hg]

end Fields

/-! ## Under `WF` every prefix is child-closed -/

theorem childClosed_lt {st : Store} (hwf : st.WF) (b : Nat) :
    st.ChildClosed (fun h => decide (h < b)) := by
  intro h v hK hn c hc
  have := hwf.kids_lt hn c hc
  simp only [decide_eq_true_eq] at hK ⊢
  homega

/-! ## Congruence: equal nodes on a child-closed set give equal decodes on it -/

section Congr

variable {st st' : Store} {K : Handle → Bool}

theorem decodeS_congr (hn : ∀ h, K h = true → st'.node? h = st.node? h) {h : Handle}
    (hK : K h = true) : st'.decodeS h = st.decodeS h := by
  unfold decodeS viewS?; rw [hn h hK]

theorem decodeB_congr (hn : ∀ h, K h = true → st'.node? h = st.node? h) {h : Handle}
    (hK : K h = true) : st'.decodeB h = st.decodeB h := by
  unfold decodeB viewB?; rw [hn h hK]

theorem viewE_congr (hn : ∀ h, K h = true → st'.node? h = st.node? h) {h : Handle}
    (hK : K h = true) : st'.viewE? h = st.viewE? h := by
  unfold viewE?; rw [hn h hK]

theorem viewL_congr (hn : ∀ h, K h = true → st'.node? h = st.node? h) {h : Handle}
    (hK : K h = true) : st'.viewL? h = st.viewL? h := by
  unfold viewL?; rw [hn h hK]

theorem viewLs_congr (hn : ∀ h, K h = true → st'.node? h = st.node? h) {h : Handle}
    (hK : K h = true) : st'.viewLs? h = st.viewLs? h := by
  unfold viewLs?; rw [hn h hK]

theorem viewN_congr (hn : ∀ h, K h = true → st'.node? h = st.node? h) {h : Handle}
    (hK : K h = true) : st'.viewN? h = st.viewN? h := by
  unfold viewN?; rw [hn h hK]

theorem decodeN_congr (hwf : st.WF) (hcl : st.ChildClosed K)
    (hn : ∀ h, K h = true → st'.node? h = st.node? h) :
    ∀ h, K h = true → st'.decodeN h = st.decodeN h := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro hK
    have hv' := viewN_congr hn hK
    cases hv : st.viewN? h with
    | none =>
      rw [hv] at hv'
      rw [Store.decodeN.eq_def st' h, Store.decodeN.eq_def st h, hv, hv']
    | some w =>
      rw [hv] at hv'
      have hnode := node?_of_viewN hv
      have hlt := hwf.kids_lt hnode
      have hkK := hcl h _ hK hnode
      rw [decodeN_view_lt hv hlt, decodeN_view_lt hv' hlt]
      cases w with
      | anonymous => rfl
      | str p x =>
        simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies,
          implies_true, and_true] at hlt hkK
        simp only [ih p hlt.1 hkK.1, decodeS_congr hn hkK.2]
      | num p k =>
        simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies,
          implies_true, and_true] at hlt hkK
        simp only [ih p hlt hkK]

theorem decodeL_congr (hwf : st.WF) (hcl : st.ChildClosed K)
    (hn : ∀ h, K h = true → st'.node? h = st.node? h) :
    ∀ h, K h = true → st'.decodeL h = st.decodeL h := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro hK
    have hv' := viewL_congr hn hK
    cases hv : st.viewL? h with
    | none =>
      rw [hv] at hv'
      rw [Store.decodeL.eq_def st' h, Store.decodeL.eq_def st h, hv, hv']
    | some w =>
      rw [hv] at hv'
      have hnode := node?_of_viewL hv
      have hlt := hwf.kids_lt hnode
      have hkK := hcl h _ hK hnode
      rw [decodeL_view_lt hv hlt, decodeL_view_lt hv' hlt]
      cases w with
      | zero => rfl
      | succ u =>
        simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies,
          implies_true, and_true] at hlt hkK
        simp only [ih u hlt hkK]
      | max u v =>
        simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies,
          implies_true, and_true] at hlt hkK
        simp only [ih u hlt.1 hkK.1, ih v hlt.2 hkK.2]
      | imax u v =>
        simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies,
          implies_true, and_true] at hlt hkK
        simp only [ih u hlt.1 hkK.1, ih v hlt.2 hkK.2]
      | param n =>
        simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies,
          implies_true, and_true] at hlt hkK
        simp only [decodeN_congr hwf hcl hn n hkK]

theorem decodeLList_congr (hwf : st.WF) (hcl : st.ChildClosed K)
    (hn : ∀ h, K h = true → st'.node? h = st.node? h) :
    ∀ (hs : List Handle), (∀ u ∈ hs, K u = true) → st'.decodeLList hs = st.decodeLList hs
  | [], _ => rfl
  | u :: hs, hk => by
    unfold decodeLList
    rw [decodeL_congr hwf hcl hn u (hk u (List.mem_cons_self ..)),
      decodeLList_congr hwf hcl hn hs (fun x hx => hk x (List.mem_cons_of_mem _ hx))]

theorem decodeLs_congr (hwf : st.WF) (hcl : st.ChildClosed K)
    (hn : ∀ h, K h = true → st'.node? h = st.node? h) {h : Handle} (hK : K h = true) :
    st'.decodeLs h = st.decodeLs h := by
  have hv' := viewLs_congr hn hK
  cases hv : st.viewLs? h with
  | none =>
    rw [hv] at hv'
    unfold decodeLs; rw [hv, hv']
  | some us =>
    rw [hv] at hv'
    have hnode := node?_of_viewLs hv
    have hlt := hwf.kids_lt hnode
    have hkK := hcl h _ hK hnode
    rw [decodeLs_view_lt hv hlt, decodeLs_view_lt hv' hlt]
    exact decodeLList_congr hwf hcl hn us hkK

theorem decodeE_congr (hwf : st.WF) (hcl : st.ChildClosed K)
    (hn : ∀ h, K h = true → st'.node? h = st.node? h) (hctx : st'.ctx = st.ctx) :
    ∀ h, K h = true → st'.decodeE h = st.decodeE h := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro hK
    have hv' := viewE_congr hn hK
    cases hv : st.viewE? h with
    | none =>
      rw [hv] at hv'
      rw [Store.decodeE.eq_def st' h, Store.decodeE.eq_def st h, hv, hv']
    | some w =>
      rw [hv] at hv'
      have hnode := node?_of_viewE hv
      have hlt := hwf.kids_lt hnode
      have hkK := hcl h _ hK hnode
      have hE : ∀ c ∈ (Node.e w).kids, st'.decodeE c = st.decodeE c :=
        fun c hc => ih c (hlt c hc) (hkK c hc)
      have hL : ∀ c ∈ (Node.e w).kids, st'.decodeL c = st.decodeL c :=
        fun c hc => decodeL_congr hwf hcl hn c (hkK c hc)
      have hLs : ∀ c ∈ (Node.e w).kids, st'.decodeLs c = st.decodeLs c :=
        fun c hc => decodeLs_congr hwf hcl hn (hkK c hc)
      have hN : ∀ c ∈ (Node.e w).kids, st'.decodeN c = st.decodeN c :=
        fun c hc => decodeN_congr hwf hcl hn c (hkK c hc)
      have hS : ∀ c ∈ (Node.e w).kids, st'.decodeS c = st.decodeS c :=
        fun c hc => decodeS_congr hn (hkK c hc)
      rw [decodeE_view_lt hv hlt, decodeE_view_lt hv' hlt]
      cases w
      case strLit x =>
        have hk := hkK (litKid x) (List.mem_singleton.2 rfl)
        simp only
        split
        · rename_i hm; rw [litKid_of_lt hm] at hk; rw [decodeS_congr hn hk]
        · rename_i hm; rw [litKid_of_le (Nat.not_lt.1 hm)] at hk; rw [decodeB_congr hn hk]
      all_goals
        simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies,
          implies_true, and_true] at hE hL hLs hN hS <;>
        simp only [hE, hL, hLs, hN, hS, hctx]

end Congr

/-! ## Agreement: the restricted store decodes as `st` on `K`, and not at all off `K` -/

section Agree

variable {st : Store} {K : Handle → Bool} {t c : Nat}

theorem restrict_node?_on {h : Handle} (hK : K h = true) :
    (st.restrict K t c).node? h = st.node? h := by
  rw [restrict_node?, ite_eq_left hK]

theorem restrict_decodeE (hwf : st.WF) (hcl : st.ChildClosed K) {h : Handle} (hK : K h = true) :
    (st.restrict K t c).decodeE h = st.decodeE h :=
  decodeE_congr hwf hcl (fun _ hg => restrict_node?_on hg) rfl h hK

theorem restrict_decodeL (hwf : st.WF) (hcl : st.ChildClosed K) {h : Handle} (hK : K h = true) :
    (st.restrict K t c).decodeL h = st.decodeL h :=
  decodeL_congr hwf hcl (fun _ hg => restrict_node?_on hg) h hK

theorem restrict_decodeLs (hwf : st.WF) (hcl : st.ChildClosed K) {h : Handle} (hK : K h = true) :
    (st.restrict K t c).decodeLs h = st.decodeLs h :=
  decodeLs_congr hwf hcl (fun _ hg => restrict_node?_on hg) hK

theorem restrict_decodeN (hwf : st.WF) (hcl : st.ChildClosed K) {h : Handle} (hK : K h = true) :
    (st.restrict K t c).decodeN h = st.decodeN h :=
  decodeN_congr hwf hcl (fun _ hg => restrict_node?_on hg) h hK

theorem restrict_decodeS {h : Handle} (hK : K h = true) :
    (st.restrict K t c).decodeS h = st.decodeS h :=
  decodeS_congr (fun _ hg => restrict_node?_on hg) hK

theorem restrict_decodeB {h : Handle} (hK : K h = true) :
    (st.restrict K t c).decodeB h = st.decodeB h :=
  decodeB_congr (fun _ hg => restrict_node?_on hg) hK

theorem restrict_decodeLit (hwf : st.WF) (hcl : st.ChildClosed K) {h : Handle} (hK : K h = true) :
    (st.restrict K t c).decodeLit h = st.decodeLit h := by
  unfold decodeLit; rw [restrict_decodeE hwf hcl hK]

theorem restrict_nodes_off {h : Handle} (hK : K h = false) :
    (st.restrict K t c).nodes[h]? = none := by
  rw [restrict_nodes, ite_eq_right (by simp [hK])]

theorem restrict_decodeE_off {h : Handle} (hK : K h = false) :
    (st.restrict K t c).decodeE h = none := decodeE_none (restrict_nodes_off hK)

theorem restrict_decodeL_off {h : Handle} (hK : K h = false) :
    (st.restrict K t c).decodeL h = none := decodeL_none (restrict_nodes_off hK)

theorem restrict_decodeLs_off {h : Handle} (hK : K h = false) :
    (st.restrict K t c).decodeLs h = none := decodeLs_none (restrict_nodes_off hK)

theorem restrict_decodeN_off {h : Handle} (hK : K h = false) :
    (st.restrict K t c).decodeN h = none := decodeN_none (restrict_nodes_off hK)

theorem restrict_decodeS_off {h : Handle} (hK : K h = false) :
    (st.restrict K t c).decodeS h = none := decodeS_none (restrict_nodes_off hK)

theorem restrict_decodeB_off {h : Handle} (hK : K h = false) :
    (st.restrict K t c).decodeB h = none := decodeB_none (restrict_nodes_off hK)

theorem restrict_decodes (hwf : st.WF) (hcl : st.ChildClosed K) {h : Handle} (hK : K h = true)
    (v : Node) : (st.restrict K t c).Decodes h v ↔ st.Decodes h v := by
  rcases v with (w|w|us|w|x|x) <;>
    simp only [Decodes, restrict_decodeE hwf hcl hK, restrict_decodeL hwf hcl hK,
      restrict_decodeLs hwf hcl hK, restrict_decodeN hwf hcl hK]

/-- The children's precondition of `intern` carries over to the restricted store when the children are
in `K`. -/
theorem restrict_kidsOK (hwf : st.WF) (hcl : st.ChildClosed K) {v : Node} (hk : st.KidsOK v)
    (hkK : ∀ x ∈ v.kids, K x = true) : (st.restrict K t c).KidsOK v := by
  rcases v with ((_|_|_|_|_|_|_|_|_|x|_)|(_|_|_|_|_)|us|(_|_|_)|x|x)
  case e.strLit =>
    have hK := hkK (litKid x) (List.mem_singleton.2 rfl)
    simp only [KidsOK] at hk ⊢
    split at hk
    · rename_i hm
      rw [litKid_of_lt hm] at hK
      rw [ite_eq_left hm, restrict_decodeS hK]; exact hk
    · rename_i hm
      rw [litKid_of_le (Nat.not_lt.1 hm)] at hK
      rw [ite_eq_right hm, restrict_decodeB hK]; exact hk
  all_goals
    simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] at hkK <;>
    simp only [KidsOK] at hk ⊢ <;>
    (try simp only [restrict_decodeE hwf hcl, restrict_decodeL hwf hcl, restrict_decodeLs hwf hcl,
      restrict_decodeN hwf hcl, restrict_decodeS, hkK, hk, and_self])
  intro u hu; rw [restrict_decodeL hwf hcl (hkK u hu)]; exact hk u hu

end Agree

/-! ## The restricted store is well formed -/

theorem restrict_WF {st : Store} (hwf : st.WF) {K : Handle → Bool} (hcl : st.ChildClosed K)
    {t c : Nat} (ht1 : 1 ≤ t) (htc : t ≤ c) (hc : c ≤ 2 ^ 32)
    (hend : ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → K h = true →
      h + ent.node.words ≤ t) :
    (st.restrict K t c).WF := by
  have hon : ∀ {h : Handle} {ent : Entry}, (st.restrict K t c).nodes[h]? = some ent →
      K h = true ∧ st.nodes[h]? = some ent := by
    intro h ent he
    rw [restrict_nodes] at he
    split at he
    · rename_i hK; exact ⟨hK, he⟩
    · cases he
  refine
    { top_pos := ht1, top_le := htc, cap_le := hc, span := ?_, apart := ?_, decodes := ?_,
      fits := ?_, hdr := ?_, index := ?_ }
  · intro h ent he
    obtain ⟨hK, he⟩ := hon he
    exact ⟨(hwf.span h ent he).1, hend h ent he hK⟩
  · intro h₁ e₁ h₂ e₂ he₁ he₂ hlt
    exact hwf.apart h₁ e₁ h₂ e₂ (hon he₁).2 (hon he₂).2 hlt
  · intro h ent he
    obtain ⟨hK, he⟩ := hon he
    exact (restrict_decodes hwf hcl hK ent.node).2 (hwf.decodes h ent he)
  · intro h ent he
    exact hwf.fits h ent (hon he).2
  · intro h ent he
    obtain ⟨hK, he⟩ := hon he
    have hn : st.node? h = some ent.node := by unfold node?; rw [he]; rfl
    have hkK := hcl h _ hK hn
    rw [hwf.hdr h ent he]
    exact (hdrOf_congr (fun x hx => restrict_hdrD st K t c (hkK x hx))).symm
  · intro v g
    rw [restrict_index, restrict_node?, Option.filter_eq_some_iff]
    by_cases hK : K g = true
    · rw [ite_eq_left hK, hwf.index]; simp [hK]
    · rw [ite_eq_right hK]; simp [hK]

/-- The prefix form: keep the handles below `b`, when no node straddles `b`. -/
theorem restrict_lt_WF {st : Store} (hwf : st.WF) {b t c : Nat}
    (hb : ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → h < b → h + ent.node.words ≤ b)
    (hbt : b ≤ t) (ht1 : 1 ≤ t) (htc : t ≤ c) (hc : c ≤ 2 ^ 32) :
    (st.restrict (fun h => decide (h < b)) t c).WF :=
  restrict_WF hwf (childClosed_lt hwf b) ht1 htc hc (fun h ent he hK => by
    have := hb h ent he (by simpa using hK)
    homega)

/-- The CUT AT `P` in three facts: the store kept below
`P` is `WF`, has `st`'s node below `P` and no node from `P` on. Step 1 keeps the machine's top: `t := st.top`,
`c := st.cap`. -/
theorem restrict_lt_cut {st : Store} (hwf : st.WF) {P t c : Nat}
    (hb : ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → h < P → h + ent.node.words ≤ P)
    (hPt : P ≤ t) (ht1 : 1 ≤ t) (htc : t ≤ c) (hc : c ≤ 2 ^ 32) :
    (st.restrict (fun h => decide (h < P)) t c).WF ∧
      (∀ h : Handle, h < P → (st.restrict (fun h => decide (h < P)) t c).node? h = st.node? h) ∧
      (∀ h : Handle, P ≤ h → (st.restrict (fun h => decide (h < P)) t c).node? h = none) := by
  refine ⟨restrict_lt_WF hwf hb hPt ht1 htc hc, fun h hh => ?_, fun h hh => ?_⟩
  · exact restrict_node?_on (by simpa using hh)
  · rw [restrict_node?, ite_eq_right (by simp; homega)]

/-! ## The top back at the scratch base: a restriction that keeps every node -/

/-- Keeping every node of a well formed store and moving its top up to `t` (and its capacity to `c`):
`WF` is kept, and so is every decode. -/
theorem retop_WF {st : Store} (hwf : st.WF) {t c : Nat} (ht : st.top ≤ t) (htc : t ≤ c)
    (hc : c ≤ 2 ^ 32) : (st.restrict (fun h => decide (h < st.top)) t c).WF :=
  restrict_lt_WF hwf (fun h ent he _ => (hwf.span h ent he).2) ht
    (Nat.le_trans hwf.top_pos ht) htc hc

theorem retop_node? {st : Store} (hwf : st.WF) (t c : Nat) (h : Handle) :
    (st.restrict (fun h => decide (h < st.top)) t c).node? h = st.node? h := by
  rw [restrict_node?]
  split
  · rfl
  · rename_i hK
    cases he : st.nodes[h]? with
    | none => exact (node_none he).symm
    | some ent => exact absurd (by simpa using hwf.lt_top he) hK

theorem retop_decodeE {st : Store} (hwf : st.WF) (t c : Nat) (h : Handle) :
    (st.restrict (fun h => decide (h < st.top)) t c).decodeE h = st.decodeE h :=
  decodeE_congr (K := fun _ => true) hwf (fun _ _ _ _ _ _ => rfl)
    (fun g _ => retop_node? hwf t c g) rfl h rfl

theorem retop_decodeL {st : Store} (hwf : st.WF) (t c : Nat) (h : Handle) :
    (st.restrict (fun h => decide (h < st.top)) t c).decodeL h = st.decodeL h :=
  decodeL_congr (K := fun _ => true) hwf (fun _ _ _ _ _ _ => rfl)
    (fun g _ => retop_node? hwf t c g) h rfl

theorem retop_decodeLs {st : Store} (hwf : st.WF) (t c : Nat) (h : Handle) :
    (st.restrict (fun h => decide (h < st.top)) t c).decodeLs h = st.decodeLs h :=
  decodeLs_congr (K := fun _ => true) hwf (fun _ _ _ _ _ _ => rfl)
    (fun g _ => retop_node? hwf t c g) rfl

theorem retop_decodeN {st : Store} (hwf : st.WF) (t c : Nat) (h : Handle) :
    (st.restrict (fun h => decide (h < st.top)) t c).decodeN h = st.decodeN h :=
  decodeN_congr (K := fun _ => true) hwf (fun _ _ _ _ _ _ => rfl)
    (fun g _ => retop_node? hwf t c g) h rfl

/-! ## Interning after the restriction -/

/-- INTERN AFTER: an intern into the restricted store, of a node whose children are in `K` and decode in
`st`, with the top `t` outside `K`: `WF` is kept, the restricted store only grows, every decode on `K`
stays equal to `st`'s, and the intern either FINDS a node of `st` at a handle of `K` (the store unchanged)
or ADDS the node at the top `t`. -/
theorem intern_after_restrict {st : Store} (hwf : st.WF) {K : Handle → Bool}
    (hcl : st.ChildClosed K) {t c : Nat} (htK : K t = false) (hR : (st.restrict K t c).WF)
    {v : Node} {h : Handle} {st' : Store} (hk : st.KidsOK v) (hkK : ∀ x ∈ v.kids, K x = true)
    (hi : (st.restrict K t c).intern v = some (h, st')) :
    st'.WF ∧ Ext (st.restrict K t c) st' ∧ st'.node? h = some v ∧
      ((st' = st.restrict K t c ∧ K h = true ∧ st.node? h = some v) ∨ h = t) ∧
      (∀ g, K g = true → st'.decodeE g = st.decodeE g) ∧
      (∀ g, K g = true → st'.decodeL g = st.decodeL g) ∧
      (∀ g, K g = true → st'.decodeLs g = st.decodeLs g) ∧
      (∀ g, K g = true → st'.decodeN g = st.decodeN g) ∧
      (∀ g, K g = true → st'.decodeS g = st.decodeS g) := by
  obtain ⟨hwf', hX, hN, -⟩ := intern_spec hR (restrict_kidsOK hwf hcl hk hkK) hi
  have hcase : (st' = st.restrict K t c ∧ K h = true ∧ st.node? h = some v) ∨
      (h = t ∧ st' = addNode (st.restrict K t c) v) := by
    rcases intern_cases hi with ⟨hidx, rfl⟩ | ⟨_, _, _, rfl, rfl⟩
    · rw [restrict_index, Option.filter_eq_some_iff] at hidx
      exact Or.inl ⟨rfl, hidx.2, (hwf.index v h).1 hidx.1⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hon : ∀ g, K g = true → st'.node? g = st.node? g := by
    intro g hg
    rcases hcase with ⟨rfl, -, -⟩ | ⟨-, rfl⟩
    · exact restrict_node?_on hg
    · have hne : (st.restrict K t c).top ≠ g := by
        rw [restrict_top]; intro hgt; subst hgt; rw [htK] at hg; cases hg
      rw [addNode_node?, ite_eq_right hne, restrict_node?_on hg]
  refine ⟨hwf', hX, hN, ?_, fun g hg => decodeE_congr hwf hcl hon hX.ctx g hg,
    fun g hg => decodeL_congr hwf hcl hon g hg, fun g hg => decodeLs_congr hwf hcl hon hg,
    fun g hg => decodeN_congr hwf hcl hon g hg, fun g hg => decodeS_congr hon hg⟩
  rcases hcase with hf | ⟨ht, -⟩
  · exact Or.inl hf
  · exact Or.inr ht

/-- The nodes of `st` lie end to end from `a` to `b`. -/
inductive _root_.ConLecheX86.Model.Store.Tiles (st : Store) : Nat → Nat → Prop
  | refl (a : Nat) : st.Tiles a a
  | step {a b : Nat} (ent : Entry) : st.nodes[a]? = some ent → st.Tiles (a + ent.node.words) b →
      st.Tiles a b

/-- The arena of `st` is packed: its nodes tile `[1, top)`. -/
def _root_.ConLecheX86.Model.Store.Packed (st : Store) : Prop := st.Tiles 1 st.top

theorem tiles_le {st : Store} {a b : Nat} (ht : st.Tiles a b) : a ≤ b := by
  induction ht with
  | refl => exact Nat.le_refl _
  | step ent _ _ ih => have := Node.words_pos ent.node; homega

theorem tiles_snoc {st : Store} {a b : Nat} (ht : st.Tiles a b) {ent : Entry}
    (he : st.nodes[b]? = some ent) : st.Tiles a (b + ent.node.words) := by
  induction ht with
  | refl a => exact .step ent he (.refl _)
  | step e₀ h₀ _ ih => exact .step e₀ h₀ (ih he)

/-- Tiling reads only the nodes, and only that they are present. -/
theorem tiles_mono {st st' : Store}
    (hx : ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → st'.nodes[h]? = some ent)
    {a b : Nat} (ht : st.Tiles a b) : st'.Tiles a b := by
  induction ht with
  | refl a => exact .refl a
  | step ent he _ ih => exact .step ent (hx _ _ he) ih

theorem empty_packed (cap : Nat) : (Store.empty cap).Packed := .refl 1

theorem intern_packed {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hp : st.Packed)
    (hi : st.intern v = some (h, st')) : st'.Packed := by
  rcases intern_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact hp
  · have h1 : (addNode st v).Tiles 1 st.top := tiles_mono (addNode_ext hwf v).nodes hp
    have h2 : (addNode st v).nodes[st.top]? = some ⟨v, hdrOf st v⟩ := by
      rw [addNode_nodes, ite_eq_left rfl]
    exact tiles_snoc h1 h2

theorem setRes_packed {st : Store} (hp : st.Packed) (g : Handle) : (st.setRes g).Packed :=
  tiles_mono (st := st) (st' := st.setRes g) (a := 1) (b := st.top) (fun _ _ he => he) hp
theorem setDecl_packed {st : Store} (hp : st.Packed) (n : Handle) (d : Nat) :
    (st.setDecl n d).Packed :=
  tiles_mono (st := st) (st' := st.setDecl n d) (a := 1) (b := st.top) (fun _ _ he => he) hp
theorem setLitRes_packed {st : Store} (hp : st.Packed) (nat : Bool) (str : Bool × Bool) :
    (st.setLitRes nat str).Packed :=
  tiles_mono (st := st) (st' := st.setLitRes nat str) (a := 1) (b := st.top) (fun _ _ he => he) hp

/-- Under `WF`, a node inside a tiled stretch is on the chain: the stretch from it to the end is tiled. -/
theorem tiles_from_node {st : Store} (hwf : st.WF) {a b : Nat} (ht : st.Tiles a b) {h : Handle}
    {ent : Entry} (he : st.nodes[h]? = some ent) (hah : a ≤ h) (hhb : h < b) : st.Tiles h b := by
  induction ht with
  | refl a => homega
  | @step a b e₀ h₀ hrest ih =>
    by_cases hh : h = a
    · subst hh; exact .step e₀ h₀ hrest
    · have hlt : a < h := by homega
      have hap := hwf.apart a e₀ h ent h₀ he hlt
      exact ih hap hhb

/-- The cut at `P` (no node straddles `P`) of a store tiled from `a` past `P` tiles `[a, P)`. -/
theorem restrict_lt_tiles {st : Store} {P t c : Nat}
    (hb : ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → h < P → h + ent.node.words ≤ P)
    {a b : Nat} (ht : st.Tiles a b) (haP : a ≤ P) (hPb : P ≤ b) :
    (st.restrict (fun h => decide (h < P)) t c).Tiles a P := by
  induction ht with
  | refl a => have : a = P := by homega
              subst this; exact .refl _
  | @step a b e₀ h₀ _ ih =>
    by_cases hP : a = P
    · subst hP; exact .refl _
    · have hlt : a < P := by homega
      have hend := hb a e₀ h₀ hlt
      have hnode : (st.restrict (fun h => decide (h < P)) t c).nodes[a]? = some e₀ := by
        rw [restrict_nodes, ite_eq_left (by simpa using hlt)]; exact h₀
      exact .step e₀ hnode (ih hend hPb)

/-- The cut at `P` of a packed store, `P ≤ top`, no node straddling `P`: the cut store's nodes tile `[1, P)`. -/
theorem restrict_lt_packed_tiles {st : Store} (hp : st.Packed) {P t c : Nat}
    (hb : ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → h < P → h + ent.node.words ≤ P)
    (h1P : 1 ≤ P) (hPt : P ≤ st.top) :
    (st.restrict (fun h => decide (h < P)) t c).Tiles 1 P :=
  restrict_lt_tiles hb hp h1P hPt

/-- The retop of a packed well formed store tiles `[1, old top)` (its top is the new `t`). -/
theorem retop_tiles {st : Store} (hwf : st.WF) (hp : st.Packed) (t c : Nat) :
    (st.restrict (fun h => decide (h < st.top)) t c).Tiles 1 st.top :=
  restrict_lt_tiles (fun h ent he _ => (hwf.span h ent he).2) hp hwf.top_pos (Nat.le_refl _)

/-- The retop at `t := top` (the machine's top unchanged) keeps the store packed. -/
theorem retop_packed {st : Store} (hwf : st.WF) (hp : st.Packed) (c : Nat) :
    (st.restrict (fun h => decide (h < st.top)) st.top c).Packed :=
  retop_tiles hwf hp st.top c

end ConLecheX86.Link
