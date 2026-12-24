module

public import ConLecheX86.M1.LinkBase

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

/-- `omega` after unfolding `Handle` (omega does not see through the abbreviation). -/
macro "homega" : tactic => `(tactic| ((try simp only [Handle] at *); omega))

/-! ## Option helpers -/

theorem opt2_isSome {α β γ : Type} (f : α → β → γ) (a : Option α) (b : Option β) :
    (opt2 f a b).isSome = (a.isSome && b.isSome) := by
  cases a <;> cases b <;> rfl

theorem opt3_isSome {α β γ δ : Type} (f : α → β → γ → δ) (a : Option α) (b : Option β)
    (c : Option γ) : (opt3 f a b c).isSome = (a.isSome && b.isSome && c.isSome) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem below_isSome {α : Type} (h c : Handle) (o : Option α) :
    (below h c o).isSome = (decide (c < h) && o.isSome) := by
  unfold below; by_cases hc : c < h <;> simp [hc]

theorem below_of_lt {α : Type} {h c : Handle} (o : Option α) (hc : c < h) : below h c o = o := by
  unfold below; simp [hc]

theorem isSome_ite_none {α : Type} {c : Prop} [Decidable c] (o : Option α) :
    (if c then o else none).isSome = (decide c && o.isSome) := by
  by_cases hc : c <;> simp [hc]

/-! ## The children of a node -/

/-- The child handles of a node (every handle `KidsOK`, `Decodes` and `hdrOf` read). -/
def _root_.ConLecheX86.Model.Node.kids : Node → List Handle
  | .e (.bvar _) | .e (.natLit _) => []
  | .e (.fvar _ ty) => [ty]
  | .e (.sort u) => [u]
  | .e (.const n us) => [n, us]
  | .e (.app f a) => [f, a]
  | .e (.lam ty b) | .e (.forallE ty b) => [ty, b]
  | .e (.letE ty v b) => [ty, v, b]
  | .e (.strLit x) => [litKid x]
  | .e (.proj sn _ e) => [sn, e]
  | .l .zero => []
  | .l (.succ u) => [u]
  | .l (.max u v) | .l (.imax u v) => [u, v]
  | .l (.param n) => [n]
  | .ls us => us
  | .n .anonymous => []
  | .n (.str p x) => [p, x]
  | .n (.num p _) => [p]
  | .s _ | .bs _ => []

/-! ## Views from the node map -/

theorem viewE_of_node {st : Store} {h : Handle} {w : NodeE} (hn : st.node? h = some (.e w)) :
    st.viewE? h = some w := by
  unfold viewE?; rw [hn]

theorem viewL_of_node {st : Store} {h : Handle} {w : NodeL} (hn : st.node? h = some (.l w)) :
    st.viewL? h = some w := by
  unfold viewL?; rw [hn]

theorem viewLs_of_node {st : Store} {h : Handle} {us : List Handle}
    (hn : st.node? h = some (.ls us)) : st.viewLs? h = some us := by
  unfold viewLs?; rw [hn]

theorem viewN_of_node {st : Store} {h : Handle} {w : NodeN} (hn : st.node? h = some (.n w)) :
    st.viewN? h = some w := by
  unfold viewN?; rw [hn]

theorem viewS_of_node {st : Store} {h : Handle} {x : String} (hn : st.node? h = some (.s x)) :
    st.viewS? h = some x := by
  unfold viewS?; rw [hn]

/-- The node of the bytes `b` reads as `b`. -/
theorem viewB_of_node {st : Store} {h : Handle} {b : ByteArray} (hn : st.node? h = some (bytesNode b)) :
    st.viewB? h = some b := by
  unfold viewB?; rw [hn]
  rcases bytesNode_cases b with ⟨s, rfl, h⟩ | ⟨-, h⟩ <;> rw [h]

/-! ## A decode that is defined has a node -/

theorem node_none {st : Store} {h : Handle} (hn : st.nodes[h]? = none) : st.node? h = none := by
  unfold node?; rw [hn]; rfl

theorem decodeE_none {st : Store} {h : Handle} (hn : st.nodes[h]? = none) :
    st.decodeE h = none := by
  have hv : st.viewE? h = none := by unfold viewE?; rw [node_none hn]
  rw [Store.decodeE.eq_def, hv]

theorem decodeL_none {st : Store} {h : Handle} (hn : st.nodes[h]? = none) :
    st.decodeL h = none := by
  have hv : st.viewL? h = none := by unfold viewL?; rw [node_none hn]
  rw [Store.decodeL.eq_def, hv]

theorem decodeLs_none {st : Store} {h : Handle} (hn : st.nodes[h]? = none) :
    st.decodeLs h = none := by
  have hv : st.viewLs? h = none := by unfold viewLs?; rw [node_none hn]
  unfold decodeLs; rw [hv]

theorem decodeN_none {st : Store} {h : Handle} (hn : st.nodes[h]? = none) :
    st.decodeN h = none := by
  have hv : st.viewN? h = none := by unfold viewN?; rw [node_none hn]
  rw [Store.decodeN.eq_def, hv]

theorem decodeS_none {st : Store} {h : Handle} (hn : st.nodes[h]? = none) :
    st.decodeS h = none := by
  unfold decodeS viewS?; rw [node_none hn]

theorem decodeB_none {st : Store} {h : Handle} (hn : st.nodes[h]? = none) :
    st.decodeB h = none := by
  unfold decodeB viewB?; rw [node_none hn]

theorem isSome_nodes_of_decodeE {st : Store} {c : Handle} (hd : (st.decodeE c).isSome = true) :
    (st.nodes[c]?).isSome = true := by
  cases hn : st.nodes[c]? with
  | none => rw [decodeE_none hn] at hd; exact hd
  | some _ => rfl

theorem isSome_nodes_of_decodeL {st : Store} {c : Handle} (hd : (st.decodeL c).isSome = true) :
    (st.nodes[c]?).isSome = true := by
  cases hn : st.nodes[c]? with
  | none => rw [decodeL_none hn] at hd; exact hd
  | some _ => rfl

theorem isSome_nodes_of_decodeLs {st : Store} {c : Handle} (hd : (st.decodeLs c).isSome = true) :
    (st.nodes[c]?).isSome = true := by
  cases hn : st.nodes[c]? with
  | none => rw [decodeLs_none hn] at hd; exact hd
  | some _ => rfl

theorem isSome_nodes_of_decodeN {st : Store} {c : Handle} (hd : (st.decodeN c).isSome = true) :
    (st.nodes[c]?).isSome = true := by
  cases hn : st.nodes[c]? with
  | none => rw [decodeN_none hn] at hd; exact hd
  | some _ => rfl

theorem isSome_nodes_of_decodeS {st : Store} {c : Handle} (hd : (st.decodeS c).isSome = true) :
    (st.nodes[c]?).isSome = true := by
  cases hn : st.nodes[c]? with
  | none => rw [decodeS_none hn] at hd; exact hd
  | some _ => rfl

theorem isSome_nodes_of_decodeB {st : Store} {c : Handle} (hd : (st.decodeB c).isSome = true) :
    (st.nodes[c]?).isSome = true := by
  cases hn : st.nodes[c]? with
  | none => rw [decodeB_none hn] at hd; exact hd
  | some _ => rfl

/-! ## Level lists -/

theorem decodeLList_isSome (st : Store) (hs : List Handle) :
    (st.decodeLList hs).isSome = hs.all (fun u => (st.decodeL u).isSome) := by
  induction hs with
  | nil => rfl
  | cons u us ih => simp only [decodeLList, opt2_isSome, ih, List.all_cons]

/-! ## Monotonicity of `isSome` and of `Decodes` (from LinkBase's `decode*_ext`) -/

theorem isSome_decodeE_ext {st st' : Store} (hx : Ext st st') {c : Handle}
    (hd : (st.decodeE c).isSome = true) : (st'.decodeE c).isSome = true := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hd
  rw [decodeE_ext hx he]; rfl

theorem isSome_decodeL_ext {st st' : Store} (hx : Ext st st') {c : Handle}
    (hd : (st.decodeL c).isSome = true) : (st'.decodeL c).isSome = true := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hd
  rw [decodeL_ext hx he]; rfl

theorem isSome_decodeLs_ext {st st' : Store} (hx : Ext st st') {c : Handle}
    (hd : (st.decodeLs c).isSome = true) : (st'.decodeLs c).isSome = true := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hd
  rw [decodeLs_ext hx he]; rfl

theorem isSome_decodeN_ext {st st' : Store} (hx : Ext st st') {c : Handle}
    (hd : (st.decodeN c).isSome = true) : (st'.decodeN c).isSome = true := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hd
  rw [decodeN_ext hx he]; rfl

theorem isSome_decodeS_ext {st st' : Store} (hx : Ext st st') {c : Handle}
    (hd : (st.decodeS c).isSome = true) : (st'.decodeS c).isSome = true := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hd
  rw [decodeS_ext hx he]; rfl

theorem isSome_decodeB_ext {st st' : Store} (hx : Ext st st') {c : Handle}
    (hd : (st.decodeB c).isSome = true) : (st'.decodeB c).isSome = true := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hd
  rw [decodeB_ext hx he]; rfl

theorem decodes_ext {st st' : Store} (hx : Ext st st') {h : Handle} {v : Node}
    (hd : st.Decodes h v) : st'.Decodes h v := by
  rcases v with (w|w|us|w|x|x)
  · exact isSome_decodeE_ext hx hd
  · exact isSome_decodeL_ext hx hd
  · exact isSome_decodeLs_ext hx hd
  · exact isSome_decodeN_ext hx hd
  · trivial
  · trivial

/-! ## Children of a decoding node are below it -/

theorem decodes_kids_lt {st : Store} {h : Handle} {v : Node} (hn : st.node? h = some v)
    (hd : st.Decodes h v) : ∀ c ∈ v.kids, c < h := by
  rcases v with (w|w|us|w|x|x)
  · have hv := viewE_of_node hn
    simp only [Decodes] at hd
    rw [Store.decodeE.eq_def, hv] at hd
    cases w
    case strLit x =>
      simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      simp only at hd
      split at hd
      · rename_i hm
        rw [litKid_of_lt hm]
        simp only [below_isSome, Option.isSome_map, Bool.and_eq_true, decide_eq_true_eq] at hd
        exact hd.1
      · rename_i hm
        rw [litKid_of_le (Nat.not_lt.1 hm)]
        simp only [below_isSome, Option.isSome_map, Bool.and_eq_true, decide_eq_true_eq] at hd
        exact hd.1
    all_goals
      simp only [dite_eq_ite, isSome_ite_none, opt2_isSome, opt3_isSome, below_isSome,
        Option.isSome_map, Option.isSome_some, Bool.and_eq_true, decide_eq_true_eq] at hd <;>
      simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true, hd]
  · have hv := viewL_of_node hn
    simp only [Decodes] at hd
    rw [Store.decodeL.eq_def, hv] at hd
    cases w <;>
      simp only [dite_eq_ite, isSome_ite_none, opt2_isSome, below_isSome,
        Option.isSome_map, Option.isSome_some, Bool.and_eq_true, decide_eq_true_eq] at hd <;>
      simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true, hd]
  · have hv := viewLs_of_node hn
    simp only [Decodes] at hd
    unfold decodeLs at hd
    rw [hv] at hd
    simp only [isSome_ite_none, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hd
    exact hd.1
  · have hv := viewN_of_node hn
    simp only [Decodes] at hd
    rw [Store.decodeN.eq_def, hv] at hd
    cases w <;>
      simp only [dite_eq_ite, isSome_ite_none, opt2_isSome, below_isSome,
        Option.isSome_map, Option.isSome_some, Bool.and_eq_true, decide_eq_true_eq] at hd <;>
      simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true, hd]
  · simp only [Node.kids, List.not_mem_nil, false_implies, implies_true]
  · simp only [Node.kids, List.not_mem_nil, false_implies, implies_true]

/-! ## Children that `KidsOK` asks for have nodes -/

theorem kidsOK_present {st : Store} {v : Node} (hk : st.KidsOK v) :
    ∀ c ∈ v.kids, (st.nodes[c]?).isSome = true := by
  rcases v with ((_|_|_|_|_|_|_|_|_|x|_)|(_|_|_|_|_)|us|(_|_|_)|x|x)
  case e.strLit =>
    simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    simp only [KidsOK] at hk
    split at hk
    · rename_i hm; rw [litKid_of_lt hm]; exact isSome_nodes_of_decodeS hk
    · rename_i hm; rw [litKid_of_le (Nat.not_lt.1 hm)]; exact isSome_nodes_of_decodeB hk
  all_goals
    simp only [KidsOK] at hk <;>
    simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, hk, isSome_nodes_of_decodeE, isSome_nodes_of_decodeL, isSome_nodes_of_decodeLs,
      isSome_nodes_of_decodeN, isSome_nodes_of_decodeS]
  intro c hc; exact isSome_nodes_of_decodeL (hk c hc)

/-! ## The header reads only the children's headers -/

theorem any_congr_mem {α : Type} {l : List α} {f g : α → Bool} (hfg : ∀ a ∈ l, f a = g a) :
    l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons, hfg a (List.mem_cons_self ..),
      ih (fun b hb => hfg b (List.mem_cons_of_mem _ hb))]

theorem hdrOf_congr {st st' : Store} {v : Node} (hk : ∀ c ∈ v.kids, st'.hdrD c = st.hdrD c) :
    hdrOf st' v = hdrOf st v := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|us|(_|_|_)|x|x) <;>
    simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] at hk <;>
    simp only [hdrOf, hk]
  congr 1
  exact any_congr_mem (fun u hu => by simp only [hk u hu])

/-! ## Unfolding a decode when the children are below the handle -/

theorem decodeE_view_lt {st : Store} {h : Handle} {w : NodeE} (hv : st.viewE? h = some w)
    (hk : ∀ c ∈ (Node.e w).kids, c < h) :
    st.decodeE h = match (generalizing := false) w with
      | .bvar i => some (.bvar i)
      | .fvar idx ty => (st.decodeE ty).map (.fvar (numIn st.ctx h idx))
      | .sort u => (st.decodeL u).map .sort
      | .const n us => opt2 Expr.const (st.decodeN n) (st.decodeLs us)
      | .app f a => opt2 Expr.app (st.decodeE f) (st.decodeE a)
      | .lam ty b => opt2 Expr.lam (st.decodeE ty) (st.decodeE b)
      | .forallE ty b => opt2 Expr.forallE (st.decodeE ty) (st.decodeE b)
      | .letE ty v b => opt3 Expr.letE (st.decodeE ty) (st.decodeE v) (st.decodeE b)
      | .natLit n => some (.lit (.natVal n))
      | .strLit x =>
        if x < byteMark then (st.decodeS x).map (fun s => .lit (.strVal s))
        else (st.decodeB (x - byteMark)).map (fun b => .lit (.byteArrayVal b))
      | .proj sn i e => opt2 (fun n x => Expr.proj n i x) (st.decodeN sn) (st.decodeE e) := by
  rw [Store.decodeE.eq_def, hv]
  cases w
  case strLit x =>
    simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] at hk
    simp only
    split
    · rename_i hm; rw [litKid_of_lt hm] at hk; rw [below_of_lt _ hk]
    · rename_i hm; rw [litKid_of_le (Nat.not_lt.1 hm)] at hk; rw [below_of_lt _ hk]
  all_goals
    simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] at hk <;>
    simp only [hk, dite_true, below_of_lt]

theorem decodeL_view_lt {st : Store} {h : Handle} {w : NodeL} (hv : st.viewL? h = some w)
    (hk : ∀ c ∈ (Node.l w).kids, c < h) :
    st.decodeL h = match (generalizing := false) w with
      | .zero => some .zero
      | .succ u => (st.decodeL u).map .succ
      | .max u v => opt2 Level.max (st.decodeL u) (st.decodeL v)
      | .imax u v => opt2 Level.imax (st.decodeL u) (st.decodeL v)
      | .param n => (st.decodeN n).map .param := by
  rw [Store.decodeL.eq_def, hv]
  cases w <;>
    simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] at hk <;>
    simp only [hk, dite_true, below_of_lt]

theorem decodeLs_view_lt {st : Store} {h : Handle} {us : List Handle}
    (hv : st.viewLs? h = some us) (hk : ∀ c ∈ (Node.ls us).kids, c < h) :
    st.decodeLs h = st.decodeLList us := by
  unfold decodeLs; rw [hv]
  have : us.all (· < h) = true := List.all_eq_true.mpr (fun x hx => decide_eq_true (hk x hx))
  simp only [this, ite_true]

theorem decodeN_view_lt {st : Store} {h : Handle} {w : NodeN} (hv : st.viewN? h = some w)
    (hk : ∀ c ∈ (Node.n w).kids, c < h) :
    st.decodeN h = match (generalizing := false) w with
      | .anonymous => some .anonymous
      | .str p x => opt2 Name.str (st.decodeN p) (st.decodeS x)
      | .num p k => (st.decodeN p).map (Name.num · k) := by
  rw [Store.decodeN.eq_def, hv]
  cases w <;>
    simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] at hk <;>
    simp only [hk, dite_true, below_of_lt]

/-! ## A new node decodes when its children decode and are below it -/

theorem decodes_new {st st' : Store} (hx : Ext st st') {t : Handle} {v : Node}
    (hn : st'.node? t = some v) (hk : st.KidsOK v) (hlt : ∀ c ∈ v.kids, c < t) :
    st'.Decodes t v := by
  rcases v with (w|w|us|w|x|x)
  · simp only [Decodes]
    rw [decodeE_view_lt (viewE_of_node hn) hlt]
    cases w
    case strLit x =>
      simp only [KidsOK] at hk
      simp only
      split at hk
      · rename_i hm; rw [ite_eq_left hm, Option.isSome_map]; exact isSome_decodeS_ext hx hk
      · rename_i hm; rw [ite_eq_right hm, Option.isSome_map]; exact isSome_decodeB_ext hx hk
    all_goals simp only [KidsOK] at hk <;>
      simp only [opt2_isSome, opt3_isSome, Option.isSome_map, Option.isSome_some,
        Bool.and_eq_true, hk, isSome_decodeE_ext hx, isSome_decodeL_ext hx, isSome_decodeLs_ext hx,
        isSome_decodeN_ext hx, isSome_decodeS_ext hx, and_self]
  · simp only [Decodes]
    rw [decodeL_view_lt (viewL_of_node hn) hlt]
    cases w <;> simp only [KidsOK] at hk <;>
      simp only [opt2_isSome, Option.isSome_map, Option.isSome_some,
        Bool.and_eq_true, hk, isSome_decodeL_ext hx, isSome_decodeN_ext hx, and_self]
  · simp only [Decodes]
    rw [decodeLs_view_lt (viewLs_of_node hn) hlt, decodeLList_isSome]
    simp only [KidsOK] at hk
    exact List.all_eq_true.mpr (fun u hu => isSome_decodeL_ext hx (hk u hu))
  · simp only [Decodes]
    rw [decodeN_view_lt (viewN_of_node hn) hlt]
    cases w <;> simp only [KidsOK] at hk <;>
      simp only [opt2_isSome, Option.isSome_map, Option.isSome_some,
        Bool.and_eq_true, hk, isSome_decodeN_ext hx, isSome_decodeS_ext hx, and_self]
  · trivial
  · trivial

/-! ## The added case of `intern` -/

/-- The store `intern` makes when the node is absent (the literal of `Store.intern`). -/
def addNode (st : Store) (v : Node) : Store :=
  { nodes := st.nodes.insert st.top ⟨v, hdrOf st v⟩,
    index := st.index.insert v st.top,
    top := st.top + v.words,
    cap := st.cap,
    res := if st.resOf v then st.res.insert st.top else st.res.erase st.top,
    decl := st.decl, natRes := st.natRes, strRes := st.strRes, ctx := st.ctx }

/-- The two outcomes of a successful `intern`. -/
theorem intern_cases {st st' : Store} {v : Node} {h : Handle} (hi : st.intern v = some (h, st')) :
    (st.index[v]? = some h ∧ st' = st) ∨
    (st.index[v]? = none ∧ v.fits = true ∧ st.top + v.words ≤ st.cap ∧ h = st.top ∧
      st' = addNode st v) := by
  unfold intern at hi
  split at hi
  · rename_i h0 hidx
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact Or.inl ⟨hidx, rfl⟩
  · rename_i hidx
    split at hi
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      exact Or.inr ⟨hidx, hc.1, hc.2, rfl, rfl⟩
    · cases hi

theorem addNode_nodes (st : Store) (v : Node) (g : Handle) :
    (addNode st v).nodes[g]? = if st.top = g then some ⟨v, hdrOf st v⟩ else st.nodes[g]? := by
  simp only [addNode, Std.HashMap.getElem?_insert, beq_iff_eq]

theorem addNode_node? (st : Store) (v : Node) (g : Handle) :
    (addNode st v).node? g = if st.top = g then some v else st.node? g := by
  unfold node?; rw [addNode_nodes]; split <;> rfl

theorem addNode_index (st : Store) (v w : Node) :
    (addNode st v).index[w]? = if v = w then some st.top else st.index[w]? := by
  simp only [addNode, Std.HashMap.getElem?_insert, beq_iff_eq]

theorem _root_.ConLecheX86.Model.Store.WF.lt_top {st : Store} (hwf : st.WF) {g : Handle} {ent : Entry}
    (he : st.nodes[g]? = some ent) : g < st.top := by
  have h1 := hwf.span g ent he
  have h2 := Node.words_pos ent.node
  homega

theorem _root_.ConLecheX86.Model.Store.WF.top_free {st : Store} (hwf : st.WF) : st.nodes[st.top]? = none := by
  cases he : st.nodes[st.top]? with
  | none => rfl
  | some ent => exact absurd (hwf.lt_top he) (Nat.lt_irrefl _)

theorem _root_.ConLecheX86.Model.Store.WF.decodes_of_node {st : Store} (hwf : st.WF) {h : Handle} {v : Node}
    (hn : st.node? h = some v) : st.Decodes h v := by
  unfold node? at hn
  obtain ⟨ent, he, rfl⟩ := Option.map_eq_some_iff.mp hn
  exact hwf.decodes h ent he

theorem _root_.ConLecheX86.Model.Store.WF.kids_lt {st : Store} (hwf : st.WF) {h : Handle} {v : Node}
    (hn : st.node? h = some v) : ∀ c ∈ v.kids, c < h :=
  decodes_kids_lt hn (hwf.decodes_of_node hn)

theorem _root_.ConLecheX86.Model.Store.WF.kidsOK_lt_top {st : Store} (hwf : st.WF) {v : Node} (hk : st.KidsOK v) :
    ∀ c ∈ v.kids, c < st.top := by
  intro c hc
  obtain ⟨ent, he⟩ := Option.isSome_iff_exists.mp (kidsOK_present hk c hc)
  exact hwf.lt_top he

/-- Word 1 of a literal node is below twice the mark. -/
theorem _root_.ConLecheX86.Model.Store.WF.strLit_lt {st : Store} (hwf : st.WF) {h : Handle} {w : Nat}
    (hv : st.viewE? h = some (.strLit w)) : w < 2 ^ 33 := by
  have hn := node?_of_viewE hv
  have hk : litKid w < h := hwf.kids_lt hn _ (List.mem_singleton.2 rfl)
  obtain ⟨ent, he, -⟩ := Option.map_eq_some_iff.mp hn
  have h1 := hwf.lt_top he
  have h2 := hwf.top_le
  have h3 := hwf.cap_le
  unfold litKid at hk
  split at hk <;> simp only [byteMark, Handle] at * <;> omega

theorem addNode_ext {st : Store} (hwf : st.WF) (v : Node) : Ext st (addNode st v) := by
  refine ⟨fun g ent he => ?_, Nat.le_add_right _ _, rfl, rfl⟩
  have hne : st.top ≠ g := Nat.ne_of_gt (hwf.lt_top he)
  rw [addNode_nodes, ite_eq_right hne, he]

theorem addNode_node_top (st : Store) (v : Node) : (addNode st v).node? st.top = some v := by
  rw [addNode_node?, ite_eq_left rfl]

theorem addNode_hdrD {st : Store} (v : Node) {c : Handle} (hc : c ≠ st.top) :
    (addNode st v).hdrD c = st.hdrD c := by
  unfold hdrD hdr?; rw [addNode_nodes, ite_eq_right (Ne.symm hc)]

theorem addNode_WF {st : Store} {v : Node} (hwf : st.WF) (hk : st.KidsOK v)
    (hidx : st.index[v]? = none) (hfits : v.fits = true) (hroom : st.top + v.words ≤ st.cap) :
    (addNode st v).WF := by
  have hx := addNode_ext hwf v
  have hfree := hwf.top_free
  have hkt := hwf.kidsOK_lt_top hk
  have hwp := Node.words_pos v
  refine
    { top_pos := ?_, top_le := ?_, cap_le := ?_, span := ?_, apart := ?_, decodes := ?_,
      fits := ?_, hdr := ?_, index := ?_ }
  · show 1 ≤ st.top + v.words
    have := hwf.top_pos; homega
  · exact hroom
  · exact hwf.cap_le
  · intro g ent he
    rw [addNode_nodes] at he
    show 1 ≤ g ∧ g + ent.node.words ≤ st.top + v.words
    split at he
    · rename_i hg
      subst hg
      simp only [Option.some.injEq] at he
      subst he
      have := hwf.top_pos
      exact ⟨this, Nat.le_refl _⟩
    · have := hwf.span g ent he
      homega
  · intro h₁ e₁ h₂ e₂ he₁ he₂ hlt
    rw [addNode_nodes] at he₁ he₂
    split at he₁
    · rename_i hg₁
      split at he₂
      · rename_i hg₂; homega
      · have := hwf.lt_top he₂; homega
    · split at he₂
      · rename_i hg₂
        subst hg₂
        exact (hwf.span h₁ e₁ he₁).2
      · exact hwf.apart h₁ e₁ h₂ e₂ he₁ he₂ hlt
  · intro g ent he
    rw [addNode_nodes] at he
    split at he
    · rename_i hg
      subst hg
      simp only [Option.some.injEq] at he
      subst he
      exact decodes_new hx (addNode_node_top st v) hk hkt
    · exact decodes_ext hx (hwf.decodes g ent he)
  · intro g ent he
    rw [addNode_nodes] at he
    split at he
    · simp only [Option.some.injEq] at he
      subst he
      exact hfits
    · exact hwf.fits g ent he
  · intro g ent he
    rw [addNode_nodes] at he
    split at he
    · simp only [Option.some.injEq] at he
      subst he
      exact (hdrOf_congr (fun c hc => addNode_hdrD v (Nat.ne_of_lt (hkt c hc)))).symm
    · have hg := hwf.lt_top he
      have hn : st.node? g = some ent.node := by unfold node?; rw [he]; rfl
      have hkl := hwf.kids_lt hn
      rw [hwf.hdr g ent he]
      exact (hdrOf_congr (fun c hc => addNode_hdrD v (by have := hkl c hc; homega))).symm
  · intro w g
    rw [addNode_index, addNode_node?]
    by_cases hw : v = w
    · subst hw
      rw [ite_eq_left rfl]
      by_cases hg : st.top = g
      · subst hg; rw [ite_eq_left rfl]; exact ⟨fun _ => rfl, fun _ => rfl⟩
      · rw [ite_eq_right hg]
        constructor
        · intro h; exact absurd (Option.some.inj h) hg
        · intro h; rw [← hwf.index, hidx] at h; cases h
    · rw [ite_eq_right hw]
      by_cases hg : st.top = g
      · subst hg
        rw [ite_eq_left rfl]
        constructor
        · intro h; rw [hwf.index, node_none hfree] at h; cases h
        · intro h; exact absurd (Option.some.inj h) hw
      · rw [ite_eq_right hg]
        exact hwf.index w g

end ConLecheX86.Link
