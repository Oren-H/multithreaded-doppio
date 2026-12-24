import ConLecheX86.F2.Prove.F1.Masks
import ConLecheX86.F2.Store.Link2
import ConLecheX86.Hand.Lp.Used
import ConLecheX86.M4a.WalksLink

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Hand.Lp (kidsU stepU uAll cat2 UsedSpec)
open ConLecheX86.Prove.F9.Lp (LpKind)

namespace ConLecheX86.F2.Prove.F1.Masks

/-! ## The level names of a node -/

/-- **`n` is a level name of the node `h`.** -/
inductive NameIn (st : Store) (n : Handle) : Handle → Prop
  | param {h : Handle} (hn : st.node? h = some (.l (.param n))) : NameIn st n h
  | kid {h c : Handle} {v : Node} (hn : st.node? h = some v) (hc : c ∈ kidsU v) (h' : NameIn st n c) : NameIn st n h

/-- The level names of a node. -/
abbrev NamesOf (st : Store) (h : Handle) : Handle → Prop := fun n => NameIn st n h

variable {st st' : Store} {n h : Handle} {v : Node}

theorem kidsU_kids : ∀ {v : Node} {c : Handle}, c ∈ kidsU v → c ∈ v.kids := by
  intro v c hc
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|us|(_|_|_)|x|x) <;> simp_all [kidsU, Node.kids]

/-- One step: what the names of a node are. -/
theorem nameIn_node (hn : st.node? h = some v) : NameIn st n h ↔ v = .l (.param n) ∨ ∃ c ∈ kidsU v, NameIn st n c := by
  constructor
  · intro hx
    cases hx with
    | param hn' => rw [hn] at hn'; exact .inl (Option.some.inj hn')
    | kid hn' hc h' => rw [hn] at hn'; cases hn'; exact .inr ⟨_, hc, h'⟩
  · rintro (rfl | ⟨c, hc, h'⟩)
    · exact .param hn
    · exact .kid hn hc h'

theorem node_e {c : Handle} (hd : (st.decodeE c).isSome) : ∃ w, st.node? c = some w ∧ LpKind w := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨w, hw⟩ := ConLecheX86.Link.dE_view he
  exact ⟨_, node?_of_viewE hw, trivial⟩

theorem node_l {c : Handle} (hd : (st.decodeL c).isSome) : ∃ w, st.node? c = some w ∧ LpKind w := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨w, hw⟩ := ConLecheX86.Link.dL_view he
  exact ⟨_, node?_of_viewL hw, trivial⟩

theorem node_ls {c : Handle} (hd : (st.decodeLs c).isSome) : ∃ w, st.node? c = some w ∧ LpKind w := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨w, hw, -⟩ := ConLecheX86.Link.dLs_view he
  exact ⟨_, node?_of_viewLs hw, trivial⟩

/-- A child of a node is a node, an expression, a level or a level list. -/
theorem kid_node (hwf : st.WF) (hn : st.node? h = some v) : ∀ c ∈ kidsU v, ∃ w, st.node? c = some w ∧ LpKind w := by
  have hd := hwf.decodes_node hn
  rcases v with (w|w|us|w|x|x)
  · have hv := viewE_of_node hn
    simp only [Store.Decodes] at hd
    rw [Store.decodeE.eq_def, hv] at hd
    cases w
    case strLit x => intro c hc; cases hc
    all_goals
      simp only [dite_eq_ite, isSome_ite_none, opt2_isSome, opt3_isSome, below_isSome, Option.isSome_map, Option.isSome_some, Bool.and_eq_true, decide_eq_true_eq] at hd <;>
      simp only [kidsU, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, hd, node_e, node_l, node_ls]
  · have hv := viewL_of_node hn
    simp only [Store.Decodes] at hd
    rw [Store.decodeL.eq_def, hv] at hd
    cases w <;>
      simp only [dite_eq_ite, isSome_ite_none, opt2_isSome, below_isSome, Option.isSome_map, Option.isSome_some, Bool.and_eq_true, decide_eq_true_eq] at hd <;>
      simp only [kidsU, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, hd, node_l]
  · have hv := viewLs_of_node hn
    simp only [Store.Decodes] at hd
    unfold Store.decodeLs at hd
    rw [hv] at hd
    simp only [isSome_ite_none, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, decodeLList_isSome] at hd
    exact fun c hc => node_l (hd.2 c hc)
  all_goals intro c hc; cases hc

/-- An old node gets no new name. -/
theorem NameIn.back (hwf : st.WF) (hX : Ext st st') (h' : NameIn st' n h) : ∀ {v : Node}, st.node? h = some v → NameIn st n h := by
  induction h' with
  | param hn => intro v hv; rw [hX.node? hv] at hn; cases hn; exact .param hv
  | kid hn hc _ ih =>
    intro v hv
    rw [hX.node? hv] at hn; cases hn
    obtain ⟨w, hw, -⟩ := kid_node hwf hv _ hc
    exact .kid hv hc (ih hw)

variable {T T' : NTab} {m m1 m2 m3 : BitVec 32}

/-- **A mask of an old node** says the same in the store that has grown. -/
theorem Covers.ext (h' : Covers T m (NamesOf st h)) (hwf : st.WF) (hX : Ext st st') (hn : st.node? h = some v) : Covers T m (NamesOf st' h) := h'.mono fun _ hx => hx.back hwf hX hn

/-! ## The makers -/

/-- **A node made (or found) from children that `m` covers**, no `param` node: `m` covers it. -/
theorem covers_intern (hwf : st.WF) (hk : st.KidsOK v) (hi : st.intern2 v = some (h, st')) (hv : ∀ n, v ≠ .l (.param n)) (hc : ∀ c ∈ kidsU v, Covers T m (NamesOf st c)) :
    Covers T m (NamesOf st' h) := by
  obtain ⟨-, hX, hN, -⟩ := intern2_spec hwf hk hi
  by_cases hb : m.getLsbD 31 = true
  · exact .inl hb
  refine .inr fun n hn => ?_
  rcases (nameIn_node hN).mp hn with e | ⟨c, hcv, hnc⟩
  · exact absurd e (hv n)
  · have hpres := kidsOK_present hk c (kidsU_kids hcv)
    obtain ⟨ent, he⟩ := Option.isSome_iff_exists.mp hpres
    have hnode : st.node? c = some ent.node := by unfold Store.node?; rw [he]; rfl
    exact ((hc c hcv).resolve_left hb) n (hnc.back hwf hX hnode)

/-- A level or an expression without a name below it: any mask. -/
theorem covers_leaf (hN : st.node? h = some v) (hv : ∀ n, v ≠ .l (.param n)) (hk : kidsU v = []) (T : NTab) (m : BitVec 32) : Covers T m (NamesOf st h) :=
  .none T m fun n hn => by
    rcases (nameIn_node hN).mp hn with e | ⟨c, hc, -⟩
    · exact hv n e
    · rw [hk] at hc; cases hc

theorem covers_lparam {k : Handle} (hwf : st.WF) (hk : (st.decodeN k).isSome) (hi : st.mkLParam2 k = some (h, st')) (hc : Covers T m (· = k)) : Covers T m (NamesOf st' h) := by
  obtain ⟨-, -, hN, -⟩ := intern2_spec (v := .l (.param k)) hwf hk hi
  refine hc.mono fun n hn => ?_
  rcases (nameIn_node hN).mp hn with e | ⟨c, hc, -⟩
  · cases e; rfl
  · cases hc

theorem covers_lzero (hwf : st.WF) (hi : st.mkLZero2 = some (h, st')) (T : NTab) (m : BitVec 32) : Covers T m (NamesOf st' h) := by
  obtain ⟨-, -, hN, -⟩ := intern2_spec (v := .l .zero) hwf trivial hi
  exact covers_leaf hN (by intro n e; cases e) rfl T m

theorem covers_lsucc {u : Handle} (hwf : st.WF) (hu : (st.decodeL u).isSome) (hi : st.mkLSucc2 u = some (h, st')) (h1 : Covers T m (NamesOf st u)) : Covers T m (NamesOf st' h) :=
  covers_intern (v := .l (.succ u)) hwf hu hi (by intro n e; cases e) fun c hc => by
    rw [List.mem_singleton.mp hc]; exact h1

theorem covers_lmax {a b : Handle} (hwf : st.WF) (ha : (st.decodeL a).isSome) (hb : (st.decodeL b).isSome) (hi : st.mkLMax2 a b = some (h, st')) (h1 : Covers T m1 (NamesOf st a))
    (h2 : Covers T m2 (NamesOf st b)) : Covers T (m1 ||| m2) (NamesOf st' h) :=
  covers_intern (v := .l (.max a b)) hwf ⟨ha, hb⟩ hi (by intro n e; cases e) fun c hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h1.or_left _
    · rw [List.mem_singleton.mp hc]; exact h2.or_right _

theorem covers_limax {a b : Handle} (hwf : st.WF) (ha : (st.decodeL a).isSome) (hb : (st.decodeL b).isSome) (hi : st.mkLIMax2 a b = some (h, st')) (h1 : Covers T m1 (NamesOf st a))
    (h2 : Covers T m2 (NamesOf st b)) : Covers T (m1 ||| m2) (NamesOf st' h) :=
  covers_intern (v := .l (.imax a b)) hwf ⟨ha, hb⟩ hi (by intro n e; cases e) fun c hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h1.or_left _
    · rw [List.mem_singleton.mp hc]; exact h2.or_right _

/-- One more level of the list, as the loop of `pa_const` takes it. -/
theorem covers_snoc {us : List Handle} {u : Handle} (h : ∀ x ∈ us, Covers T m1 (NamesOf st x)) (h' : Covers T m2 (NamesOf st u)) : ∀ x ∈ us ++ [u], Covers T (m1 ||| m2) (NamesOf st x) :=
  fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact (h x hx).or_left _
    · rw [List.mem_singleton.mp hx]; exact h'.or_right _

theorem covers_sort {u : Handle} (hwf : st.WF) (hu : (st.decodeL u).isSome) (hi : st.mkSort2 u = some (h, st')) (h1 : Covers T m (NamesOf st u)) : Covers T m (NamesOf st' h) :=
  covers_intern (v := .e (.sort u)) hwf hu hi (by intro n e; cases e) fun c hc => by
    rw [List.mem_singleton.mp hc]; exact h1

theorem covers_const {k us : Handle} (hwf : st.WF) (hk : (st.decodeN k).isSome) (hu : (st.decodeLs us).isSome) (hi : st.mkConst2 k us = some (h, st')) (h1 : Covers T m (NamesOf st us)) :
    Covers T m (NamesOf st' h) :=
  covers_intern (v := .e (.const k us)) hwf ⟨hk, hu⟩ hi (by intro n e; cases e) fun c hc => by
    rw [List.mem_singleton.mp hc]; exact h1

theorem covers_app {f a : Handle} (hwf : st.WF) (hf : (st.decodeE f).isSome) (ha : (st.decodeE a).isSome) (hi : st.mkApp2 f a = some (h, st')) (h1 : Covers T m1 (NamesOf st f))
    (h2 : Covers T m2 (NamesOf st a)) : Covers T (m1 ||| m2) (NamesOf st' h) :=
  covers_intern (v := .e (.app f a)) hwf ⟨hf, ha⟩ hi (by intro n e; cases e) fun c hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h1.or_left _
    · rw [List.mem_singleton.mp hc]; exact h2.or_right _

theorem covers_lam {t b : Handle} (hwf : st.WF) (ht : (st.decodeE t).isSome) (hb : (st.decodeE b).isSome) (hi : st.mkLam2 t b = some (h, st')) (h1 : Covers T m1 (NamesOf st t))
    (h2 : Covers T m2 (NamesOf st b)) : Covers T (m1 ||| m2) (NamesOf st' h) :=
  covers_intern (v := .e (.lam t b)) hwf ⟨ht, hb⟩ hi (by intro n e; cases e) fun c hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h1.or_left _
    · rw [List.mem_singleton.mp hc]; exact h2.or_right _

theorem covers_pi {t b : Handle} (hwf : st.WF) (ht : (st.decodeE t).isSome) (hb : (st.decodeE b).isSome) (hi : st.mkForallE2 t b = some (h, st')) (h1 : Covers T m1 (NamesOf st t))
    (h2 : Covers T m2 (NamesOf st b)) : Covers T (m1 ||| m2) (NamesOf st' h) :=
  covers_intern (v := .e (.forallE t b)) hwf ⟨ht, hb⟩ hi (by intro n e; cases e) fun c hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h1.or_left _
    · rw [List.mem_singleton.mp hc]; exact h2.or_right _

theorem covers_let {t w b : Handle} (hwf : st.WF) (ht : (st.decodeE t).isSome) (hw : (st.decodeE w).isSome) (hb : (st.decodeE b).isSome) (hi : st.mkLetE2 t w b = some (h, st'))
    (h1 : Covers T m1 (NamesOf st t)) (h2 : Covers T m2 (NamesOf st w)) (h3 : Covers T m3 (NamesOf st b)) : Covers T (m1 ||| m2 ||| m3) (NamesOf st' h) :=
  covers_intern (v := .e (.letE t w b)) hwf ⟨ht, hw, hb⟩ hi (by intro n e; cases e) fun c hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact (h1.or_left _).or_left _
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact (h2.or_right _).or_left _
      · rw [List.mem_singleton.mp hc]; exact h3.or_right _

theorem covers_proj {k e : Handle} {i : Nat} (hwf : st.WF) (hk : (st.decodeN k).isSome) (he : (st.decodeE e).isSome) (hi : st.mkProj2 k i e = some (h, st'))
    (h1 : Covers T m (NamesOf st e)) : Covers T m (NamesOf st' h) :=
  covers_intern (v := .e (.proj k i e)) hwf ⟨hk, he⟩ hi (by intro n e; cases e) fun c hc => by
    rw [List.mem_singleton.mp hc]; exact h1

/-- The node of a bound variable or of a literal has no children to go to. -/
theorem leaf_node {e : ConLeche.Expr} (hd : st.decodeE h = some e) (he : (∃ i, e = .bvar i) ∨ ∃ l, e = .lit l) : ∃ w, st.node? h = some (.e w) ∧ kidsU (.e w) = [] := by
  obtain ⟨w, hw⟩ := ConLecheX86.Link.dE_view hd
  refine ⟨w, node?_of_viewE hw, ?_⟩
  rw [Store.decodeE.eq_def, hw] at hd
  rcases he with ⟨i, rfl⟩ | ⟨l, rfl⟩ <;> cases w <;> first
    | rfl
    | (exfalso
       simp only [] at hd
       repeat' split at hd
       all_goals
         first
           | (cases hd; done)
           | (simp only [opt2_eq_some, opt3_eq_some, Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false, exists_const] at hd; done))

/-- **A bound variable has no level name**: any mask, whatever made it. -/
theorem covers_bvar {i : Nat} (hd : st.decodeE h = some (.bvar i)) (T : NTab) (m : BitVec 32) : Covers T m (NamesOf st h) := by
  obtain ⟨w, hw, hk⟩ := leaf_node hd (.inl ⟨i, rfl⟩)
  exact covers_leaf hw (by intro n e; cases e) hk T m

/-- **A literal has no level name**: any mask, whatever made it. -/
theorem covers_lit {l : ConLeche.Literal} (hd : st.decodeE h = some (.lit l)) (T : NTab) (m : BitVec 32) : Covers T m (NamesOf st h) := by
  obtain ⟨w, hw, hk⟩ := leaf_node hd (.inr ⟨l, rfl⟩)
  exact covers_leaf hw (by intro n e; cases e) hk T m

/-! ## The ids' clause -/

/-- **The masks of one kind of ids**: `cells` are the handles by id (0: unbound), `masks` the masks by id. For every bound id that has a mask, the mask covers the level names of
the node. Of an unbound id's mask nothing is said. -/
def MaskOK (T : NTab) (st : Store) (cells masks : List (BitVec 32)) : Prop :=
  ∀ i, i < masks.length → cells.getD i 0#32 ≠ 0#32 → Covers T (masks.getD i 0#32) (NamesOf st (cells.getD i 0#32).toNat)

/-- Every bound id's handle is a node (from the ids' law: every value decodes). -/
def Live (st : Store) (cells : List (BitVec 32)) : Prop := ∀ i, cells.getD i 0#32 ≠ 0#32 → ∃ w, st.node? (cells.getD i 0#32).toNat = some w

/-- What the text takes for the mask of the level `i`: its mask, and "beyond" from the end of the masks on. -/
def lmask (masks : List (BitVec 32)) (i : Nat) : BitVec 32 := if i < masks.length then masks.getD i 0#32 else beyond

variable {cells masks : List (BitVec 32)} {i : Nat}

/-- **The load of a level's mask**, with the text's test for an id from `2 ^ 17` on. -/
theorem MaskOK.lmask (h : MaskOK T st cells masks) (hne : cells.getD i 0#32 ≠ 0#32) : Covers T (Masks.lmask masks i) (NamesOf st (cells.getD i 0#32).toNat) := by
  unfold Masks.lmask
  split
  · exact h i ‹_› hne
  · exact .beyond T _

/-- **The table and the store have grown.** -/
theorem MaskOK.grow (h : MaskOK T st cells masks) (hT : T.Le T') (hwf : st.WF) (hX : Ext st st') (hl : Live st cells) : MaskOK T' st' cells masks := fun i hi hne => by
  obtain ⟨w, hw⟩ := hl i hne
  exact ((h i hi hne).grow hT).ext hwf hX hw

theorem getD_beyond {l : List (BitVec 32)} {i : Nat} (h : l.length ≤ i) : l.getD i 0#32 = 0#32 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]

theorem getD_set (l : List (BitVec 32)) (i : Nat) (v : BitVec 32) (j : Nat) : (l.set i v).getD j 0#32 = if j = i ∧ i < l.length then v else l.getD j 0#32 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  by_cases hj : j = i
  · subst hj
    by_cases hl : j < l.length
    · rw [ite_eq_left ⟨rfl, hl⟩, List.getElem?_set_self hl, Option.getD_some]
    · rw [ite_eq_right fun e => hl e.2, List.set_eq_of_length_le (Nat.le_of_not_lt hl)]
  · rw [ite_eq_right fun e => hj e.1, List.getElem?_set_ne fun e => hj e.symm]

/-- **An id is bound, its mask written behind the handle.** Where the id has no mask (a level from `2 ^ 17` on) nothing is asked, and `masks.set i m` is `masks`. -/
theorem MaskOK.bind (h : MaskOK T st cells masks) (v m : BitVec 32) (hc : i < masks.length → Covers T m (NamesOf st v.toNat)) : MaskOK T st (cells.set i v) (masks.set i m) := by
  intro j hj hne
  rw [List.length_set] at hj
  rw [getD_set] at hne ⊢
  rw [getD_set]
  by_cases hji : j = i
  · subst hji
    rw [ite_eq_left (c := j = j ∧ j < masks.length) ⟨rfl, hj⟩]
    split at hne
    · rename_i h'; rw [ite_eq_left h']; exact hc hj
    ·
      rename_i h'
      exact absurd (getD_beyond (Nat.le_of_not_lt fun e => h' ⟨rfl, e⟩)) hne
  · rw [ite_eq_right fun e => hji e.1] at hne ⊢
    rw [ite_eq_right fun e => hji e.1]
    exact h j hj hne

/-- **An id is bound to a node that any mask covers** (a bound variable, a literal, the level 0): the mask stays what it was. -/
theorem MaskOK.bind_none (h : MaskOK T st cells masks) (v : BitVec 32) (hc : ∀ m, Covers T m (NamesOf st v.toNat)) : MaskOK T st (cells.set i v) masks := by
  have := h.bind (i := i) v (masks.getD i 0#32) fun _ => hc _
  rwa [set_getD_self] at this

/-- **A mask written before its id is bound**, as the loops of `ps_lines` write it: of an unbound id's mask nothing is said. -/
theorem MaskOK.ahead (h : MaskOK T st cells masks) (h0 : cells.getD i 0#32 = 0#32) (m : BitVec 32) : MaskOK T st cells (masks.set i m) := by
  intro j hj hne
  rw [List.length_set] at hj
  by_cases hji : j = i
  · exact absurd h0 (hji ▸ hne)
  · rw [getD_set, ite_eq_right fun e => hji e.1]
    exact h j hj hne

/-- Nothing is bound: any masks. -/
theorem MaskOK.of_zero (T : NTab) (st : Store) (masks : List (BitVec 32)) (h : ∀ i, cells.getD i 0#32 = 0#32) : MaskOK T st cells masks := fun i _ hne => absurd (h i) hne

/-- **The reader's masks**: the names' table, the masks of the expressions (the first `xl` ids: `2 ^ 28`, or none) and of the levels (the first `2 ^ 17`), over the ids' maps. -/
structure MasksOK (T : NTab) (st : Store) (ex lv xm lm : List (BitVec 32)) (xl : Nat) : Prop where
  tab : T.OK
  lim : xl ≤ 2 ^ 28
  xlen : xm.length = xl
  llen : lm.length = 2 ^ 17
  ex : MaskOK T st ex xm
  lv : MaskOK T st lv lm

variable {ex lv xm lm : List (BitVec 32)} {xl : Nat}

/-- How many expressions have a mask, as the loads and the stores ask it. -/
theorem MasksOK.len (h : MasksOK T st ex lv xm lm xl) : xm.length = xl ∧ xl ≤ 2 ^ 28 := ⟨h.xlen, h.lim⟩

/-- A line that binds no level and no expression (a name line): the store has grown. -/
theorem MasksOK.grow (h : MasksOK T st ex lv xm lm xl) (hT' : T'.OK) (hT : T.Le T') (hwf : st.WF) (hX : Ext st st') (hx : Live st ex) (hl : Live st lv) : MasksOK T' st' ex lv xm lm xl :=
  ⟨hT', h.lim, h.xlen, h.llen, h.ex.grow hT hwf hX hx, h.lv.grow hT hwf hX hl⟩

/-- **A level line** binds the level `i` to `v`: its mask is written where `i < 2 ^ 17`. The table may have grown (a `param` line). -/
theorem MasksOK.level (h : MasksOK T' st' ex lv xm lm xl) (v m : BitVec 32) (hc : i < 2 ^ 17 → Covers T' m (NamesOf st' v.toNat)) :
    MasksOK T' st' ex (lv.set i v) xm (lm.set i m) xl :=
  ⟨h.tab, h.lim, h.xlen, by rw [List.length_set]; exact h.llen, h.ex, h.lv.bind v m fun hi => hc (h.llen ▸ hi)⟩

/-- The level 0 is bound (the reset of the ids): its mask is not written, or anything is. -/
theorem MasksOK.level_none (h : MasksOK T st ex lv xm lm xl) (v : BitVec 32) (hc : ∀ m, Covers T m (NamesOf st v.toNat)) : MasksOK T st ex (lv.set i v) xm lm xl :=
  ⟨h.tab, h.lim, h.xlen, h.llen, h.ex, h.lv.bind_none v hc⟩

/-- **An expression line** binds the expression `i` to `v` and writes its mask. -/
theorem MasksOK.expr (h : MasksOK T st ex lv xm lm xl) (v m : BitVec 32) (hc : i < xl → Covers T m (NamesOf st v.toNat)) : MasksOK T st (ex.set i v) lv (xm.set i m) lm xl :=
  ⟨h.tab, h.lim, by rw [List.length_set]; exact h.xlen, h.llen, h.ex.bind v m fun hi => hc (h.xlen ▸ hi), h.lv⟩

/-- The mask of an expression that is not bound yet. -/
theorem MasksOK.ahead (h : MasksOK T st ex lv xm lm xl) (h0 : ex.getD i 0#32 = 0#32) (m : BitVec 32) : MasksOK T st ex lv (xm.set i m) lm xl :=
  ⟨h.tab, h.lim, by rw [List.length_set]; exact h.xlen, h.llen, h.ex.ahead h0 m, h.lv⟩

/-- **The wiped maps**: of the masks only the lengths are asked. -/
theorem MasksOK.of_zero (hT : T.OK) (st : Store) (hx : ∀ i, ex.getD i 0#32 = 0#32) (hl : ∀ i, lv.getD i 0#32 = 0#32) (h0 : xl ≤ 2 ^ 28) (h1 : xm.length = xl) (h2 : lm.length = 2 ^ 17) :
    MasksOK T st ex lv xm lm xl := ⟨hT, h0, h1, h2, .of_zero T st xm hx, .of_zero T st lm hl⟩

/-! ## What bit 62 of a declaration's first word says -/

/-- **Every level name of `h` is in the list `P`.** -/
def OwnNames (st : Store) (P : List Handle) (h : Handle) : Prop := ∀ n, NameIn st n h → n ∈ P

/-- **The test of `pa_decl` over the masks of the type and of the value** gives it for both. -/
theorem page_names (hT : T.OK) {own o : BitVec 32} {P : List Handle} (ho : Own T own P) (e : o = own &&& 2147483647#32) (hpg : (o &&& pageBits) &&& ((o &&& pageBits) - 1#32) = 0#32)
    (hm : (m1 ||| m2) &&& ~~~o = 0#32) {t w : Handle} (h1 : Covers T m1 (NamesOf st t)) (h2 : Covers T m2 (NamesOf st w)) : OwnNames st P t ∧ OwnNames st P w :=
  ⟨page_test hT ho e hpg hm (h1.or_left m2), page_test hT ho e hpg hm (h2.or_right m1)⟩

theorem uAll_names {U : Handle → Option (List Handle)} {Q : Handle → Prop} : ∀ {cs : List Handle}, (∀ c ∈ cs, ∃ N, U c = some N ∧ ∀ n ∈ N, Q n) → ∃ N, uAll U cs = some N ∧ ∀ n ∈ N, Q n
  | [], _ => ⟨[], rfl, fun _ h => by cases h⟩
  | c :: cs, h => by
    obtain ⟨A, hA, h1⟩ := h c (List.mem_cons_self ..)
    obtain ⟨B, hB, h2⟩ := uAll_names (cs := cs) fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨A ++ B, by rw [uAll, hA, hB]; rfl, fun n hn => (List.mem_append.mp hn).elim (h1 n) (h2 n)⟩

/-- **The used-name function of the check** (`UsedSpec`) gives level names of the node, and it has an answer. -/
theorem used_names (hwf : st.WF) {U : Handle → Option (List Handle)} (hU : UsedSpec st U) : ∀ (h : Handle) {v : Node}, st.node? h = some v → LpKind v →
    ∃ N, U h = some N ∧ ∀ n ∈ N, NameIn st n h := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro v hv hk
    by_cases hlp : st.hasLP h = true
    · rw [hU.step hv hk hlp]
      have kids : ∃ N, uAll U (kidsU v) = some N ∧ ∀ n ∈ N, NameIn st n h := uAll_names fun c hc => by
        obtain ⟨w, hw, hwk⟩ := kid_node hwf hv c hc
        obtain ⟨N, hN, hs⟩ := ih c (hwf.kids_lt hv c (kidsU_kids hc)) hw hwk
        exact ⟨N, hN, fun n hn => .kid hv hc (hs n hn)⟩
      unfold stepU
      split
      · exact ⟨_, rfl, fun n hn => by rw [List.mem_singleton.mp hn]; exact .param hv⟩
      · exact kids
    · exact ⟨[], hU.cut hv hk (Bool.eq_false_iff.mpr hlp), fun _ h => by cases h⟩

/-- **What the pass over a declaration asks**: over the used-name function of its masks, every used name of the node is in the list. -/
theorem OwnNames.used (hwf : st.WF) {U : Handle → Option (List Handle)} (hU : UsedSpec st U) {P : List Handle} (h' : OwnNames st P h) (hd : (st.decodeE h).isSome) :
    ∃ N, U h = some N ∧ ∀ n ∈ N, n ∈ P := by
  obtain ⟨w, hw, hk⟩ := node_e hd
  obtain ⟨N, hN, hs⟩ := used_names hwf hU h hw hk
  exact ⟨N, hN, fun n hn => h' n (hs n hn)⟩

end ConLecheX86.F2.Prove.F1.Masks
