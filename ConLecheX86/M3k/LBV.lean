module

public import ConLecheX86.M3b.ProjGuard
public import ConLecheX86.M1.LinkIntern

@[expose] public section

namespace ConLecheX86.Model

open ConLeche ConLecheX86.Link ConLecheX86.Model.Store

/-! ## Store growth keeps the walk -/

/-- Store growth keeps the model's loose-bvar walk at every handle that has a node (under `WF`). -/
theorem looseBVarInS_ext {st st' : Store} (hwf : st.WF) (hx : Ext st st') (w : Nat) :
    ∀ (h : Handle) (d : Nat), (st.nodes[h]?).isSome →
      looseBVarInS st' w h d = looseBVarInS st w h d := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro d hpres
    obtain ⟨ent, he⟩ := Option.isSome_iff_exists.mp hpres
    have he' := hx.nodes h ent he
    have hnode : st.node? h = some ent.node := by unfold node?; rw [he]; rfl
    have hnode' : st'.node? h = some ent.node := by unfold node?; rw [he']; rfl
    have hview : st'.viewE? h = st.viewE? h := by unfold viewE?; rw [hnode, hnode']
    have hcut : lbrCut st' h d = lbrCut st h d := by
      unfold lbrCut Store.lbr hdrD hdr?; rw [he, he']
    rw [looseBVarInS.eq_def st' w h d, looseBVarInS.eq_def st w h d, hcut, hview]
    cases hv : st.viewE? h with
    | none => rfl
    | some v =>
      have hn := node?_of_viewE hv
      have hlt := hwf.kids_lt hn
      have hd : (st.decodeE h).isSome := hwf.decodes_node hn
      rw [decodeE_view_lt hv hlt] at hd
      have pres : ∀ {c : Handle}, (st.decodeE c).isSome → (st.nodes[c]?).isSome :=
        fun hc => isSome_nodes_of_decodeE hc
      cases v with
      | app f a =>
        simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies,
          implies_true, and_true] at hlt
        simp only [opt2_isSome, Bool.and_eq_true] at hd
        simp only [hlt, ih f hlt.1 d (pres hd.1), ih a hlt.2 d (pres hd.2)]
      | lam ty b =>
        simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies,
          implies_true, and_true] at hlt
        simp only [opt2_isSome, Bool.and_eq_true] at hd
        simp only [hlt, ih ty hlt.1 d (pres hd.1), ih b hlt.2 (d + 1) (pres hd.2)]
      | forallE ty b =>
        simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies,
          implies_true, and_true] at hlt
        simp only [opt2_isSome, Bool.and_eq_true] at hd
        simp only [hlt, ih ty hlt.1 d (pres hd.1), ih b hlt.2 (d + 1) (pres hd.2)]
      | letE ty v b =>
        simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies,
          implies_true, and_true] at hlt
        simp only [opt3_isSome, Bool.and_eq_true] at hd
        simp only [hlt, ih ty hlt.1 d (pres hd.1.1), ih v hlt.2.1 d (pres hd.1.2),
          ih b hlt.2.2 (d + 1) (pres hd.2)]
      | proj sn i e =>
        simp only [Node.kids, List.forall_mem_cons, List.not_mem_nil, false_implies,
          implies_true, and_true] at hlt
        simp only [opt2_isSome, Bool.and_eq_true] at hd
        simp only [hlt, ih e hlt.2 d (pres hd.2)]
      | _ => rfl

/-! ## The invariant -/

/-- **LBV's invariant**: every slot (written since LBV was last emptied) holds, for a handle with a node, the
answer of the walk `looseBVarInS` at the current store, at its own cursor `c` and width `w`. -/
def LBVOK (s : RState) : Prop :=
  ∀ (i : Nat) (sl : LbvSlot), s.lbv[i]? = some sl →
    (s.store.nodes[sl.e]?).isSome ∧ looseBVarInS s.store sl.w sl.e sl.c = some sl.r

/-- `LBVOK` reads only the store and `lbv`. -/
theorem LBVOK.congr {s s' : RState} (h : LBVOK s) (hst : s'.store = s.store) (hl : s'.lbv = s.lbv) :
    LBVOK s' := by
  intro i sl hsl
  rw [hl] at hsl
  rw [hst]
  exact h i sl hsl

theorem LBVOK_of_empty {s : RState} (h : s.lbv = {}) : LBVOK s := by
  intro i sl hsl
  rw [h, Std.HashMap.getElem?_empty] at hsl
  cases hsl

/-- At the entry LBV is empty (the machine's region is zero). -/
theorem LBVOK_init (st : Store) (inLen : Nat) : LBVOK (RState.init st inLen) := LBVOK_of_empty rfl

/-- Emptying LBV re-establishes the invariant (whatever the store did). -/
theorem LBVOK.empty (s : RState) : LBVOK { s with lbv := {} } := LBVOK_of_empty rfl

/-- A put of the walk's answer, for a handle with a node, keeps the invariant. -/
theorem LBVOK.put {s : RState} (h : LBVOK s) (i : Nat) {e : Handle} {c w : Nat} {r : Bool}
    (hp : (s.store.nodes[e]?).isSome) (hr : looseBVarInS s.store w e c = some r) :
    LBVOK { s with lbv := s.lbv.insert i ⟨e, c, w, r⟩ } := by
  intro j sl hsl
  simp only [Std.HashMap.getElem?_insert, beq_iff_eq] at hsl
  split at hsl
  · cases hsl; exact ⟨hp, hr⟩
  · exact h j sl hsl

/-- Store growth (under `WF`) keeps the invariant: no handle is reused, and the walk at a handle with a node
does not change. -/
theorem LBVOK.store_ext {s : RState} (h : LBVOK s) (hwf : s.store.WF) {st' : Store} (hx : Ext s.store st') :
    LBVOK { s with store := st' } := by
  intro i sl hsl
  obtain ⟨hp, hr⟩ := h i sl hsl
  obtain ⟨ent, he⟩ := Option.isSome_iff_exists.mp hp
  refine ⟨?_, ?_⟩
  · show (st'.nodes[sl.e]?).isSome
    rw [hx.nodes _ _ he]; rfl
  · show looseBVarInS st' sl.w sl.e sl.c = some sl.r
    rw [looseBVarInS_ext hwf hx sl.w sl.e sl.c hp]; exact hr

/-- A slot answers the walk at its own key and width. -/
theorem LBVOK.answer {s : RState} (h : LBVOK s) {i : Nat} {sl : LbvSlot} (hsl : s.lbv[i]? = some sl) :
    looseBVarInS s.store sl.w sl.e sl.c = some sl.r := (h i sl hsl).2

/-- THE PROBE (`has_loose_bvar_in_go_m`'s hit): the slot of `(e, c)` whose key and width match answers the walk
of `e` at cursor `c` and width `w`. -/
theorem LBVOK.probe {s : RState} (h : LBVOK s) {e : Handle} {c w : Nat} {sl : LbvSlot}
    (hsl : s.lbv[lbvSlot e c]? = some sl) (he : sl.e = e) (hc : sl.c = c) (hw : sl.w = w) :
    looseBVarInS s.store w e c = some sl.r := by
  have := h.answer hsl
  rw [he, hc, hw] at this
  exact this

end ConLecheX86.Model
