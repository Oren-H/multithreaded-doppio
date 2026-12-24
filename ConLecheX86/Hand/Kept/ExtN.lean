import ConLecheX86.M1.LinkRestrict
import ConLecheX86.M1.LinkBase
import ConLecheX86.M3k.CtxSwitch

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

namespace ConLecheX86.Hand.Kept

/-- `t` keeps every entry of `st` (the top and the capacity are free). -/
def ExtN (st t : Store) : Prop := ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → t.nodes[h]? = some ent

theorem Ext.toN {a b : Store} (hx : Ext a b) : ExtN a b := hx.nodes

theorem ExtN.refl (a : Store) : ExtN a a := fun _ _ he => he

theorem ExtN.trans {a b c : Store} (h1 : ExtN a b) (h2 : ExtN b c) : ExtN a c :=
  fun h ent he => h2 h ent (h1 h ent he)

theorem ExtN.trans_left {a b c : Store} (h1 : Ext a b) (h2 : ExtN b c) : ExtN a c :=
  fun h ent he => h2 h ent (h1.nodes h ent he)

/-- The store `b` with `a`'s capacity, `a`'s open context and a top at least `a`'s: the same entries. -/
def widen (a b : Store) : Store := { b with top := max a.top b.top, cap := a.cap, ctx := a.ctx }

theorem ExtN.lift {a b : Store} (hx : ExtN a b) : Ext a (widen a b) :=
  ⟨hx, Nat.le_max_left _ _, rfl, rfl⟩

theorem ExtN.node? {a b : Store} (hx : ExtN a b) {h : Handle} {v : Node} (hv : a.node? h = some v) :
    b.node? h = some v :=
  hx.lift.node? hv

theorem ExtN.viewE? {a b : Store} (hx : ExtN a b) {h : Handle} {v : NodeE} (hv : a.viewE? h = some v) :
    b.viewE? h = some v :=
  hx.lift.viewE? hv

/-- A decoded term reads the nodes and the open context. -/
theorem decodeE_extN {a b : Store} (hwb : b.WF) (hx : ExtN a b) (hc : b.ctx = a.ctx) {h : Handle} {E : Expr}
    (hd : a.decodeE h = some E) : b.decodeE h = some E := by
  have h1 := decodeE_ext hx.lift hd
  rwa [decodeE_congr (st := b) (st' := widen a b) (K := fun _ => true) hwb (fun _ _ _ _ _ _ => rfl) (fun _ _ => rfl) hc.symm h rfl] at h1

/-- Whatever is open in the two stores: a node that decodes decodes in every store that keeps the entries (a named variable to another number, perhaps). -/
theorem decodeE_someN {a b : Store} (hwb : b.WF) (hx : ExtN a b) {h : Handle} {E : Expr} (hd : a.decodeE h = some E) :
    ∃ E', b.decodeE h = some E' :=
  decodeE_some (G := a.ctx) hwb (decodeE_extN (b := b.withCtx a.ctx) (wf_withCtx hwb _) hx rfl hd) b.ctx

/-- The retopped store keeps every entry of a well-formed store. -/
theorem extN_retop {st : Store} (hwf : st.WF) (t c : Nat) :
    ExtN st (st.restrict (fun g => decide (g < st.top)) t c) := by
  intro h ent he
  rw [restrict_nodes, if_pos (by simpa using hwf.lt_top he)]
  exact he

end ConLecheX86.Hand.Kept
