import ConLecheX86.Hand.Kept.FrAskTab
import ConLecheX86.M3k.Model
import ConLecheX86.M4a.Env
import ConLecheX86.M1.LinkRestrict

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

namespace ConLecheX86.Hand.Kept.FrAsk

/-- The body of every kept rule is a node. -/
def RkLive (σ : RState) : Prop := ∀ (p r c b nf na : Nat), σ.hm.rk[p]? = some (.rule r c b nf na) → (σ.store.viewE? b).isSome = true

/-- The upper half of every word of the table of the heads that come back is a count below 16 or a node. -/
def HotLive (σ : RState) : Prop := ∀ x ∈ σ.hm.hot, x.toNat / 2 ^ 32 < 16 ∨ (σ.store.viewE? (x.toNat / 2 ^ 32)).isSome = true

/-- **The clause.** -/
def OK (_fe : EnvV) (σ : RState) (f : Img) : Prop :=
  TabOK (fun p => σ.hm.ask[p]?) f ∧ (∀ (p : Nat) (s : AskSlot), σ.hm.ask[p]? = some s → (σ.store.viewE? s.e).isSome = true) ∧
    FrRk.RkTab (fun p => σ.hm.rk[p]?) f.rk ∧ RkLive σ ∧ (σ.hm.hot = f.hot ∧ f.hot.length = ConLecheX86.Hand.Prove.F0.CellsLayout.HOT_WORDS) ∧ HotLive σ

/-- **A step that keeps the maps and the nodes keeps the clause.** -/
theorem OK.of_ask {fe fe' : EnvV} {σ σ' : RState} {f : Img} (h : OK fe σ f) (e : σ'.hm.ask = σ.hm.ask)
    (hn : ∀ v w, σ.store.viewE? v = some w → σ'.store.viewE? v = some w := by exact fun _ _ hv => hv) (er : σ'.hm.rk = σ.hm.rk := by first | rfl | assumption)
    (eh : σ'.hm.hot = σ.hm.hot := by first | rfl | assumption) : OK fe' σ' f := by
  unfold OK RkLive HotLive; rw [e, er, eh]
  have key : ∀ v, (σ.store.viewE? v).isSome = true → (σ'.store.viewE? v).isSome = true := fun v hv => by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hv
    rw [hn _ _ hw]; rfl
  exact ⟨h.1, fun p s hs => key _ (h.2.1 p s hs), h.2.2.1, fun p r c b nf na hs => key _ (h.2.2.2.1 p r c b nf na hs), h.2.2.2.2.1,
    fun x hx => (h.2.2.2.2.2 x hx).imp id (key _)⟩

/-- A store step of the knot keeps the clause. -/
theorem OK.ext {fe : EnvV} {σ : RState} {st' : Store} {f : Img} (h : OK fe σ f) (hx : Ext σ.store st') : OK fe { σ with store := st' } f :=
  h.of_ask rfl fun _ _ hv => hx.viewE? hv

/-- An install of one constant keeps the clause: the name word's write keeps every node. -/
theorem OK.install {fe fe' : EnvV} {σ : RState} {f : Img} {c : CInfoH} (h : OK fe σ f) :
    OK fe' { σ with store := (EnvT.pushConst σ.store fe.base c).1 } f :=
  h.of_ask rfl fun _ _ hv => (ConLecheX86.Link.setDecl_ext σ.store c.cv.name _).1.viewE? hv

/-- A retop keeps the clause: every node lies below the top, so the restricted store keeps it. -/
theorem OK.retop {fe : EnvV} {σ : RState} {f : Img} (t c : Nat) (hwf : σ.store.WF) (h : OK fe σ f) :
    OK fe { σ with store := σ.store.restrict (fun g => decide (g < σ.store.top)) t c } f := by
  refine h.of_ask rfl fun v w hv => ?_
  have hn := ConLecheX86.Link.node?_of_viewE hv
  have hk : σ.store.node? v = some (.e w) → (σ.store.restrict (fun g => decide (g < σ.store.top)) t c).node? v = some (.e w) := by
    intro h1
    obtain ⟨ent, he, hw⟩ := Option.map_eq_some_iff.mp (show (σ.store.nodes[v]?).map Entry.node = some (.e w) from h1)
    show ((σ.store.restrict (fun g => decide (g < σ.store.top)) t c).nodes[v]?).map Entry.node = some (.e w)
    rw [ConLecheX86.Link.restrict_nodes, ite_eq_left (by simpa using hwf.lt_top he), he]
    exact congrArg some hw
  unfold Store.viewE?
  rw [hk hn]

/-- The clause of the words alone. -/
theorem OK.tabOK {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) : TabOK (fun p => σ.hm.ask[p]?) f := h.1

/-- The second table's words stand for its map. -/
theorem OK.rkTab {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) : FrRk.RkTab (fun p => σ.hm.rk[p]?) f.rk := h.2.2.1

/-- The body of a kept rule is a node. -/
theorem OK.rkLive {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) : RkLive σ := h.2.2.2.1

/-- The third table's words are the state's, `HOT_WORDS` of them. -/
theorem OK.hots {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) : σ.hm.hot = f.hot ∧ f.hot.length = ConLecheX86.Hand.Prove.F0.CellsLayout.HOT_WORDS := h.2.2.2.2.1

/-- The upper half of each is a count or a node. -/
theorem OK.hotLive {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) : HotLive σ := h.2.2.2.2.2

/-- An empty table names nothing. -/
theorem HotLive.zero {σ : RState} {n : Nat} (e : σ.hm.hot = List.replicate n 0#64) : HotLive σ := fun x hx => by
  rw [e] at hx; rw [List.eq_of_mem_replicate hx]; exact .inl (by decide)

/-- **The zero side and the flush**: the emptied tables at a state whose maps are empty. -/
theorem OK.zero {fe fe' : EnvV} {σ σ' : RState} {f : Img} (h : OK fe σ f) (e : σ'.hm.ask = {}) (er : σ'.hm.rk = {})
    (eh : σ'.hm.hot = List.replicate ConLecheX86.Hand.Prove.F0.CellsLayout.HOT_WORDS 0#64) : OK fe' σ' (FrAsk.zero f) := by
  unfold OK RkLive; rw [e, er]
  refine ⟨⟨(TabOK.zero h.1).1.congr fun p _ => Std.HashMap.getElem?_empty, (TabOK.zero h.1).2⟩, (fun p s hs => by rw [Std.HashMap.getElem?_empty] at hs; exact nomatch hs), ?_,
    (fun p r c b nf na hs => by rw [Std.HashMap.getElem?_empty] at hs; exact nomatch hs),
    ⟨by rw [eh]; show _ = List.replicate f.hot.length 0#64; rw [h.hots.2], List.length_replicate.trans h.hots.2⟩, HotLive.zero eh⟩
  show FrRk.RkTab _ (List.replicate f.rk.length 0#64)
  rw [h.2.2.1.len]; exact FrRk.RkTab.empty.congr fun p _ => Std.HashMap.getElem?_empty

/-- The entry's image at a state whose maps are empty, at an address where the table does not wrap. -/
theorem OK.entry {b : BitVec 64} (hb : b.toNat + 33554432 < 2 ^ 64) (fe : EnvV) {σ : RState} (e : σ.hm.ask = {}) (er : σ.hm.rk = {})
    (eh : σ.hm.hot = List.replicate ConLecheX86.Hand.Prove.F0.CellsLayout.HOT_WORDS 0#64) : OK fe σ (FrAsk.entry b) := by
  unfold OK RkLive; rw [e, er]
  exact ⟨⟨(TabOK.entry hb).1.congr fun p _ => Std.HashMap.getElem?_empty, (TabOK.entry hb).2⟩, (fun p s hs => by rw [Std.HashMap.getElem?_empty] at hs; exact nomatch hs),
    FrRk.RkTab.empty.congr fun p _ => Std.HashMap.getElem?_empty, (fun p r c b nf na hs => by rw [Std.HashMap.getElem?_empty] at hs; exact nomatch hs),
    ⟨eh, List.length_replicate⟩, HotLive.zero eh⟩

/-- **Other words and the map that they stand for**, whose kept terms are nodes. -/
theorem OK.setUs {fe : EnvV} {σ : RState} {f : Img} {us : List (BitVec 32)} {m : Std.HashMap Nat AskSlot} (h : OK fe σ f) (hl : us.length = f.us.length)
    (ht : AskTab (fun p => m[p]?) us) (hv : ∀ (p : Nat) (s : AskSlot), m[p]? = some s → (σ.store.viewE? s.e).isSome = true) :
    OK fe { σ with hm := { σ.hm with ask := m } } (f.setUs us) := ⟨TabOK.setUs h.1 hl ht, hv, h.2.2⟩

/-- **Other words of the second table and the map that they stand for**, whose kept bodies are nodes. -/
theorem OK.setRk {fe : EnvV} {σ : RState} {f : Img} {ws : List (BitVec 64)} {m : Std.HashMap Nat RkSlot} (h : OK fe σ f) (ht : FrRk.RkTab (fun p => m[p]?) ws)
    (hv : ∀ (p r c b nf na : Nat), m[p]? = some (.rule r c b nf na) → (σ.store.viewE? b).isSome = true) :
    OK fe { σ with hm := { σ.hm with rk := m } } { f with rk := ws } := ⟨h.1, h.2.1, ht, hv, h.2.2.2.2⟩

/-- **Other words of the third table**, whose upper halves are counts or nodes. -/
theorem OK.setHot {fe : EnvV} {σ : RState} {f : Img} {ws : List (BitVec 64)} (h : OK fe σ f) (hl : ws.length = f.hot.length)
    (hv : ∀ x ∈ ws, x.toNat / 2 ^ 32 < 16 ∨ (σ.store.viewE? (x.toNat / 2 ^ 32)).isSome = true) :
    OK fe { σ with hm := { σ.hm with hot := ws } } { f with hot := ws } := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ⟨rfl, hl.trans h.hots.2⟩, hv⟩

/-- The map with one more entry holds nodes. -/
theorem live_insert {st : Store} {m : Std.HashMap Nat AskSlot} (h : ∀ (p : Nat) (s : AskSlot), m[p]? = some s → (st.viewE? s.e).isSome = true) {i : Nat} {a : AskSlot}
    (ha : (st.viewE? a.e).isSome = true) : ∀ (p : Nat) (s : AskSlot), (m.insert i a)[p]? = some s → (st.viewE? s.e).isSome = true := fun p s hs => by
  rw [Std.HashMap.getElem?_insert] at hs
  split at hs
  · cases hs; exact ha
  · exact h p s hs

/-- The map with one more entry, at a place. -/
theorem get_insert (m : Std.HashMap Nat AskSlot) (p : Nat) (s : AskSlot) (q : Nat) : (m.insert p s)[q]? = if q = p then some s else m[q]? := by
  rw [Std.HashMap.getElem?_insert]
  by_cases he : p = q
  · subst he; simp
  · simp [he, Ne.symm he]

end ConLecheX86.Hand.Kept.FrAsk
