import ConLecheX86.F2.Prove.F9.FlushInstWF
import ConLecheX86.F2.Prove.F9.ClCheckCapAcceptT
import ConLecheX86.M6.PinsLinkNode
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Prove.F9.FlushInst

theorem tiles_of_node_below {st st' : Store} {a b : Nat}
    (hk : ∀ h, h < b → st'.node? h = st.node? h) (ht : TilesS2 st a b) : TilesS2 st' a b := by
  induction ht with
  | refl a => exact .refl a
  | node a b ent he hrest ih =>
    have hw : 0 < ent.node.units := Node.units_pos ent.node
    have hle := hrest.le
    have hab : a < b := by omega
    have hn := hk a hab
    cases h' : st'.nodes[a]? with
    | none => simp [Store.node?, h', he] at hn
    | some ent' =>
      have hent : ent'.node = ent.node := by simpa [Store.node?, h', he] using hn
      refine .node a b ent' h' ?_
      rw [hent]
      exact ih hk
  | pad a b hodd hnone hrest ih =>
    have hle := hrest.le
    have hn := hk a (by omega)
    have h' : st'.nodes[a]? = none := by
      cases h2 : st'.nodes[a]? with
      | none => rfl
      | some e => simp [Store.node?, h2, hnone] at hn
    exact .pad a b hodd h' (ih hk)

section
variable [XHost] {L2 : Lim2} {O : Outer L2} (C : CapView O)

/-- **What every part of the flush keeps**: the promotion top does not go down, the decodes and the nodes below
the old top are kept, and `FlSemW`. `FlStoreW` without its last clause, with `FlSemW`. -/
def KeepW (σ : St L2) (g : DG O) (σ' : St L2) (g' : DG O) : Prop :=
  C.pt g.o ≤ C.pt g'.o ∧
    ConLecheX86.Link.Kept.DecKept σ.rs.store σ'.rs.store (fun h => decide (h < C.pt g.o)) ∧
    (∀ h, h < C.pt g.o → σ'.rs.store.node? h = σ.rs.store.node? h) ∧
    ConLecheX86.F2.Prove.F9.ClCheckCap.FlSemW σ σ'

theorem KeepW.refl (σ : St L2) (g : DG O) : KeepW C σ g σ g :=
  ⟨Nat.le_refl _, ConLecheX86.Link.Kept.DecKept.refl _ _, fun _ _ => rfl, rfl, fun hI => ⟨hI, rfl, rfl⟩⟩

theorem KeepW.trans {σ σ1 σ2 : St L2} {g g1 g2 : DG O} (k1 : KeepW C σ g σ1 g1) (k2 : KeepW C σ1 g1 σ2 g2) :
    KeepW C σ g σ2 g2 := by
  obtain ⟨p1, d1, n1, s1⟩ := k1
  obtain ⟨p2, d2, n2, s2⟩ := k2
  have hK : ∀ h, (fun h => decide (h < C.pt g.o)) h = true → (fun h => decide (h < C.pt g1.o)) h = true := by
    intro h hh
    simp only [decide_eq_true_eq] at hh ⊢
    omega
  refine ⟨Nat.le_trans p1 p2, ?_, ?_, ?_⟩
  · exact ⟨d2.ctx.trans d1.ctx, fun G h x hh hd => d2.eAt G h x (hK h hh) (d1.eAt G h x hh hd),
      fun h x hh hd => d2.n h x (hK h hh) (d1.n h x hh hd),
      fun h x hh hd => d2.l h x (hK h hh) (d1.l h x hh hd),
      fun h x hh hd => d2.ls h x (hK h hh) (d1.ls h x hh hd)⟩
  · intro h hh
    rw [n2 h (Nat.lt_of_lt_of_le hh p1), n1 h hh]
  · refine ⟨s2.1.trans s1.1, fun hI => ?_⟩
    obtain ⟨i1, e1, q1⟩ := s1.2 hI
    obtain ⟨i2, e2, q2⟩ := s2.2 i1
    exact ⟨i2, e2.trans e1, q2.trans q1⟩

structure TiledW4 (σ : St L2) (g : DG O) : Prop where
  tiled : σ.rs.store.TiledS2 (C.pt g.o)
  pos : 1 ≤ C.pt g.o
  pt_sb : C.pt g.o ≤ C.sb g.o
  sb_lt : C.sb g.o ≤ 2 ^ 32
  wkinl : WkInlBelow σ (C.pt g.o)
  pl_sb : C.pl g.o = C.sb g.o
  es_dvd : 8 ∣ (C.es g.o - g.w.env.eb).toNat
  ss_le : (C.es g.o - g.w.env.eb).toNat / 8 ≤ g.w.env.et
  env_fit : g.w.env.eb.toNat + 8 * g.w.env.ews.length < 2 ^ 64
  scan_below : ScanBelow σ g.w.env (scanW C g) (C.sb g.o)
  /-- no node between the promotion top and the scratch base (`TiledW.z_empty`; after the promotion the top is the
  promoted store's top, above which a well-formed store has no node) -/
  z_empty : ∀ h : Handle, C.pt g.o ≤ h → h < C.sb g.o → σ.rs.store.nodes[h]? = none
  /-- every constant's name is below the promotion top (`TiledW.names_low`) -/
  names_low : ∀ (k : Nat) (c : CInfoH), σ.env.consts[k]? = some c → c.cv.name < C.pt g.o
  /-- every record lies below the scan mark (after the promotion the mark is ENV's top), so `TiledW.fire_dead`
  holds with nothing to show -/
  off_below : ∀ (k o : Nat), g.w.env.off[k]? = some o → o < scanW C g
  /-- `TiledW.bools_low`: the empty level list and the two boolean constants are interned below the promotion
  top. The promotion ends here, so the zero step builds `TiledW.bools_low` from this field and its own node
  agreement (`BoolsLow.mono`); without it the zero step has nothing to build it from -/
  bools_low : ConLecheX86.Prove.Cap16.ZeroAfter.BoolsLow σ.rs.store σ.wk (C.pt g.o)
  /-- `TiledW.inl`: the two inline handles decode -/
  inl : ConLecheX86.Link.InlineOK σ.rs.store σ.inl.1 σ.inl.2
  /-- `TiledW.pins_low`: every pinned slot that decodes holds a handle below the promotion top -/
  pins_low : ConLecheX86.Prove.F9.PinsLow g.w.hs (C.pt g.o)
  /-- `TiledW.pt_edge`: the unit below the promotion top that follows a node's end has tag byte 0 (after the
  promotion the promotion top is the promoted store's top: `TopEdgeZ2.edgeZAt`) -/
  pt_edge : ConLecheX86.Model.Store.EdgeZAt σ.rs.store g.w.img.us (C.pt g.o)
  pt_pads : ConLecheX86.Model.Store.PadsBelow σ.rs.store g.w.img.us (C.pt g.o)
  /-- `TiledW.pt_room`: three more units behind a node of three units that ends below the promotion top lie below the
  scratch base (after the promotion from the promoted image's `behind`, whose arena is the zone long) -/
  pt_room : ConLecheX86.Prove.Store.RoomAt σ.rs.store (C.pt g.o) (C.sb g.o)
  /-- `TiledW.sb_room`: the scratch base lies at least two units below the arena's end -/
  sb_room : C.sb g.o + 2 ≤ C.ae g.o
  /-- `TiledW.fl_pt`: the arena's floor lies at or below the promotion top -/
  fl_pt : g.w.img.fl ≤ C.pt g.o
  /-- `TiledW.second`: the pairs' second home is empty (the state after the promotion is the model's flush, whose map is empty) -/
  second : σ.rs.second = ∅

omit [XHost] in
/-- **Every record offset of an `EnvRep` lies below ENV's top** (`crec`'s `o + 6 ≤ et`). -/
theorem off_lt_et {st : Store} {V : ConLecheX86.Model.EnvV} {img : ConLecheX86.Prove.Store.StoreImg2}
    {e : ConLecheX86.Prove.Env.EnvImg} (hrep : ConLecheX86.F2.Prove.Env.EnvRep st V img e) {k o : Nat}
    (ho : e.off[k]? = some o) : o < e.et := by
  have hk : k < e.off.length := (List.getElem?_eq_some_iff.mp ho).1
  rw [hrep.off_len] at hk
  have h6 := (hrep.crec k _ o (Array.getElem?_eq_getElem hk) ho).1
  omega

/-- **A keep step that ends tiled is the flush relation.** -/
theorem flStoreW_of_keep {σ σ' : St L2} {g g' : DG O} (k : KeepW C σ g σ' g') (hT : TiledW C σ' g') :
    FlStoreW C σ g σ' g' ∧ ConLecheX86.F2.Prove.F9.ClCheckCap.FlSemW σ σ' :=
  ⟨⟨k.1, k.2.1, k.2.2.1, hT⟩, k.2.2.2⟩

omit [XHost] in
theorem edgeZAt_of_below {st st' : Store} {us us' : List (BitVec 32)} {PT : Nat}
    (hz : ConLecheX86.Model.Store.EdgeZAt st us PT) (hk : ∀ h, h < PT → st'.node? h = st.node? h)
    (hu : us'.getD (PT - 1) 0 = us.getD (PT - 1) 0) : ConLecheX86.Model.Store.EdgeZAt st' us' PT := by
  intro h e he hend
  have hpos := Node.units_pos e.node
  have hlt : h < PT := by ((try simp only [Handle] at *); omega)
  have h1 := hk h hlt
  simp only [Store.node?, he, Option.map_some] at h1
  cases hc : st.nodes[h]? with
  | none => rw [hc] at h1; cases h1
  | some e0 =>
    rw [hc] at h1
    have hee : e.node = e0.node := Option.some.inj h1
    rw [hu]
    exact hz h e0 hc (by rw [← hee]; exact hend)

end

end ConLecheX86.F2.Prove.F9.FlushInst
