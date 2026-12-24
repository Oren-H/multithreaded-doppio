import ConLecheX86.F2.Store.StretchW2
import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.F9.M3RU5
import X86WP.Heap.Extra
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.Prove.F9.DeclIface
import ConLecheX86.Prove.F1.DeclView
import ConLecheX86.M4a.Real
import ConLecheX86.M1.Layout
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.Prove.Store.TabsZero
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Core2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.IfaceWhole

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.Prove.Store (StoreCells2 StoreAcc2 StoreImg2)
open ConLecheX86.Prove.Env (EnvImg EnvGeom)
open ConLecheX86.Prove.View hiding WholeImg WholeCells WholeRep WholeAcc WholeLaws wholeKView wEnvCells wEnvOK
  wEnvAcc wEnv wT wTGeom KeptW keptCellsW keptAccW keptGeomW KeptOKW keptOKW
open_if_ns ConLecheX86.F2.Prove.View
open ConLecheX86.Prove.F1.Decl (RecAt declTag)
open ConLecheX86.Model.Layout (W_END W_ARENA C_STACK_SLACK)

namespace ConLecheX86.F2.Prove.F9.IfaceWhole
open_if_ns ConLecheX86.Prove.F9.IfaceWhole
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9

/-- The core the checker runs (`theCheckerM3R`'s). -/
noncomputable abbrev CW (L2 : Lim2) : CoreI := knotCoreF2 L2 (knotBodiesF2 L2)

/-- The declaration level's state of the checker (M4a's `DS` over the knot's core). -/
abbrev St (L2 : Lim2) : Type := DS (CW L2)

/-- The reduction state of a declaration-level state. -/
abbrev St.rs {L2 : Lim2} (σ : St L2) : RState := σ.core

/-- The environment view of a state at the declaration level: the table, no overlay, the well-known names. -/
def fvW {L2 : Lim2} (σ : St L2) : EnvV := EnvV.ofT σ.env σ.wk

attribute [local irreducible] ConLecheX86.Model.knotHF2 in
/-- **The areas outside the reduction state** (the pins area, F11's areas, the parser's areas, ...): their
families' view, with what an install keeps of them. -/
structure Outer [XHost] (L2 : Lim2) where
  O : Type
  cells : BitVec 64 → BitVec 64 → St L2 → O → SepProp
  grows : St L2 → O → St L2 → O → Prop
  grows_refl : ∀ σ o, grows σ o σ o
  grows_trans : ∀ {a b c : St L2} {oa ob oc : O}, grows a oa b ob → grows b ob c oc → grows a oa c oc

attribute [local irreducible] ConLecheX86.Model.knotHF2 in
/-- **The layout ghost**: the whole image of the reduction state, the `S_STACK_LIMIT` word, the fuel word's value, the outer areas. -/
structure DG [XHost] {L2 : Lim2} (O : Outer L2) where
  w : WholeImg
  lim : BitVec 64
  phi : Nat
  o : O.O

section
variable [XHost] {L2 : Lim2} (O : Outer L2)

/-- The ENV_TOP word (S + 1256) of a layout. -/
def topW (_S _B : BitVec 64) (g : DG O) : BitVec 64 := g.w.env.eb + BitVec.ofNat 64 (8 * g.w.env.et)

def PureW (S B : BitVec 64) (σ : St L2) (g : DG O) : Prop :=
  WholeRep L2 (fvW σ) g.w σ.rs ∧ (ConLecheX86.Prove.F9.IfaceWhole.AccW S B → WholeAcc S B g.w) ∧ g.phi ≤ ConLecheX86.Prove.F7.fuelTop ∧
    8192 + 4 * g.w.hs.length ≤ W_END ∧ ConLecheX86.Prove.Store.TabsZeroOK2 g.w.img g.w.tv.gen ∧ σ.rs.store.ctx = []

def RestW (S B : BitVec 64) (σ : St L2) (g : DG O) : SepProp :=
  ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗ O.cells S B σ g.o ∗ ⌜PureW O S B σ g⌝

/-- **The view without the ENV_TOP word.** -/
def VRW (S B : BitVec 64) (σ : St L2) (g : DG O) : SepProp :=
  StoreCells2 B S g.w.img ∗ wT.cells S g.w.tv ∗ ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR S g.w.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗
    keptCellsW S B g.w.kept ∗ RestW O S B σ g

/-- **The view** of a state laid out as `g`: the ENV_TOP word, then the rest. -/
def VW (S B : BitVec 64) (σ : St L2) (g : DG O) : SepProp :=
  ((S + 1256#64) ↦₆₄ topW O S B g) ∗ VRW O S B σ g

/-- **The view is the whole cells and the rest**: the form the knot's callees take (`KCells` at
`wholeKView L` is `WholeCells` by `rfl`, `kcells_whole`). -/
theorem v_whole (S B : BitVec 64) (σ : St L2) (g : DG O) :
    VW O S B σ g = (WholeCells S B g.w ∗ RestW O S B σ g) := by
  simp only [VW, VRW, topW, WholeCells, wEnvCells, ConLecheX86.Prove.Env.EnvCells, ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR]
  ac_rfl

/-- A live node of the state's store, a u32 handle. -/
def LiveW (σ : St L2) (h : Handle) : Prop := (σ.rs.store.node? h).isSome ∧ h < 2 ^ 32

/-- A live NAME node. -/
def LiveN (σ : St L2) (h : Handle) : Prop := LiveW σ h ∧ ∃ v, σ.rs.store.node? h = some (.n v)

/-- A live EXPRESSION node that decodes (`hdr` reads its header, `infer` asks an expression). -/
def LiveE (σ : St L2) (h : Handle) : Prop := LiveW σ h ∧ (σ.rs.store.decodeE h).isSome

/-- The handles of a record by kind. -/
def RecHandlesW (σ : St L2) : DeclH → Prop
  | .defnDecl cvF2 v _ => (LiveN σ cvF2.name ∧ LiveE σ cvF2.type) ∧ LiveE σ v
  | .thmDecl cvF2 v => (LiveN σ cvF2.name ∧ LiveE σ cvF2.type) ∧ LiveE σ v
  | .opaqueDecl cvF2 v => (LiveN σ cvF2.name ∧ LiveE σ cvF2.type) ∧ LiveE σ v
  | .axiomDecl cvF2 => LiveN σ cvF2.name ∧ LiveE σ cvF2.type
  | .quotDecl _ cvF2 => LiveN σ cvF2.name ∧ LiveE σ cvF2.type
  | .indDecl .. => True

/-- **A record is live** (the front's `RecOk`): it decodes on the state's store, and its handles are live by kind. -/
def RecLiveW (σ : St L2) (r : DeclH) : Prop := (σ.rs.store.decD r).isSome ∧ RecHandlesW σ r ∧ σ.rs.store.ctx = []

def NewAtW (g g' : DG O) : Prop :=
  (g'.w.env.off[g.w.env.off.length]?).getD g'.w.env.et = g.w.env.et

def FireNewW (g : DG O) (σ' : St L2) (g' : DG O) : Prop :=
  ∀ (k o : Nat), g.w.env.off.length ≤ k → g'.w.env.off[k]? = some o →
    ∀ (ws : List (BitVec 64)) (st : Store), (∀ j, j < g'.w.env.et → ws.getD j 0#64 = g'.w.env.ews.getD j 0#64) →
      σ'.rs.store.top ≤ st.top → (∀ x, (σ'.rs.store.node? x).isSome → (st.node? x).isSome) →
        ConLecheX86.Prove.Env.Laid.FireDead ws st o

/-- **The three hot tables keep their place and size**: T_APP, T_LAM and T_PI keep their base and log size. They never move or
resize in a run, and `cap_zero_words`' premises on them (`ZeroOK`: the size floor, the alignment, no
wrap) read only these, since a hot table's slot count is `2 ^ lg`. -/
def HotGeomW (img img' : StoreImg2) : Prop :=
  (img'.tapp.base = img.tapp.base ∧ img'.tapp.lg = img.tapp.lg ∧ img'.tlam.base = img.tlam.base ∧
    img'.tlam.lg = img.tlam.lg ∧ img'.tpi.base = img.tpi.base ∧ img'.tpi.lg = img.tpi.lg) ∧ img'.fl = img.fl ∧ img'.old = img.old

theorem hotGeomW_refl (img : StoreImg2) : HotGeomW img img := ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem hotGeomW_trans {a b c : StoreImg2} (h1 : HotGeomW a b) (h2 : HotGeomW b c) : HotGeomW a c := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, a7, a8⟩ := h1
  obtain ⟨⟨b1, b2, b3, b4, b5, b6⟩, b7, b8⟩ := h2
  exact ⟨⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩, b7.trans a7, b8.trans a8⟩

def GrowsW (σ : St L2) (g : DG O) (σ' : St L2) (g' : DG O) : Prop :=
  σ.rs.store.Ext σ'.rs.store ∧ σ.env.consts.toList <+: σ'.env.consts.toList ∧ σ'.wk = σ.wk ∧
    σ'.pins = σ.pins ∧ EnvGeom g.w.env g'.w.env ∧ g.w.env.et ≤ g'.w.env.et ∧
    (∀ j, j < g.w.env.et → g'.w.env.ews.getD j 0#64 = g.w.env.ews.getD j 0#64) ∧
    g.w.env.off <+: g'.w.env.off ∧ wTGeom g.w.tv g'.w.tv ∧ keptGeomW g.w.kept g'.w.kept ∧
    g'.w.img.us.length = g.w.img.us.length ∧ g'.w.hs = g.w.hs ∧ g'.lim = g.lim ∧ NewAtW O g g' ∧
    O.grows σ g.o σ' g'.o ∧ HotGeomW g.w.img g'.w.img ∧ FireNewW O g σ' g' ∧
    ConLecheX86.F2.Prove.F7.KPadsKept σ.rs.store σ'.rs.store g.w.img g'.w.img

/-- **The arena is laid out up to a declaration's later root**: from its first node to the later of the type and the value of a definition, a
theorem or an opaque constant the nodes lie end to end (`Stretch`). The pass over a declaration's nodes walks a part of this way. -/
def StretchW (σ : St L2) (g : DG O) : DeclH → Prop
  | .defnDecl cv v _ => σ.rs.store.Stretch g.w.img.us 2 (max cv.type v)
  | .thmDecl cv v => σ.rs.store.Stretch g.w.img.us 2 (max cv.type v)
  | .opaqueDecl cv v => σ.rs.store.Stretch g.w.img.us 2 (max cv.type v)
  | _ => True

/-- A grown layout keeps the stretch. -/
theorem StretchW.grows {σ σ' : St L2} {g g' : DG O} (hg : GrowsW O σ g σ' g') : ∀ {r : DeclH}, StretchW O σ g r → StretchW O σ' g' r := by
  obtain ⟨hx, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hk⟩ := hg
  intro r h
  cases r with
  | defnDecl cv v hint => exact ConLecheX86.Model.Store.Stretch.grow hx hk h
  | thmDecl cv v => exact ConLecheX86.Model.Store.Stretch.grow hx hk h
  | opaqueDecl cv v => exact ConLecheX86.Model.Store.Stretch.grow hx hk h
  | _ => trivial

/-- Other units from the top on keep it. -/
theorem StretchW.units {σ : St L2} {g g' : DG O} (hu : ∀ u, u < σ.rs.store.top → g'.w.img.us.getD u 0 = g.w.img.us.getD u 0) :
    ∀ {r : DeclH}, StretchW O σ g r → StretchW O σ g' r := by
  intro r h
  cases r with
  | defnDecl cv v hint => exact ConLecheX86.Model.Store.Stretch.grow (Store.Ext.refl _) (fun u h _ => hu u h) h
  | thmDecl cv v => exact ConLecheX86.Model.Store.Stretch.grow (Store.Ext.refl _) (fun u h _ => hu u h) h
  | opaqueDecl cv v => exact ConLecheX86.Model.Store.Stretch.grow (Store.Ext.refl _) (fun u h _ => hu u h) h
  | _ => trivial

theorem max_root {σ : St L2} {t v : Handle} (ht : LiveE σ t) (hv : LiveE σ v) : (∃ e : Entry, σ.rs.store.nodes[max t v]? = some e) ∧ (max t v = t ∨ max t v = v) := by
  have h : ∀ x, LiveE σ x → ∃ e : Entry, σ.rs.store.nodes[x]? = some e := fun x hx => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hx.1.1
    obtain ⟨e, he, -⟩ := ConLecheX86.Model.Store.nodes_of_node? hv
    exact ⟨e, he⟩
  rcases Nat.le_total t v with hl | hl
  · rw [Nat.max_eq_right hl]; exact ⟨h v hv, .inr rfl⟩
  · rw [Nat.max_eq_left hl]; exact ⟨h t ht, .inl rfl⟩

theorem stretchW_all {σ : St L2} {g : DG O} {r : DeclH} (hr : RecHandlesW σ r) (hs : ∀ b (e : Entry), σ.rs.store.nodes[b]? = some e → σ.rs.store.Stretch g.w.img.us 2 b) :
    StretchW O σ g r := by
  cases r with
  | defnDecl cv v hint => obtain ⟨⟨e, he⟩, -⟩ := max_root hr.1.2 hr.2; exact hs _ e he
  | thmDecl cv v => obtain ⟨⟨e, he⟩, -⟩ := max_root hr.1.2 hr.2; exact hs _ e he
  | opaqueDecl cv v => obtain ⟨⟨e, he⟩, -⟩ := max_root hr.1.2 hr.2; exact hs _ e he
  | _ => trivial

/-- **A record is live in a layout**: it is live in the state, and the arena is laid out up to its later root. -/
def LiveGW (σ : St L2) (g : DG O) (r : DeclH) : Prop := (σ.rs.store.decD r).isSome ∧ RecHandlesW σ r ∧ σ.rs.store.ctx = [] ∧ StretchW O σ g r

theorem LiveGW.rec {σ : St L2} {g : DG O} {r : DeclH} (h : LiveGW O σ g r) : RecLiveW σ r := ⟨h.1, h.2.1, h.2.2.1⟩

theorem RecLiveW.withStretch {σ : St L2} {g : DG O} {r : DeclH} (h : RecLiveW σ r) (hs : StretchW O σ g r) : LiveGW O σ g r := ⟨h.1, h.2.1, h.2.2, hs⟩

/-- **The cursor's fact**: it is the arena's first unit of nodes or a node, and the arena is laid out up to it. -/
def CurW (σ : St L2) (g : DG O) : Prop := σ.cur < 2 ^ 32 ∧ (σ.cur = 2 ∨ ∃ e, σ.rs.store.nodes[σ.cur]? = some e) ∧ σ.rs.store.Stretch g.w.img.us 2 σ.cur

/-- It holds at the start. -/
theorem CurW.start {σ : St L2} (h : σ.cur = 2) (g : DG O) : CurW O σ g := ⟨by rw [h]; decide, .inl h, by rw [h]; exact .refl 2⟩

/-- A grown layout keeps it where the cursor stays. -/
theorem CurW.grows {σ σ' : St L2} {g g' : DG O} (h : CurW O σ g) (hg : GrowsW O σ g σ' g') (he : σ'.cur = σ.cur) : CurW O σ' g' := by
  obtain ⟨hx, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hk⟩ := hg
  obtain ⟨h1, h2, h3⟩ := h
  unfold CurW
  rw [he]
  exact ⟨h1, h2.imp id (fun ⟨e, h⟩ => ⟨e, hx.nodes _ _ h⟩), ConLecheX86.Model.Store.Stretch.grow hx hk h3⟩

/-- **A declaration step keeps `TabsZeroOK`** (`PureW`'s last conjunct): `GrowsW`'s sixteenth conjunct keeps the hot
tables' base and `lg`, its ninth (`wTGeom`) T_GEN's. -/
theorem tabsZeroOK_growsW {σ σ' : St L2} {g g' : DG O} (hg : GrowsW O σ g σ' g')
    (h : ConLecheX86.Prove.Store.TabsZeroOK2 g.w.img g.w.tv.gen) :
    ConLecheX86.Prove.Store.TabsZeroOK2 g'.w.img g'.w.tv.gen := by
  obtain ⟨-, -, -, -, -, -, -, -, ⟨-, hb, hl⟩, -, -, -, -, -, -, hh, -⟩ := hg
  exact ConLecheX86.Prove.Store.TabsZeroOK2.of_geom h hh.1 hb hl

def LoOKW (g : DG O) (lo : BitVec 64) : Prop := lo.toNat + C_STACK_SLACK ≤ g.lim.toNat

/-- **What the view's cells say of the state**: the image stands for it, and the H area
fits the state block. -/
def InvW (σ : St L2) (g : DG O) : Prop := WholeRep L2 (fvW σ) g.w σ.rs ∧ 8192 + 4 * g.w.hs.length ≤ W_END

/-- **It is read off the cells**: the pure part of `RestW`. -/
theorem inv_ofW (S B : BitVec 64) (σ : St L2) (g : DG O) (m : Mem 64) (F : SepProp) (h : m ⊨ VW O S B σ g ∗ F) :
    InvW O σ g := by
  have e : (VW O S B σ g ∗ F) = ((⌜PureW O S B σ g⌝ ∗ (WholeCells S B g.w ∗
      ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗ O.cells S B σ g.o)) ∗ F) := by
    rw [v_whole]; simp only [RestW]; ac_rfl
  rw [e] at h
  obtain ⟨hr, -, -, hh, -⟩ := ConLecheX86.Prove.F9.IfaceWhole.sat_pure_ofW h
  exact ⟨hr, hh⟩

/-- **The new records start at the old top** (`NewAtW`) is reflexive and transitive along an ENV prefix. -/
theorem newAtW_refl (g : DG O) : NewAtW O g g := by
  unfold NewAtW; simp

theorem newAtW_trans {a b c : DG O} (hab : a.w.env.off <+: b.w.env.off) (hbc : b.w.env.off <+: c.w.env.off)
    (h1 : NewAtW O a b) (h2 : NewAtW O b c) : NewAtW O a c := by
  unfold NewAtW at *
  rcases Nat.lt_or_ge a.w.env.off.length b.w.env.off.length with hl | hl
  · obtain ⟨o, ho⟩ : ∃ o, b.w.env.off[a.w.env.off.length]? = some o := ⟨_, List.getElem?_eq_getElem hl⟩
    rw [ho] at h1
    have hc : c.w.env.off[a.w.env.off.length]? = some o := by
      obtain ⟨t, ht⟩ := hbc
      rw [← ht, List.getElem?_append_left hl]; exact ho
    rw [hc]; exact h1
  · have heq : a.w.env.off.length = b.w.env.off.length := Nat.le_antisymm hab.length_le hl
    rw [List.getElem?_eq_none (by omega)] at h1
    rw [heq, h2]; exact h1

theorem fireNewW_of_len_le {σ' : St L2} {g g' : DG O} (h : g'.w.env.off.length ≤ g.w.env.off.length) :
    FireNewW O g σ' g' :=
  fun _ _ hk ho => absurd ho (by rw [List.getElem?_eq_none (Nat.le_trans h hk)]; simp)

/-- The same when ENV's offsets are untouched (the form the producers meet: `rfl`). -/
theorem fireNewW_of_off_eq {σ' : St L2} {g g' : DG O} (h : g'.w.env.off = g.w.env.off) : FireNewW O g σ' g' :=
  fireNewW_of_len_le O (Nat.le_of_eq (congrArg List.length h))

theorem lo_growsW (σ : St L2) (g : DG O) (σ' : St L2) (g' : DG O) (lo : BitVec 64) (hg : GrowsW O σ g σ' g')
    (h : LoOKW O g lo) : LoOKW O g' lo := by
  unfold LoOKW at *
  rw [hg.2.2.2.2.2.2.2.2.2.2.2.2.1]
  exact h

end

structure IfaceWholeLaws (L2 : Lim2) (rd : Parse.LineReader) (room : Parse.Room) (cap : Nat) (preB : ByteArray) :
    Prop where
  basis_stable : ∀ (σ σ' : St L2) (r : DeclH), RecLiveW σ r → σ.rs.store.Ext σ'.rs.store →
    (ConLecheX86.F2.Link.theCheckerM3RU5 L2 rd room cap preB).kind r σ = .ok ((), σ') →
    (ConLecheX86.F2.Link.theCheckerM3RU5 L2 rd room cap preB).basisOk σ' r = some true →
    (ConLecheX86.F2.Link.theCheckerM3RU5 L2 rd room cap preB).basisOk σ r = some true
  live_kind : ∀ (σ σ' : St L2) (r : DeclH), RecLiveW σ r → σ.rs.store.Ext σ'.rs.store → RecLiveW σ' r

noncomputable def ifaceWhole [XHost] {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
    {preB : ByteArray} (L : IfaceWholeLaws L2 rd room cap preB) : ConLecheX86.Prove.F9.Decl.Iface where
  P := ConLecheX86.F2.Link.theCheckerM3RU5 L2 rd room cap preB
  G := DG O
  V := VW O
  top := topW O
  VR := VRW O
  v_top _ _ _ _ := rfl
  DeclAt d k r := RecAt d.dw d.bw d.top k r
  tagOf := declTag
  tag_byte _ _ _ h := ConLecheX86.Prove.F1.Decl.DeclAt.tag h
  Acc := ConLecheX86.Prove.F9.IfaceWhole.AccW
  Live := fun σ _ r => RecLiveW σ r
  Grows := GrowsW O
  live_kind σ _ σ' _ r hl hg := L.live_kind σ σ' r hl hg.1
  basis_stable σ _ σ' _ r hl hg hk hb := L.basis_stable σ σ' r hl hg.1 hk hb
  cur := fun _ => 0
  CurOK := fun _ _ => True
  cur_lt _ _ _ := Nat.two_pow_pos 32
  cur_grows _ _ _ _ _ _ _ := trivial
  cur_gate _ _ _ _ := rfl
  LoOK := LoOKW O
  lo_grows := lo_growsW O
  Inv := InvW O
  inv_of := inv_ofW O

end ConLecheX86.F2.Prove.F9.IfaceWhole
