import X86WP.Heap.Extra
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Prove.F9.DeclIface
import ConLecheX86.Prove.F1.DeclView
import ConLecheX86.M4a.Real
import ConLecheX86.M1.Layout
import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Prove.Store.TabsZero

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.Prove.Store (StoreCells StoreAcc StoreImg)
open ConLecheX86.Prove.Env (EnvImg EnvGeom)
open ConLecheX86.Prove.View
open ConLecheX86.Prove.F1.Decl (RecAt declTag)
open ConLecheX86.Model.Layout (W_END W_ARENA C_STACK_SLACK)

namespace ConLecheX86.Prove.F9.IfaceWhole

/-- The core the checker runs (`theCheckerM3R`'s). -/
abbrev CW : CoreI := knotCore m3Bodies

/-- The declaration level's state of the checker (M4a's `DS` over the knot's core). -/
abbrev St : Type := DS CW

/-- The reduction state of a declaration-level state. -/
abbrev St.rs (σ : St) : RState := σ.core

/-- The environment view of a state at the declaration level: the table, no overlay, the well-known names. -/
def fvW (σ : St) : EnvV := EnvV.ofT σ.env σ.wk

/-- **The areas outside the reduction state** (the pins area, F11's areas, the parser's areas, ...): their
families' view, with what an install keeps of them. -/
structure Outer [XHost] where
  O : Type
  cells : BitVec 64 → BitVec 64 → St → O → SepProp
  grows : St → O → St → O → Prop
  grows_refl : ∀ σ o, grows σ o σ o
  grows_trans : ∀ {a b c : St} {oa ob oc : O}, grows a oa b ob → grows b ob c oc → grows a oa c oc

/-- **The layout ghost**: the whole image of the reduction state, the `S_STACK_LIMIT` word, the fuel word's value, the outer areas. -/
structure DG [XHost] (O : Outer) where
  w : WholeImg
  lim : BitVec 64
  phi : Nat
  o : O.O

section
variable [XHost] (O : Outer)

/-- **The region's static access facts** at `(S, B)` = (r14, r15): the work region from `S` (= W') holds
`W_END` bytes, writable; the arena base is `S + W_ARENA`. -/
def AccW (S B : BitVec 64) : Prop :=
  WrOK S W_END ∧ B = S + BitVec.ofNat 64 W_ARENA

/-- The ENV_TOP word (S + 1256) of a layout. -/
def topW (_S _B : BitVec 64) (g : DG O) : BitVec 64 := g.w.env.eb + BitVec.ofNat 64 (8 * g.w.env.et)

def EnvCellsR (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws)

def PureW (S B : BitVec 64) (σ : St) (g : DG O) : Prop :=
  WholeRep (fvW σ) g.w σ.rs ∧ (AccW S B → WholeAcc S B g.w) ∧ g.phi ≤ ConLecheX86.Prove.F7.fuelTop ∧
    8192 + 4 * g.w.hs.length ≤ W_END ∧ ConLecheX86.Prove.Store.TabsZeroOK g.w.img g.w.tv.gen

def RestW (S B : BitVec 64) (σ : St) (g : DG O) : SepProp :=
  ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗ O.cells S B σ g.o ∗ ⌜PureW O S B σ g⌝

/-- **The view without the ENV_TOP word.** -/
def VRW (S B : BitVec 64) (σ : St) (g : DG O) : SepProp :=
  StoreCells B S g.w.img ∗ wT.cells S g.w.tv ∗ EnvCellsR S g.w.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗
    keptCellsW S B g.w.kept ∗ RestW O S B σ g

/-- **The view** of a state laid out as `g`: the ENV_TOP word, then the rest. -/
def VW (S B : BitVec 64) (σ : St) (g : DG O) : SepProp :=
  ((S + 1256#64) ↦₆₄ topW O S B g) ∗ VRW O S B σ g

/-- **The view is the whole cells and the rest**: the form the knot's callees take (`KCells` at
`wholeKView L` is `WholeCells` by `rfl`, `kcells_whole`). -/
theorem v_whole (S B : BitVec 64) (σ : St) (g : DG O) :
    VW O S B σ g = (WholeCells S B g.w ∗ RestW O S B σ g) := by
  simp only [VW, VRW, topW, WholeCells, wEnvCells, ConLecheX86.Prove.Env.EnvCells, EnvCellsR]
  ac_rfl

/-- A live node of the state's store, a u32 handle. -/
def LiveW (σ : St) (h : Handle) : Prop := (σ.rs.store.node? h).isSome ∧ h < 2 ^ 32

/-- A live NAME node. -/
def LiveN (σ : St) (h : Handle) : Prop := LiveW σ h ∧ ∃ v, σ.rs.store.node? h = some (.n v)

/-- A live EXPRESSION node that decodes (`hdr` reads its header, `infer` asks an expression). -/
def LiveE (σ : St) (h : Handle) : Prop := LiveW σ h ∧ (σ.rs.store.decodeE h).isSome

/-- The handles of a record by kind. -/
def RecHandlesW (σ : St) : DeclH → Prop
  | .defnDecl cv v _ => (LiveN σ cv.name ∧ LiveE σ cv.type) ∧ LiveE σ v
  | .thmDecl cv v => (LiveN σ cv.name ∧ LiveE σ cv.type) ∧ LiveE σ v
  | .opaqueDecl cv v => (LiveN σ cv.name ∧ LiveE σ cv.type) ∧ LiveE σ v
  | .axiomDecl cv => LiveN σ cv.name ∧ LiveE σ cv.type
  | .quotDecl _ cv => LiveN σ cv.name ∧ LiveE σ cv.type
  | .indDecl .. => True

/-- **A record is live** (the front's `RecOk`): it decodes on the state's store, and its handles are live by kind. -/
def RecLiveW (σ : St) (r : DeclH) : Prop := (σ.rs.store.decD r).isSome ∧ RecHandlesW σ r

def NewAtW (g g' : DG O) : Prop :=
  (g'.w.env.off[g.w.env.off.length]?).getD g'.w.env.et = g.w.env.et

def FireNewW (g : DG O) (σ' : St) (g' : DG O) : Prop :=
  ∀ (k o : Nat), g.w.env.off.length ≤ k → g'.w.env.off[k]? = some o →
    ∀ (ws : List (BitVec 64)) (st : Store), (∀ j, j < g'.w.env.et → ws.getD j 0#64 = g'.w.env.ews.getD j 0#64) →
      σ'.rs.store.top ≤ st.top → (∀ x, (σ'.rs.store.node? x).isSome → (st.node? x).isSome) →
        ConLecheX86.Prove.Env.Laid.FireDead ws st o

/-- **The three hot tables keep their place and size**: T_APP, T_LAM and T_PI keep their base and log size. They never move or
resize in a run, and `cap_zero_words`' premises on them (`ZeroOK`: the size floor, the alignment, no
wrap) read only these, since a hot table's slot count is `2 ^ lg`. -/
def HotGeomW (img img' : StoreImg) : Prop :=
  img'.tapp.base = img.tapp.base ∧ img'.tapp.lg = img.tapp.lg ∧ img'.tlam.base = img.tlam.base ∧
    img'.tlam.lg = img.tlam.lg ∧ img'.tpi.base = img.tpi.base ∧ img'.tpi.lg = img.tpi.lg

theorem hotGeomW_refl (img : StoreImg) : HotGeomW img img := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem hotGeomW_trans {a b c : StoreImg} (h1 : HotGeomW a b) (h2 : HotGeomW b c) : HotGeomW a c := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩

def GrowsW (σ : St) (g : DG O) (σ' : St) (g' : DG O) : Prop :=
  σ.rs.store.Ext σ'.rs.store ∧ σ.env.consts.toList <+: σ'.env.consts.toList ∧ σ'.wk = σ.wk ∧
    σ'.pins = σ.pins ∧ EnvGeom g.w.env g'.w.env ∧ g.w.env.et ≤ g'.w.env.et ∧
    (∀ j, j < g.w.env.et → g'.w.env.ews.getD j 0#64 = g.w.env.ews.getD j 0#64) ∧
    g.w.env.off <+: g'.w.env.off ∧ wTGeom g.w.tv g'.w.tv ∧ keptGeomW g.w.kept g'.w.kept ∧
    g'.w.img.ws.length = g.w.img.ws.length ∧ g'.w.hs = g.w.hs ∧ g'.lim = g.lim ∧ NewAtW O g g' ∧
    O.grows σ g.o σ' g'.o ∧ HotGeomW g.w.img g'.w.img ∧ FireNewW O g σ' g'

/-- **`TabsZeroOK` from the tables' geometry**: it reads only the three hot tables' base and `lg` and T_GEN's. -/
theorem tabsZeroOK_of_geom {img img' : StoreImg} {t t' : ConLecheX86.Prove.Store.GenImg}
    (h : ConLecheX86.Prove.Store.TabsZeroOK img t) (hg : HotGeomW img img') (hb : t'.base = t.base)
    (hl : t'.lg = t.lg) : ConLecheX86.Prove.Store.TabsZeroOK img' t' :=
  ConLecheX86.Prove.Store.TabsZeroOK.of_geom h hg hb hl

/-- **A declaration step keeps `TabsZeroOK`** (`PureW`'s last conjunct): `GrowsW`'s sixteenth conjunct keeps the hot
tables' base and `lg`, its ninth (`wTGeom`) T_GEN's. -/
theorem tabsZeroOK_growsW {σ σ' : St} {g g' : DG O} (hg : GrowsW O σ g σ' g')
    (h : ConLecheX86.Prove.Store.TabsZeroOK g.w.img g.w.tv.gen) :
    ConLecheX86.Prove.Store.TabsZeroOK g'.w.img g'.w.tv.gen := by
  obtain ⟨-, -, -, -, -, -, -, -, ⟨-, hb, hl⟩, -, -, -, -, -, -, hh, -⟩ := hg
  exact tabsZeroOK_of_geom h hh hb hl

def LoOKW (g : DG O) (lo : BitVec 64) : Prop := lo.toNat + C_STACK_SLACK ≤ g.lim.toNat

/-- **What the view's cells say of the state**: the image stands for it, and the H area
fits the state block. -/
def InvW (σ : St) (g : DG O) : Prop := WholeRep (fvW σ) g.w σ.rs ∧ 8192 + 4 * g.w.hs.length ≤ W_END

omit [XHost] in
theorem sat_pure_ofW {φ : Prop} {P R : SepProp} {m : Mem 64} (h : m ⊨ (⌜φ⌝ ∗ P) ∗ R) : φ := by
  obtain ⟨_, hp, -⟩ := h
  rw [sepConj_assoc, pure_sepConj] at hp
  exact (show φ ∧ _ from hp).1

/-- **It is read off the cells**: the pure part of `RestW`. -/
theorem inv_ofW (S B : BitVec 64) (σ : St) (g : DG O) (m : Mem 64) (F : SepProp) (h : m ⊨ VW O S B σ g ∗ F) :
    InvW O σ g := by
  have e : (VW O S B σ g ∗ F) = ((⌜PureW O S B σ g⌝ ∗ (WholeCells S B g.w ∗
      ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗ O.cells S B σ g.o)) ∗ F) := by
    rw [v_whole]; simp only [RestW]; ac_rfl
  rw [e] at h
  obtain ⟨hr, -, -, hh, -⟩ := sat_pure_ofW h
  exact ⟨hr, hh⟩

omit [XHost] in
/-- The knot's top fuel is a word. -/
theorem fuelTop_lt : ConLecheX86.Prove.F7.fuelTop < 2 ^ 64 := by decide

/-- The fuel of a layout whose pure part holds is a word (the old conjunct of `PureW`). -/
theorem phi_lt_of_pureW {S B : BitVec 64} {σ : St} {g : DG O} (h : PureW O S B σ g) : g.phi < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h.2.2.1 fuelTop_lt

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

omit [XHost] in
/-- A store extension keeps node presence. -/
theorem ext_node_isSome {st st' : Store} (hx : st.Ext st') {x : Handle} (h : (st.node? x).isSome) :
    (st'.node? x).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  exact Option.isSome_iff_exists.mpr ⟨v, hx.node? hv⟩

theorem fireNewW_of_len_le {σ' : St} {g g' : DG O} (h : g'.w.env.off.length ≤ g.w.env.off.length) :
    FireNewW O g σ' g' :=
  fun _ _ hk ho => absurd ho (by rw [List.getElem?_eq_none (Nat.le_trans h hk)]; simp)

/-- The same when ENV's offsets are untouched (the form the producers meet: `rfl`). -/
theorem fireNewW_of_off_eq {σ' : St} {g g' : DG O} (h : g'.w.env.off = g.w.env.off) : FireNewW O g σ' g' :=
  fireNewW_of_len_le O (Nat.le_of_eq (congrArg List.length h))

theorem lo_growsW (σ : St) (g : DG O) (σ' : St) (g' : DG O) (lo : BitVec 64) (hg : GrowsW O σ g σ' g')
    (h : LoOKW O g lo) : LoOKW O g' lo := by
  unfold LoOKW at *
  rw [hg.2.2.2.2.2.2.2.2.2.2.2.2.1]
  exact h

end

structure IfaceWholeLaws (rd : Parse.LineReader) (room : Parse.Room) (cap : Nat) (preB : ByteArray) : Prop where
  basis_stable : ∀ (σ σ' : St) (r : DeclH), RecLiveW σ r → σ.rs.store.Ext σ'.rs.store →
    (theCheckerM3R rd room cap preB).kind r σ = .ok ((), σ') →
    (theCheckerM3R rd room cap preB).basisOk σ' r = some true →
    (theCheckerM3R rd room cap preB).basisOk σ r = some true
  live_kind : ∀ (σ σ' : St) (r : DeclH), RecLiveW σ r → σ.rs.store.Ext σ'.rs.store → RecLiveW σ' r

def ifaceWhole [XHost] (O : Outer) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    (L : IfaceWholeLaws rd room cap preB) : ConLecheX86.Prove.F9.Decl.Iface where
  P := theCheckerM3R rd room cap preB
  G := DG O
  V := VW O
  top := topW O
  VR := VRW O
  v_top _ _ _ _ := rfl
  DeclAt d k r := RecAt d.dw d.bw d.top k r
  tagOf := declTag
  tag_byte _ _ _ h := ConLecheX86.Prove.F1.Decl.DeclAt.tag h
  Acc := AccW
  Live := RecLiveW
  Grows := GrowsW O
  live_kind σ _ σ' _ r hl hg := L.live_kind σ σ' r hl hg.1
  basis_stable σ _ σ' _ r hl hg hk hb := L.basis_stable σ σ' r hl hg.1 hk hb
  LoOK := LoOKW O
  lo_grows := lo_growsW O
  Inv := InvW O
  inv_of := inv_ofW O

end ConLecheX86.Prove.F9.IfaceWhole
