import ConLecheX86.M3k.Model
import ConLecheX86.M4a.Env
import ConLecheX86.M1.LinkRestrict
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Heap.Words
import ConLecheX86.F2.Prove.Ctx.CtxRel
import ConLecheX86.F2.Prove.Ctx.PlaceTab
import ConLecheX86.F2.Prove.Ctx.FrontPlace
import ConLecheX86.Hand.WscTab

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.F2.Prove.Ctx (CtxTab PlaceTab VarOf Stands FvOK FvCells FvAcc)

namespace ConLecheX86.Hand.Kept.FrCtx

structure Img where
  top : BitVec 64
  low : BitVec 32
  ws : List (BitVec 32)
  first : BitVec 32
  left : BitVec 32
  ser : BitVec 64
  sers : List (BitVec 64)
  tab : List (BitVec 64)
  fv : List (BitVec 32)
  deriving Inhabited

/-- The table's words: four for each of the 65,536 entries. -/
@[irreducible] def CTX_WORDS : Nat := 262144

theorem CTX_WORDS_eq : CTX_WORDS = 262144 := by unfold CTX_WORDS; rfl

/-- The word that carries a term from `whnf_core` to the head machine: any bytes. -/
def scr (S : BitVec 64) : SepProp := memRegion (S + 3712#64) 8

/-- The cells of the largest places' table and the head machine's word, at the state block `S`. -/
def placeCells (S : BitVec 64) (f : Img) : SepProp := ConLecheX86.F2.Prove.Ctx.PlaceCells S f.first f.left f.ser f.sers f.tab ∗ scr S

/-- The table's words, the closing walk's word, and the largest places' cells at the state block `S`. -/
def tabCells (S : BitVec 64) (f : Img) : SepProp :=
  ((S + 3680#64) ↦₃₂ f.low) ∗ X86WP.Heap.pointsToWords32 (S + 277872640#64) f.ws ∗ placeCells S f

def cells (S : BitVec 64) (f : Img) : SepProp := ((S + 3672#64) ↦₆₄ f.top) ∗ tabCells S f ∗ FvCells S f.fv

theorem words32_noro : ∀ (a : BitVec 64) (vs : List (BitVec 32)), (X86WP.Heap.pointsToWords32 a vs).NoRO
  | _, [] => NoRO.emp
  | a, _ :: vs => NoRO.sepConj (NoRO.pointsTo32 _ _) (words32_noro (a + 4#64) vs)

theorem placeCells_noro (S : BitVec 64) (f : Img) : (placeCells S f).NoRO :=
  NoRO.sepConj (NoRO.sepConj (NoRO.pointsTo32 _ _) (NoRO.sepConj (NoRO.pointsTo32 _ _) (NoRO.sepConj (NoRO.pointsTo64 _ _)
    (NoRO.sepConj (NoRO.pointsToWords64 _ _) (NoRO.sepConj (NoRO.pointsToWords64 _ _) (NoRO.sepConj (NoRO.memRegion _ _) (NoRO.memRegion _ _))))))) (NoRO.memRegion _ _)

theorem cells_noro (S : BitVec 64) (f : Img) : (cells S f).NoRO :=
  NoRO.sepConj (NoRO.pointsTo64 _ _) (NoRO.sepConj (NoRO.sepConj (NoRO.pointsTo32 _ _) (NoRO.sepConj (words32_noro _ _) (placeCells_noro S f))) (words32_noro _ _))

/-- What a knot call keeps: the table's length. -/
def Same (a b : Img) : Prop := a.ws.length = b.ws.length

/-- **The clause.** -/
def OK (_fe : EnvV) (σ : RState) (f : Img) : Prop :=
  σ.strict = false ∧ CtxTab σ.store σ.opened σ.lows f.top f.ws ∧ PlaceTab σ.store σ.opened f.ser f.sers f.tab ∧ FvOK σ.store f.fv

def zero (f : Img) : Img := { f with top := 0#64, fv := List.replicate 1024 0#32 }

/-- The image at the entry: every word 0. -/
def entry : Img := ⟨0#64, 0#32, List.replicate CTX_WORDS 0#32, 0#32, 0#32, 0#64, List.replicate 65536 0#64, List.replicate 131072 0#64, List.replicate 1024 0#32⟩

theorem entry_len : FrCtx.entry.ws.length = 262144 := by rw [FrCtx.entry, List.length_replicate, CTX_WORDS_eq]

theorem Same.refl (f : Img) : Same f f := rfl

theorem Same.trans {a b c : Img} (h1 : Same a b) (h2 : Same b c) : Same a c := Eq.trans h1 h2

theorem Same.zero (f : Img) : Same f (FrCtx.zero f) := rfl

/-- The length is part of the clause. -/
theorem OK.len {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) : f.ws.length = 262144 := h.2.1.len

/-- **The second table in a store that has the first one's nodes**: `hn` the nodes, `hd` the terms, `hb` no node is new. -/
theorem _root_.ConLecheX86.F2.Prove.Ctx.PlaceTab.congr {st st' : Store} {l : List Handle} {ser : BitVec 64} {sers tab : List (BitVec 64)} (h : PlaceTab st l ser sers tab)
    (hn : ∀ v w, st.viewE? v = some w → st'.viewE? v = some w) (hb : ∀ v w, st'.viewE? v = some w → st.viewE? v = some w)
    (hd : ∀ v, (st.decodeE v).isSome → (st'.decodeE v).isSome) : PlaceTab st' l ser sers tab := by
  have old : ∀ {w e : Handle}, VarOf st' w e → VarOf st w e := by
    intro w e hw
    induction hw with
    | here hv => exact .here (hb _ _ hv)
    | appF hv _ ih => exact .appF (hb _ _ hv) ih
    | appA hv _ ih => exact .appA (hb _ _ hv) ih
    | lamT hv _ ih => exact .lamT (hb _ _ hv) ih
    | lamB hv _ ih => exact .lamB (hb _ _ hv) ih
    | piT hv _ ih => exact .piT (hb _ _ hv) ih
    | piB hv _ ih => exact .piB (hb _ _ hv) ih
    | letT hv _ ih => exact .letT (hb _ _ hv) ih
    | letV hv _ ih => exact .letV (hb _ _ hv) ih
    | letB hv _ ih => exact .letB (hb _ _ hv) ih
    | proj hv _ ih => exact .proj (hb _ _ hv) ih
  refine { h with claim := fun i hi hk hp hs => ⟨hd _ (h.claim i hi hk hp hs).live, fun w hw => ?_⟩ }
  rcases (h.claim i hi hk hp hs).at_ w (old hw) with h1 | ⟨j, T, h2, h3⟩
  · exact Or.inl h1
  · exact Or.inr ⟨j, T, hn _ _ h2, h3⟩

/-- The clause reads the state's store at its term nodes, its two lists and its flag. -/
theorem OK.of_state {fe fe' : EnvV} {σ σ' : RState} {f : Img} (h : OK fe σ f) (hs : σ'.strict = σ.strict) (ho : σ'.opened = σ.opened)
    (hl : σ'.lows = σ.lows) (hn : ∀ v w, σ.store.viewE? v = some w → σ'.store.viewE? v = some w)
    (hb : ∀ v w, σ'.store.viewE? v = some w → σ.store.viewE? v = some w) (hd : ∀ v, (σ.store.decodeE v).isSome → (σ'.store.decodeE v).isSome) : OK fe' σ' f :=
  ⟨hs.trans h.1, by rw [ho, hl]; exact h.2.1.congr fun v w _ _ hv => hn v w hv, by rw [ho]; exact h.2.2.1.congr hn hb hd, h.2.2.2.mono hn⟩

/-- The clause says nothing of what is open now. -/
theorem OK.withCtx {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) (G : List Handle) :
    OK fe { σ with store := σ.store.withCtx G } f :=
  h.of_state rfl rfl rfl (fun _ _ hv => hv) (fun _ _ hv => hv) (ConLecheX86.Hand.WscTab.decodeE_isSome_withCtx G)

/-- A store step of the knot keeps the clause. -/
theorem OK.ext {fe : EnvV} {σ : RState} {st' : Store} {f : Img} (h : OK fe σ f) (hwf : σ.store.WF)
    (hx : Ext σ.store st') (_hd : st'.decl = σ.store.decl) : OK fe { σ with store := st' } f :=
  ⟨h.1, h.2.1.congr fun _ _ _ _ hv => hx.viewE? hv, h.2.2.1.ext hwf hx, h.2.2.2.ext hx⟩

/-- An install of one constant keeps the clause: the name word's write keeps every node. -/
theorem OK.install {fe : EnvV} {σ : RState} {f : Img} {c : CInfoH} (h : OK fe σ f)
    (_hn : σ.store.declOf c.cv.name = 0) :
    OK { fe with base := (EnvT.pushConst σ.store fe.base c).2 }
      { σ with store := (EnvT.pushConst σ.store fe.base c).1 } f :=
  h.of_state rfl rfl rfl (fun _ _ hv => (ConLecheX86.Link.setDecl_ext σ.store c.cv.name _).1.viewE? hv)
    (fun _ _ hv => (ConLecheX86.Link.setDecl_ext σ.store c.cv.name _).2.viewE? hv) fun _ hv => by
      obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hv
      exact (congrArg Option.isSome (ConLecheX86.Link.decodeE_ext (ConLecheX86.Link.setDecl_ext σ.store c.cv.name _).1 hE)).trans rfl

/-- A change of the overlay keeps the clause: the clause reads no env view. -/
theorem OK.view {fe fe' : EnvV} {σ : RState} {f : Img} (_hb : fe'.base = fe.base) (h : OK fe σ f) : OK fe' σ f := h

/-- An append of projection tables to the base keeps the clause. -/
theorem OK.tables {fe : EnvV} {σ : RState} {f : Img} (_Q : List ProjTableH) (h : OK fe σ f) :
    OK { fe with base := { fe.base with tables := fe.base.tables ++ _Q.toArray } } σ f := h

/-- A bump of the local generation keeps the clause. -/
theorem OK.bumpLgen {fe : EnvV} {σ : RState} {f : Img} (h : OK fe σ f) : OK fe { σ with lgen := σ.lgen + 1 } f := h

/-- A retop keeps the clause: every node lies below the top, so the restricted store keeps it. -/
theorem OK.retop {fe : EnvV} {σ : RState} {f : Img} (t c : Nat) (hwf : σ.store.WF) (h : OK fe σ f) :
    OK fe { σ with store := σ.store.restrict (fun g => decide (g < σ.store.top)) t c } f := by
  have hlt : ∀ {v : Handle} {ent : Entry}, σ.store.nodes[v]? = some ent → decide (v < σ.store.top) = true := fun he => by simpa using hwf.lt_top he
  refine h.of_state rfl rfl rfl (fun v w hv => ?_) (fun v w hv => ?_) fun v hv => ?_
  · obtain ⟨ent, he, hw⟩ := Option.map_eq_some_iff.mp (ConLecheX86.Link.node?_of_viewE hv)
    unfold Store.viewE?
    rw [show (σ.store.restrict (fun g => decide (g < σ.store.top)) t c).node? v = some (.e w) by
      rw [ConLecheX86.Link.restrict_node?_on (K := fun g => decide (g < σ.store.top)) (hlt he)]; exact ConLecheX86.Link.node?_of_viewE hv]
  · have hn := ConLecheX86.Link.node?_of_viewE hv
    rw [ConLecheX86.Link.restrict_node?] at hn
    split at hn
    · unfold Store.viewE?; rw [hn]
    · exact nomatch hn
  · obtain ⟨w, hw⟩ := ConLecheX86.Prove.Walk.view_of_isSome hv
    obtain ⟨ent, he, -⟩ := Option.map_eq_some_iff.mp (ConLecheX86.Link.node?_of_viewE hw)
    rw [ConLecheX86.Link.restrict_decodeE (K := fun g => decide (g < σ.store.top)) hwf (ConLecheX86.Link.childClosed_lt hwf _) (hlt he)]
    exact hv

/-- **No name is given**: the clause for the zero side's image, at every such state. -/
theorem OK.zero {fe : EnvV} {σ : RState} {f : Img} (hl : f.ws.length = 262144) (hp : PlaceTab σ.store [] f.ser f.sers f.tab) (hs : σ.strict = false)
    (ho : σ.opened = []) (hw : σ.lows = []) : OK fe σ (FrCtx.zero f) :=
  ⟨hs, by rw [ho, hw]; exact CtxTab.empty _ hl, by rw [ho]; exact hp, FvOK.zero _⟩

/-- The flush: the zero image holds the clause at the new state, which has no names. -/
theorem OK.flush {fe fe' : EnvV} {σ σ' : RState} {f : Img} (h : OK fe σ f) (hs : σ'.strict = σ.strict) (ho : σ'.opened = [])
    (hw : σ'.lows = []) : OK fe' σ' (FrCtx.zero f) := .zero h.len (h.2.2.1.flush _) (hs.trans h.1) ho hw

/-- The entry's image holds the clause at a state without names whose flag is down. -/
theorem OK.entry (fe : EnvV) {σ : RState} (hs : σ.strict = false) (ho : σ.opened = []) (hw : σ.lows = []) : OK fe σ FrCtx.entry :=
  ⟨hs, by rw [ho, hw]; exact CtxTab.empty _ entry_len, PlaceTab.zero _ _ _, FvOK.zero _⟩

/-! ## The entry's cells -/

def entryExtra (S : BitVec 64) : SepProp :=
  ((S + 3672#64) ↦₆₄ 0#64) ∗ ((S + 3680#64) ↦₆₄ 0#64) ∗ ((S + 3656#64) ↦₆₄ 0#64) ∗ ((S + 3664#64) ↦₆₄ 0#64) ∗ ((S + 3712#64) ↦₆₄ 0#64) ∗
    ((S + 54525952#64) ↦₆₄* List.replicate 65536 0#64) ∗ ((S + 55050240#64) ↦₆₄* List.replicate 131072 0#64) ∗ ((S + 4000#64) ↦₆₄ 0#64) ∗ ConLecheX86.F2.Prove.Ctx.placeSpent S

theorem cells_entry (S : BitVec 64) :
    (X86WP.Heap.pointsToWords32 (S + 277872640#64) (List.replicate CTX_WORDS 0#32) ∗ FvCells S (List.replicate 1024 0#32)) ∗ entryExtra S ⊢ cells S FrCtx.entry ∗ anyHeap := by
  have e1 : S + 3680#64 + 4#64 = S + 3684#64 := by rw [BitVec.add_assoc]; rfl
  have e2 : S + 3656#64 + 4#64 = S + 3660#64 := by rw [BitVec.add_assoc]; rfl
  have e3 : BitVec.extractLsb' 0 32 (0#64) = 0#32 := by decide
  have e4 : BitVec.extractLsb' 32 32 (0#64) = 0#32 := by decide
  rw [entryExtra, pointsTo64_halves (S + 3680#64), pointsTo64_halves (S + 3656#64), e1, e2, e3, e4]
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left (pointsTo64_memRegion (S + 3712#64) 0#64))))))) ?_
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion (S + 4000#64) 0#64)))))))))) ?_
  refine entails_trans (Entails.of_eq (show _ = cells S FrCtx.entry ∗ ((S + 3656#64) ↦₃₂ 0#32) by
    unfold cells tabCells placeCells scr ConLecheX86.F2.Prove.Ctx.PlaceCells ConLecheX86.F2.Prove.Ctx.placeDeep FrCtx.entry; ac_rfl)) ?_
  exact sepConj_mono_right (entails_anyHeap _)

/-! ## Access facts -/

variable [XHost]

/-- The tenant's access facts at `S`: the tables are writable, and the first one does not wrap past `2 ^ 64`. -/
def Acc (S : BitVec 64) (f : Img) : Prop :=
  WrOK (S + 277872640#64) (4 * f.ws.length) ∧ S.toNat + 278921216 ≤ 2 ^ 64 ∧ ConLecheX86.F2.Prove.Ctx.PlaceAcc S ∧ FvAcc S

theorem Acc.same {S : BitVec 64} {a b : Img} (hs : Same a b) (h : Acc S a) : Acc S b := ⟨by rw [← hs]; exact h.1, h.2⟩

/-- The access facts of a table of the right length, from the work region's. -/
theorem Acc.of_len {S : BitVec 64} {f : Img} (hl : f.ws.length = 262144) (hw : WrOK S 278921216)
    (hb : S.toNat + 278921216 ≤ 2 ^ 64) : Acc S f := by
  have e : 4 * f.ws.length = 1048576 := by lia
  have h : WrOK (S + 277872640#64) 1048576 := WrOK.sub hw 277872640 1048576 (by decide)
  have h1 : WrOK (S + 54525952#64) 524288 := WrOK.sub hw 54525952 524288 (by decide)
  have h2 : WrOK (S + 55050240#64) 1048576 := WrOK.sub hw 55050240 1048576 (by decide)
  exact ⟨by rw [e]; exact h, hb, ⟨h1, h2⟩, WrOK.sub hw 2637824 4096 (by decide)⟩

/-- The entry's access facts, from the work region's. -/
theorem Acc.entry {S : BitVec 64} (hw : WrOK S 278921216) (hb : S.toNat + 278921216 ≤ 2 ^ 64) : Acc S FrCtx.entry :=
  .of_len entry_len hw hb

end ConLecheX86.Hand.Kept.FrCtx
