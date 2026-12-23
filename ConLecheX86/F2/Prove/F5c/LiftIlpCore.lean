import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.WholeNoRO
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.Prove.F5c.LPLend
import X86WP.Heap.LendContract
import X86WP.Mech.Conseq
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Prove.F5c.LiftNV

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.Env
open ConLecheX86.Prove.F5c
open ConLecheX86.Prove.Walk (aWords StampsLe)

namespace ConLecheX86.F2.Prove.F5c.Lift.Ilp

/-! ## The map of the lists -/

/-- The native place of a knot list. -/
def uloc (e : EnvImg) : KLoc → ULoc
  | .arena q => .arena q
  | .env base q => .ro base (F7.areaWs e base) q
  | .buf a cs => .buf a cs

/-- The read-only cells a list is lent: a copy of its environment area, or its buffer read-only. -/
def lkOf (e : EnvImg) : KLoc → SepProp
  | .env base _ => if base = e.eb then e.eb ↦₆₄ᵣ* e.ews else if base = e.rb then e.rb ↦₆₄ᵣ* e.rws else emp
  | .buf a cs => ConLecheX86.Prove.F9.pointsToWords32RO a cs
  | .arena _ => emp

/-- A list in the environment lies in one of its two list areas (what `KLoc.Holds` says). -/
def OKL (e : EnvImg) : KLoc → Prop
  | .env base _ => base = e.eb ∨ base = e.rb
  | _ => True

/-- The native lists of a knot call. -/
def lists (e : EnvImg) (x : ILA) : LPLists := ⟨0#64, [], uloc e x.ks, uloc e x.vs, x.ksL, x.vsL⟩

/-- What both lists are lent. -/
def lentOf (e : EnvImg) (x : ILA) : SepProp := lkOf e x.ks ∗ lkOf e x.vs

theorem addr_uloc (e : EnvImg) (B xb : BitVec 64) (k : KLoc) : (uloc e k).addr B xb = k.addr B := by
  cases k <;> rfl

theorem cells_uloc (e : EnvImg) (k : KLoc) (hk : OKL e k) : (uloc e k).cells = lkOf e k := by
  cases k with
  | arena q => rfl
  | env base q =>
    have hk' : base = e.eb ∨ base = e.rb := hk
    show (base ↦₆₄ᵣ* F7.areaWs e base) = _
    simp only [lkOf, F7.areaWs]
    by_cases h1 : base = e.eb
    · rw [ite_eq_left h1, ite_eq_left h1, h1]
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left (hk'.resolve_left h1), hk'.resolve_left h1]
  | buf a cs => rfl

theorem okl_of_holds {img : StoreImg2} {e : EnvImg} {n : Nat} {Ls : List Handle} {k : KLoc}
    (h : F7.KLoc.Holds img e n Ls k) : OKL e k := by
  cases k with
  | env base q => exact h.1
  | arena q => trivial
  | buf a cs => trivial

theorem holds_uloc {st : Store} {fe : EnvV} {img : StoreImg2} {e : EnvImg} (hr : Env.EnvRep st fe img e) {n : Nat}
    {Ls : List Handle} {k : KLoc} (h : F7.KLoc.Holds img e n Ls k) :
    ULoc.Holds img.us img.top [] n Ls (uloc e k) := by
  cases k with
  | arena q => exact h
  | env base q =>
    obtain ⟨hb, h1, h2⟩ := h
    refine ⟨h1, ?_, h2⟩
    show base.toNat + 8 * (F7.areaWs e base).length ≤ 2 ^ 64
    unfold F7.areaWs
    by_cases he : base = e.eb
    · rw [ite_eq_left he, he]; have := hr.eb_geom.2; omega
    · rw [ite_eq_right he, hb.resolve_left he]; have := hr.rb_geom.2; omega
  | buf a cs => exact h

/-! ## Lending: the environment's areas and the buffers -/

/-- `n` copies of an assertion. -/
def copies (P : SepProp) : Nat → SepProp
  | 0 => emp
  | n + 1 => P ∗ copies P n

theorem copies_add (P : SepProp) (i j : Nat) : copies P (i + j) = (copies P i ∗ copies P j) := by
  induction i with
  | zero => simp [copies]
  | succ i ih =>
    rw [Nat.add_right_comm i 1 j]
    show (P ∗ copies P (i + j)) = ((P ∗ copies P i) ∗ copies P j)
    rw [ih, sepConj_assoc]

theorem ro_copies {P : SepProp} (hP : ROPlain P) : ∀ n, P ⊢ copies P (n + 1)
  | 0 => Entails.of_eq (sepConj_emp P).symm
  | n + 1 => Entails.trans (Lend.dup hP) (sepConj_mono_right (ro_copies hP n))

theorem lends_copies (a : BitVec 64) (ws : List (BitVec 64)) :
    ∀ n, Lends (a ↦₆₄* ws) (copies (a ↦₆₄ᵣ* ws) n)
  | 0 => Lends.keep _
  | n + 1 => Lends.mono (Lends.pointsToWords64 a ws) (ro_copies (ROPlain.pointsToWords64RO a ws) n)

theorem lends_env (S : BitVec 64) (e : EnvImg) (i j : Nat) :
    Lends (EnvCells S e) (copies (e.eb ↦₆₄ᵣ* e.ews) i ∗ copies (e.rb ↦₆₄ᵣ* e.rws) j) := by
  have h := Lends.sepConj (Lends.keep (((S + 1248#64) ↦₆₄ e.eb) ∗
      ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
      (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws)))
    (Lends.sepConj (lends_copies e.eb e.ews i) (lends_copies e.rb e.rws j))
  rw [emp_sepConj] at h
  refine Lends.of_entails (Entails.of_eq ?_) h
  unfold EnvCells
  ac_rfl

/-- A buffer's read-only cells. -/
def bkOf : KLoc → SepProp
  | .buf a cs => ConLecheX86.Prove.F9.pointsToWords32RO a cs
  | _ => emp

/-- The copies of ENV's words a list takes. -/
def cE (e : EnvImg) : KLoc → Nat
  | .env base _ => if base = e.eb then 1 else 0
  | _ => 0

def cR (e : EnvImg) : KLoc → Nat
  | .env base _ => if base = e.eb then 0 else if base = e.rb then 1 else 0
  | _ => 0

theorem lk_split (e : EnvImg) (k : KLoc) :
    lkOf e k = ((copies (e.eb ↦₆₄ᵣ* e.ews) (cE e k) ∗ copies (e.rb ↦₆₄ᵣ* e.rws) (cR e k)) ∗ bkOf k) := by
  cases k with
  | arena q => simp [lkOf, cE, cR, bkOf, copies]
  | env base q =>
    simp only [lkOf, cE, cR, bkOf]
    by_cases h1 : base = e.eb
    · subst h1; simp [copies]
    · by_cases h2 : base = e.rb
      · subst h2; simp [h1, copies]
      · simp [h1, h2, copies]
  | buf a cs => simp [lkOf, cE, cR, bkOf, copies]

theorem lends_bk : ∀ k : KLoc, Lends k.cells (bkOf k)
  | .arena _ => Lends.emp
  | .env _ _ => Lends.emp
  | .buf a cs => LPLend.lends_words32 a cs

/-- **The caller's cells (the environment's and the buffers) lend both lists' read-only cells.** -/
theorem lends_own (S : BitVec 64) (e : EnvImg) (x : ILA) : Lends (EnvCells S e ∗ ILA.xcells x) (lentOf e x) := by
  have h := Lends.sepConj (lends_env S e (cE e x.ks + cE e x.vs) (cR e x.ks + cR e x.vs))
    (Lends.sepConj (lends_bk x.ks) (lends_bk x.vs))
  rw [copies_add, copies_add] at h
  refine Lends.mono h (Entails.of_eq ?_)
  rw [lentOf, lk_split e x.ks, lk_split e x.vs]
  ac_rfl

/-! ## The access facts of the native lists -/

theorem acc_uloc [XHost] {e : EnvImg} (he : EnvAcc e) {k : KLoc} (hk : OKL e k) (hx : k.acc) : (uloc e k).acc := by
  cases k with
  | arena q => trivial
  | env base q =>
    have hk' : base = e.eb ∨ base = e.rb := hk
    show RdOK base (8 * (F7.areaWs e base).length)
    unfold F7.areaWs
    by_cases h1 : base = e.eb
    · rw [ite_eq_left h1, h1]; exact RdOK.of_wr he.1
    · rw [ite_eq_right h1, hk'.resolve_left h1]; exact RdOK.of_wr he.2.2.2
  | buf a cs => exact hx

theorem noro_w32 (a : BitVec 64) (vs : List (BitVec 32)) :
    SepProp.NoRO (ConLecheX86.Prove.Store.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => rw [ConLecheX86.Prove.Store.pointsToWords32_nil]; exact SepProp.NoRO.emp
  | cons v vs ih =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons]; exact (SepProp.NoRO.pointsTo32 _ _).sepConj (ih _)

/-! ## The view, the forms, the contracts -/

section Main

variable [XHost] {L2 : Lim2} (L : View.WholeLaws L2)

/-- The knot's view of `instLPK` at the whole view. -/
abbrev VW : F7.KView := F7.KView.withEnv (View.wholeKView L)

/-- The knot's cells besides the environment's. -/
def ilRest (S B : BitVec 64) (x : F7.KImg (VW L)) : SepProp :=
  StoreCells2 B S x.img ∗ View.wT.cells S x.tv ∗ (ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs) ∗
    View.keptCellsW S B x.kept

theorem kcells_eq (S B : BitVec 64) (x : F7.KImg (VW L)) :
    F7.KCells (VW L) S B x = (EnvCells S x.env ∗ ilRest L S B x) := by
  show (StoreCells2 B S x.img ∗ View.wT.cells S x.tv ∗ EnvCells S x.env ∗
    (ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs) ∗ View.keptCellsW S B x.kept) = _
  unfold ilRest
  ac_rfl

def ilFrame (S : BitVec 64) (x : F7.KImg (VW L)) (φ : Nat) (e : Bool) : SepProp :=
  (ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs) ∗ ConLecheX86.Prove.Kept.XCells S x.kept.x ∗
    ConLecheX86.Prove.Kept.PairCells S x.kept.p ∗ ConLecheX86.Prove.Kept.LGCells S x.kept.l ∗
    ConLecheX86.Prove.Kept.DCells S ConLecheX86.Prove.View.oRuleB ConLecheX86.Prove.View.oRuleM
      ConLecheX86.Prove.View.oRuleS x.kept.rule ∗
    ConLecheX86.Prove.Kept.DCells S ConLecheX86.Prove.View.oLeqvB ConLecheX86.Prove.View.oLeqvM
      ConLecheX86.Prove.View.oLeqvS x.kept.leqv ∗ ConLecheX86.Prove.F7.FuelCell S φ ∗ ConLecheX86.Prove.F7.TowerCell S e ∗
    LitCell S x.kept.lr ∗ ((S + 448#64) ↦₆₄ x.kept.irTop) ∗ ((S + 456#64) ↦₆₄ x.kept.irK) ∗
    ((S + 464#64) ↦₃₂ x.kept.irOne) ∗ ((S + 472#64) ↦₆₄ x.kept.ilTop) ∗ ((S + 480#64) ↦₆₄ x.kept.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.F2.Prove.View.limbW S) x.kept.lsp ∗
    ConLecheX86.Prove.Nat.Node.BoolCells S x.kept.bt x.kept.bf ∗ x.kept.lbvI.cells S ∗
    T1MCells S x.kept.t1m ∗ T2MCells S x.kept.t2m ∗ View.irTailW S x.kept

/-- **The memory: the lent cells and the knot's rest are the native memory (at the view `NV.tv P`) and the
frame.** -/
theorem mem_eq (P : Store → StoreImg2 → StoreTImg → Prop) (S B r lim lo : BitVec 64) (x : F7.KImg (VW L))
    (φ : Nat) (e : Bool) (ila : ILA) (y : LPArgs (NV.tv P)) (hL : y.L = lists x.env ila) (hlim : y.lim = lim)
    (hwb : y.wbase = x.kept.wb) (hlo : y.lo = lo) (hks : OKL x.env ila.ks) (hvs : OKL x.env ila.vs) :
    (lentOf x.env ila ∗ (ilRest L S B x ∗ KnotWords S lim φ e ∗ memRegion lo (r.toNat - lo.toNat))) =
      (LPMem y B S r x.img x.tv x.kept.gen x.kept.walk ∗ ilFrame L S x φ e) := by
  show _ = ((StoreCells2 B S x.img ∗ View.wT.cells S x.tv ∗ y.L.cells ∗ LimitCell S y.lim ∗
    WalkCells S x.kept.gen y.wbase x.kept.walk ∗ StackCells y.lo r) ∗ ilFrame L S x φ e)
  simp only [LPLists.cells, hL, hlim, hwb, hlo, lists, cells_uloc _ _ hks, cells_uloc _ _ hvs,
    pointsToWords64RO_nil, emp_sepConj, StackCells, WalkCells, ilRest, ilFrame, KnotWords, lentOf,
    View.keptCellsW]
  ac_rfl

/-- The kept image after a call: the walk memo's generation and words replaced. -/
def keptW' (kp : View.KeptW) (gen' : BitVec 32) (ws' : List (BitVec 64)) : View.KeptW :=
  { kp with gen := gen', walk := ws' }

/-- The knot image after a call. -/
def ximg (x : F7.KImg (VW L)) (img' : StoreImg2) (vi' : StoreTImg) (gen' : BitVec 32) (ws' : List (BitVec 64)) :
    F7.KImg (VW L) :=
  ⟨img', vi', x.env, keptW' x.kept gen' ws', x.hs⟩

/-- The native ghost of a knot call, at the view `NV.tv (P a.x.tv)` of the entry's T image. -/
def ghost (P : StoreTImg → Store → StoreImg2 → StoreTImg → Prop) (a : F7.KArgs (VW L) ILA) :
    LPArgs (NV.tv (P a.x.tv)) :=
  ⟨a.σ.store, a.x.img, a.x.tv, lists a.x.env a.a, a.a.n, a.x.kept.walk, a.x.kept.wb, a.x.kept.gen, a.lim, a.lo⟩

omit [XHost] L in
/-- A family of contracts, one per index, as one contract (the index in the ghost). -/
def sigC {ι : Type} {β : ι → Type} (c : ∀ i, Contract (β i)) : Contract ((i : ι) × β i) where
  pre p t := (c p.1).pre p.2 t
  args p t := (c p.1).args p.2 t
  post p t s := (c p.1).post p.2 t s
  res p t s := (c p.1).res p.2 t s
  ends p t a s := (c p.1).ends p.2 t a s
  acc p t := (c p.1).acc p.2 t

omit L in
/-- Every member met gives the family met. -/
theorem sigC_meets {ι : Type} {β : ι → Type} {c : ∀ i, Contract (β i)} {d : Nat} {entry : Int64}
    (h : ∀ i, (c i).Meets d entry) : (sigC c).Meets d entry := by
  rintro ⟨i, x⟩ R ra t hcall hargs hacc hstk
  exact h i x R ra t hcall hargs hacc hstk

/-- The knot post's pure part of `instLPK`. -/
def ilPost (a : F7.KArgs (VW L) ILA) (s : MachineData) (v : Handle) (σ' : RState) (x' : F7.KImg (VW L))
    (φ' : Nat) : Prop :=
  Red.instLPHF2 a.a.ksL a.a.vsL a.a.h a.σ = .ok (v, σ') ∧ resH v σ' s ∧ F7.KRep (VW L) a.fe x' σ' ∧
    F7.KGeom (VW L) a.x x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img

/-- What the caller keeps at the call: the knot's cells besides the environment's, its words, the stack area. -/
def ilQ (a : F7.KArgs (VW L) ILA) (t : MachineData) : SepProp :=
  ilRest L a.S a.B a.x ∗ KnotWords a.S a.lim a.φ a.e ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)

/-- What the caller keeps at the return. -/
def ilQ' (a : F7.KArgs (VW L) ILA) (t s : MachineData) : SepProp :=
  ∃∗ v : Handle, ∃∗ σ' : RState, ∃∗ x' : F7.KImg (VW L), ∃∗ φ' : Nat,
    ⌜ilPost L a s v σ' x' φ'⌝ ∗
      (ilRest L a.S a.B x' ∗ KnotWords a.S a.lim φ' a.e ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat))

/-- What the caller owns and lends: the environment's cells and the buffers. -/
def ilOwn (a : F7.KArgs (VW L) ILA) (_t : MachineData) : SepProp := EnvCells a.S a.x.env ∗ ILA.xcells a.a

/-- What the callee is lent. -/
def ilLent (a : F7.KArgs (VW L) ILA) (_t : MachineData) : SepProp := lentOf a.x.env a.a

/-- **The native contract at the knot's ghost** (the lists' read-only cells in pre and post). -/
def liftC (nd : Nat) : Contract (F7.KArgs (VW L) ILA) where
  pre a t := ilLent L a t ∗ ilQ L a t
  args a t := (F7.instLPK (View.wholeKView L) nd).args a t
  post a t s := ilQ' L a t s ∗ ilLent L a t
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc a t := (F7.instLPK (View.wholeKView L) nd).acc a t

/-! ## What the caller keeps holds no read-only cell -/

theorem noro_rest (S B : BitVec 64) (x : F7.KImg (VW L)) : SepProp.NoRO (ilRest L S B x) := by
  unfold ilRest
  exact (View.storeCells_noRO _ _ _).sepConj ((View.wT.noro S x.tv).sepConj ((noro_w32 _ _).sepConj
    (View.keptCellsW_noRO _ _ _)))

theorem noro_Q' (a : F7.KArgs (VW L) ILA) (t s : MachineData) : SepProp.NoRO (ilQ' L a t s) := by
  unfold ilQ'
  refine SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
    SepProp.NoRO.sepExists fun _ => (SepProp.NoRO.pure _).sepConj ((noro_rest L _ _ _).sepConj ?_)
  unfold KnotWords LimitCell ConLecheX86.Prove.F7.FuelCell ConLecheX86.Prove.F7.TowerCell
  exact (SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _) (SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _)
    (SepProp.NoRO.pointsTo64 _ _))).sepConj (SepProp.NoRO.memRegion _ _)

end Main

end ConLecheX86.F2.Prove.F5c.Lift.Ilp
