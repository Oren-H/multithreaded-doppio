import ConLecheX86.F2.Prove.F5c.LiftIlpCore
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F0.LayoutMap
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
open ConLecheX86.F2.Prove.F5c.Lift.Ilp

namespace ConLecheX86.F2.Prove.F5c.Lift.IlpM

theorem keptCellsWM_noRO (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (S B : BitVec 64) (k : View.KeptW) :
    SepProp.NoRO (View.WholeM.keptCellsW M S B k) := by
  unfold View.WholeM.keptCellsW LitCell ConLecheX86.Prove.Nat.Node.LimbCells ConLecheX86.Prove.Nat.Node.BoolCells
    ConLecheX86.F2.Prove.View.KeptW.lbvI ConLecheX86.Prove.F5.Read.LbvImg.cells T1MCells T2MCells SideCells
  refine (ConLecheX86.Prove.View.xCells_noRO _ _).sepConj ((ConLecheX86.Prove.View.pairCells_noRO _ _).sepConj
    ((ConLecheX86.Prove.View.lgCells_noRO _ _).sepConj
    ((SepProp.NoRO.pointsTo64 _ _).sepConj ((ConLecheX86.Prove.View.dCells_noRO _ _ _ _ _).sepConj
      ((ConLecheX86.Prove.View.dCells_noRO _ _ _ _ _).sepConj
      ((SepProp.NoRO.pointsTo64 _ _).sepConj ((SepProp.NoRO.pointsTo32 _ _).sepConj
        ((SepProp.NoRO.pointsToWords64 _ _).sepConj ?_))))))))
  repeat (first
    | with_reducible exact ConLecheX86.F2.Prove.Kept.MemoTable.tblAll_noro _ _
    | with_reducible exact ConLecheX86.F2.Prove.Kept.MemoTable.frCells_noro _ _
    | refine (SepProp.NoRO.pointsTo64 _ _).sepConj ?_
    | refine (SepProp.NoRO.pointsTo32 _ _).sepConj ?_
    | refine (SepProp.NoRO.pointsToWords64 _ _).sepConj ?_
    | exact SepProp.NoRO.pointsTo64 _ _
    | exact SepProp.NoRO.pointsTo32 _ _
    | exact SepProp.NoRO.pointsToWords64 _ _
    | exact ConLecheX86.Prove.Store.bitCells_noRO _ _
    | refine SepProp.NoRO.sepConj ?_ ?_)

section Main

variable [XHost] {L2 : Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : View.WholeLaws L2)

/-- The knot's view of `instLPK` at the whole view. -/
abbrev VW : F7.KView := F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)

/-- The knot's cells besides the environment's. -/
def ilRest (S B : BitVec 64) (x : F7.KImg (VW M L)) : SepProp :=
  StoreCells2 B S x.img ∗ View.wT.cells S x.tv ∗ (ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs) ∗
    View.WholeM.keptCellsW M S B x.kept

theorem kcells_eq (S B : BitVec 64) (x : F7.KImg (VW M L)) :
    F7.KCells (VW M L) S B x = (EnvCells S x.env ∗ ilRest M L S B x) := by
  show (StoreCells2 B S x.img ∗ View.wT.cells S x.tv ∗ EnvCells S x.env ∗
    (ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs) ∗ View.WholeM.keptCellsW M S B x.kept) = _
  unfold ilRest
  ac_rfl

def ilFrame (S : BitVec 64) (x : F7.KImg (VW M L)) (φ : Nat) (e : Bool) : SepProp :=
  (ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs) ∗ ConLecheX86.Prove.Kept.XCells S x.kept.x ∗
    ConLecheX86.Prove.Kept.PairCells S x.kept.p ∗ ConLecheX86.Prove.Kept.LGCells S x.kept.l ∗
    ConLecheX86.Prove.Kept.DCells S ConLecheX86.Prove.View.oRuleB ConLecheX86.Prove.View.oRuleM
      ConLecheX86.Prove.View.oRuleS x.kept.rule ∗
    ConLecheX86.Prove.Kept.DCells S ConLecheX86.Prove.View.oLeqvB ConLecheX86.Prove.View.oLeqvM
      ConLecheX86.Prove.View.oLeqvS x.kept.leqv ∗ ConLecheX86.Prove.F7.FuelCell S φ ∗ ConLecheX86.Prove.F7.TowerCell S e ∗
    LitCell S x.kept.lr ∗ ((S + 448#64) ↦₆₄ x.kept.irTop) ∗ ((S + 456#64) ↦₆₄ x.kept.irK) ∗
    ((S + 464#64) ↦₃₂ x.kept.irOne) ∗ ((S + 472#64) ↦₆₄ x.kept.ilTop) ∗ ((S + 480#64) ↦₆₄ x.kept.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) x.kept.lsp ∗
    ConLecheX86.Prove.Nat.Node.BoolCells S x.kept.bt x.kept.bf ∗ x.kept.lbvI.cells S ∗
    T1MCells S x.kept.t1m ∗ T2MCells S x.kept.t2m ∗ ConLecheX86.F2.Prove.View.irTailW S x.kept

/-- **The memory: the lent cells and the knot's rest are the native memory (at the view `NV.tv P`) and the
frame.** -/
theorem mem_eq (P : Store → StoreImg2 → StoreTImg → Prop) (S B r lim lo : BitVec 64) (x : F7.KImg (VW M L))
    (φ : Nat) (e : Bool) (ila : ILA) (y : LPArgs (NV.tv P)) (hL : y.L = lists x.env ila) (hlim : y.lim = lim)
    (hwb : y.wbase = x.kept.wb) (hlo : y.lo = lo) (hks : OKL x.env ila.ks) (hvs : OKL x.env ila.vs) :
    (lentOf x.env ila ∗ (ilRest M L S B x ∗ KnotWords S lim φ e ∗ memRegion lo (r.toNat - lo.toNat))) =
      (LPMem y B S r x.img x.tv x.kept.gen x.kept.walk ∗ ilFrame M L S x φ e) := by
  show _ = ((StoreCells2 B S x.img ∗ View.wT.cells S x.tv ∗ y.L.cells ∗ LimitCell S y.lim ∗
    WalkCells S x.kept.gen y.wbase x.kept.walk ∗ StackCells y.lo r) ∗ ilFrame M L S x φ e)
  simp only [LPLists.cells, hL, hlim, hwb, hlo, lists, cells_uloc _ _ hks, cells_uloc _ _ hvs,
    pointsToWords64RO_nil, emp_sepConj, StackCells, WalkCells, ilRest, ilFrame, KnotWords, lentOf,
    View.WholeM.keptCellsW]
  ac_rfl

/-- The kept image after a call: the walk memo's generation and words replaced. -/
def keptW' (kp : View.KeptW) (gen' : BitVec 32) (ws' : List (BitVec 64)) : View.KeptW :=
  { kp with gen := gen', walk := ws' }

/-- The knot image after a call. -/
def ximg (x : F7.KImg (VW M L)) (img' : StoreImg2) (vi' : StoreTImg) (gen' : BitVec 32) (ws' : List (BitVec 64)) :
    F7.KImg (VW M L) :=
  ⟨img', vi', x.env, keptW' x.kept gen' ws', x.hs⟩

/-- The native ghost of a knot call, at the view `NV.tv (P a.x.tv)` of the entry's T image. -/
def ghost (P : StoreTImg → Store → StoreImg2 → StoreTImg → Prop) (a : F7.KArgs (VW M L) ILA) :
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
def ilPost (a : F7.KArgs (VW M L) ILA) (s : MachineData) (v : Handle) (σ' : RState) (x' : F7.KImg (VW M L))
    (φ' : Nat) : Prop :=
  Red.instLPHF2 a.a.ksL a.a.vsL a.a.h a.σ = .ok (v, σ') ∧ resH v σ' s ∧ F7.KRep (VW M L) a.fe x' σ' ∧
    F7.KGeom (VW M L) a.x x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img

/-- What the caller keeps at the call: the knot's cells besides the environment's, its words, the stack area. -/
def ilQ (a : F7.KArgs (VW M L) ILA) (t : MachineData) : SepProp :=
  ilRest M L a.S a.B a.x ∗ KnotWords a.S a.lim a.φ a.e ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)

/-- What the caller keeps at the return. -/
def ilQ' (a : F7.KArgs (VW M L) ILA) (t s : MachineData) : SepProp :=
  ∃∗ v : Handle, ∃∗ σ' : RState, ∃∗ x' : F7.KImg (VW M L), ∃∗ φ' : Nat,
    ⌜ilPost M L a s v σ' x' φ'⌝ ∗
      (ilRest M L a.S a.B x' ∗ KnotWords a.S a.lim φ' a.e ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat))

/-- What the caller owns and lends: the environment's cells and the buffers. -/
def ilOwn (a : F7.KArgs (VW M L) ILA) (_t : MachineData) : SepProp := EnvCells a.S a.x.env ∗ ILA.xcells a.a

/-- What the callee is lent. -/
def ilLent (a : F7.KArgs (VW M L) ILA) (_t : MachineData) : SepProp := lentOf a.x.env a.a

/-- **The native contract at the knot's ghost** (the lists' read-only cells in pre and post). -/
def liftC (nd : Nat) : Contract (F7.KArgs (VW M L) ILA) where
  pre a t := ilLent M L a t ∗ ilQ M L a t
  args a t := (F7.instLPK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).args a t
  post a t s := ilQ' M L a t s ∗ ilLent M L a t
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc a t := (F7.instLPK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) nd).acc a t

/-! ## What the caller keeps holds no read-only cell -/

theorem noro_rest (S B : BitVec 64) (x : F7.KImg (VW M L)) : SepProp.NoRO (ilRest M L S B x) := by
  unfold ilRest
  exact (View.storeCells_noRO _ _ _).sepConj ((View.wT.noro S x.tv).sepConj ((noro_w32 _ _).sepConj
    (keptCellsWM_noRO M _ _ _)))

theorem noro_Q' (a : F7.KArgs (VW M L) ILA) (t s : MachineData) : SepProp.NoRO (ilQ' M L a t s) := by
  unfold ilQ'
  refine SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
    SepProp.NoRO.sepExists fun _ => (SepProp.NoRO.pure _).sepConj ((noro_rest M L _ _ _).sepConj ?_)
  unfold KnotWords LimitCell ConLecheX86.Prove.F7.FuelCell ConLecheX86.Prove.F7.TowerCell
  exact (SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _) (SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _)
    (SepProp.NoRO.pointsTo64 _ _))).sepConj (SepProp.NoRO.memRegion _ _)

end Main

end ConLecheX86.F2.Prove.F5c.Lift.IlpM
