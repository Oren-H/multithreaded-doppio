import ConLecheX86.F2.Prove.F9.CcvTier
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.CcvBridge

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost MemRd)
open ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack)
open ConLecheX86.F2.Prove.F9.Arms (CcvI HOK NFlagOK ccvNeed CcvArgs)

namespace ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11

/-! ## M4a's core view of the tier's context -/

/-- **M4a's `CoreI` of the tier's context**: the state `RState`, its store, the context's four core entry points and
level comparisons. At M4b's instance (`T.I = Arms.indCtx (knotCore mkB) Kc`) it is `knotCore mkB` field for field. -/
@[reducible] def TierI.core (T : TierI) : CoreI where
  CS := RState
  store := RState.store
  withStore := fun s st => { s with store := st }
  infer := T.I.infer
  ensureSort := T.I.ensureSort
  defeq := T.I.defeq
  whnf := T.I.whnf
  isEquivL := T.I.isEquivL
  leqL := T.I.leqL
  bumpGen := T.I.bumpGen

variable (T : TierI)

/-- The layout ghost (moves with the call): the view, the image, the fuel word, the limit word, the room's top. -/
structure CcvG where
  fe : EnvV
  x : KImg T.V
  φ : Nat
  lim : BitVec 64
  rt : BitVec 64

/-- What a layout says of itself alone: the H area holds the view's well-known names, it has 4096 slots, and the
view's two name families leave room for a flag byte. -/
def CcvG.OK {T : TierI} (g : CcvG T) : Prop :=
  HOK g.fe.wk g.x.hs ∧ g.x.hs.length = 4096 ∧ ∀ n, ∃ w, NFlagOK g.fe.wk n w

/-- The layouts with `CcvG.OK`. -/
abbrev CcvGT := { g : CcvG T // g.OK }

/-- The state has an image of `cap` arena units (at some view). -/
def RepAt (cap : Nat) (s : RState) : Prop :=
  ∃ (fe : EnvV) (x : KImg T.V), KRep T.V fe x s ∧ x.img.us.length = cap

section Cells

variable [XHost]

/-- The pure part of the cells. -/
def CcvQ (S B : BitVec 64) (d : CcvD) (s : RState) (g : CcvG T) : Prop :=
  KRep T.V g.fe g.x s ∧ KAcc T.V S B g.x ∧ g.φ ≤ fuelTop ∧ IbRoomOK d.rb g.rt d.rl ∧ IbRoomAcc S g.rt d.rl ∧
    d.rt0.toNat ≤ g.rt.toNat

/-- The cells: the knot's, the room at its current top, BLOCK (read only), and the room's bytes made since the call. -/
def CcvCells (S B : BitVec 64) (d : CcvD) (g : CcvG T) : SepProp :=
  KCells T.V S B g.x ∗ KnotWords S g.lim g.φ false ∗ IbRoom S d.rb g.rt d.rl ∗ d.b.cells ∗
    memRegion d.rt0 (g.rt.toNat - d.rt0.toNat)

/-- **The tier's `W`** at F11. -/
def CcvW (S B : BitVec 64) (d : CcvD) (s : RState) (g : CcvG T) : SepProp :=
  ⌜CcvQ T S B d s g⌝ ∗ CcvCells T S B d g

end Cells

structure CcvFacts (K : ColdI T.core) (hlb : Store → Handle → Bool) : Prop where
  /-- the context's constant check is M4a's at its core view (`rfl` at M4b's instance) -/
  ccv : ∀ fe cv aO aR aS, T.I.checkConstantVal fe cv aO aR aS = checkConstantValAt T.core K fe cv aO aR aS
  /-- the H area's meaning gives the well-known name slots (4096 u32 slots) -/
  hok : ∀ fe st hs, T.V.hOK fe st hs → hs.length = 4096 ∧ HOK fe.wk hs
  /-- the view's Nat-op names and div/mod names are apart (a flag byte exists for every handle) -/
  wkflag : ∀ fe st hs, T.V.hOK fe st hs → ∀ n, ∃ w, NFlagOK fe.wk n w
  /-- the header unit of a live node says what the cold checks say -/
  hdr : ∀ fe x s h, KRep T.V fe x s → LiveN s.store h →
    h < 2 ^ 32 ∧ h < x.img.us.length ∧
      ConLecheX86.F2.Prove.F9.Arms.HdrOK K hlb s.store h ((x.img.us.getD h 0#32).setWidth 64)
  /-- word 2 of a live NAME node (units `n+4`, `n+5`) holds the name flag byte the view's names give -/
  nflag : ∀ fe x s n, KRep T.V fe x s → (∃ v, s.store.node? n = some (.n v)) →
    n + 6 ≤ x.img.us.length ∧ NFlagOK fe.wk n (u64At x.img.us (n + 4))

/-! ## Small lemmas -/

/-- The cells of `W` (its pure part dropped). -/
theorem ccvW_cells [XHost] (S B : BitVec 64) (d : CcvD) (s : RState) (g : CcvG T) :
    CcvW T S B d s g ⊢ CcvCells T S B d g :=
  pure_elim fun _ => entails_refl _

/-- The H area out of the cells. -/
theorem ccvCells_h (S B : BitVec 64) (d : CcvD) (g : CcvG T) :
    CcvCells T S B d g ⊢ (ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.x.hs) ∗
      (StoreCells2 B S g.x.img ∗ T.V.T.cells S g.x.tv ∗
      T.V.envCells S B g.x.env ∗ T.V.keptCells S B g.x.kept ∗ KnotWords S g.lim g.φ false ∗
      IbRoom S d.rb g.rt d.rl ∗ d.b.cells ∗ memRegion d.rt0 (g.rt.toNat - d.rt0.toNat)) := by
  unfold CcvCells KCells
  xent

/-- The arena (32-bit units) out of the cells. -/
theorem ccvCells_arena (S B : BitVec 64) (d : CcvD) (g : CcvG T) :
    CcvCells T S B d g ⊢ (X86WP.Heap.pointsToWords32 B g.x.img.us) ∗ ((((S + 72#64) ↦₆₄ BitVec.ofNat 64 g.x.img.top) ∗
      ((S + 80#64) ↦₆₄ BitVec.ofNat 64 g.x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (g.x.img.limit - 3)) ∗
      HotCellsApp2 S g.x.img.tapp ∗
      HotCellsLam2 S g.x.img.tlam ∗
      HotCellsPi2 S g.x.img.tpi) ∗ T.V.T.cells S g.x.tv ∗
      T.V.envCells S B g.x.env ∗ (ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.x.hs) ∗
      T.V.keptCells S B g.x.kept ∗
      KnotWords S g.lim g.φ false ∗ IbRoom S d.rb g.rt d.rl ∗ d.b.cells ∗
      memRegion d.rt0 (g.rt.toNat - d.rt0.toNat)) := by
  unfold CcvCells KCells StoreCells2
  xent

/-- BLOCK out of the cells. -/
theorem ccvCells_blk (S B : BitVec 64) (d : CcvD) (g : CcvG T) :
    CcvCells T S B d g ⊢ (d.b.bb ↦₆₄ᵣ* d.b.bw) ∗ (KCells T.V S B g.x ∗ KnotWords S g.lim g.φ false ∗
      IbRoom S d.rb g.rt d.rl ∗ memRegion d.rt0 (g.rt.toNat - d.rt0.toNat)) := by
  unfold CcvCells Blk.cells
  xent

theorem off_hdr {h c : Nat} (hh : h < c) : 4 * h + 4 ≤ 4 * c := by omega
theorem off_nflag {n c : Nat} (hn : n + 6 ≤ c) : 4 * n + 16 + 8 ≤ 4 * c := by omega
theorem lt_nflag {n c : Nat} (hn : n + 6 ≤ c) : n + 4 + 1 < c := by omega
theorem addr_nflag (n : Nat) : 4 * (n + 4) = 4 * n + 16 := by omega

/-! ## The instance -/

section Inst

variable [XHost]

end Inst

/-! ## The bridge of `check_constant_val`'s contract -/

section Bridge

variable [XHost]

/-- The cells' ghost of an F11 call. -/
def ccvDOf (a : IArgs T CcvA) : CcvD := ⟨a.a.b, a.rb, a.rt, a.rl⟩

/-- The declaration-level state of an F11 call: the core's state is the call's, the rest is not read. -/
def ccvSOf (a : IArgs T CcvA) : DS T.core :=
  { core := a.σ, env := a.fe.base, wk := a.fe.wk, pins := [], pst := default, inl := (0, 0) }

end Bridge

end ConLecheX86.F2.Prove.F11
