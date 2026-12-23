import ConLecheX86.F2.Prove.F9.ResolveC
import ConLecheX86.F2.Prove.F9.UcTopSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.CrCode
import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.F9.UcCode
import ConLecheX86.F2.Prove.F9.UcCrForm
import ConLecheX86.F2.Prove.F9.UcSpec
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc)
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.Prove.Walk (aWords StampsLe)
open ConLecheX86.F2.Prove.F9.Uc.CrForm (CArgs TopCells HNames HWk)
open ConLecheX86.Prove.F9.Resolve (EArg unresClass stopLabel)
open ConLecheX86.F2.Prove.F9.Resolve (unresDC unresBase)

namespace ConLecheX86.F2.Prove.F9.Uc
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Uc

/-! ## What the bridge needs of the knot view -/

/-- **What the knot view must say for the two bridges.** `env` is statement that the view's environment
fields are ENV view; the rest is the walk memo half of the kept tables (T14: the base word `S + 928`,
the generation `S + 532`, the area at the base) and the meaning of the H slots the written walk reads. -/
structure UcLink [XHost] (V : ConLecheX86.F2.Prove.F7.KView) where
  /-- environment link. -/
  env : F2.Prove.F11.Leaf.EnvLink V
  /-- the walk area's base, as the word at `S + 928` holds it -/
  wb : V.Kept → BitVec 64
  /-- the walk generation, as the u32 at `S + 532` holds it -/
  gen : V.Kept → BitVec 32
  /-- the walk area's words -/
  walk : V.Kept → List (BitVec 64)
  /-- the literal word, as the word at `S + 704` holds it -/
  lit : V.Kept → BitVec 64
  /-- the kept tables other than the walk memo and the literal word -/
  rest : BitVec 64 → BitVec 64 → V.Kept → SepProp
  /-- the memo image with another generation and another area -/
  put : V.Kept → BitVec 32 → List (BitVec 64) → V.Kept
  /-- the literal word and the walk memo are exactly four cells of the kept tables' cells -/
  cells : ∀ S B k, V.keptCells S B k =
    rest S B k ∗ LitCell S (lit k) ∗ ((S + 928#64) ↦₆₄ wb k) ∗ ((S + 532#64) ↦₃₂ gen k) ∗ (wb k ↦₆₄* walk k)
  put_rest : ∀ S B k g w, rest S B (put k g w) = rest S B k
  put_lit : ∀ k g w, lit (put k g w) = lit k
  put_wb : ∀ k g w, wb (put k g w) = wb k
  put_gen : ∀ k g w, gen (put k g w) = g
  put_walk : ∀ k g w, walk (put k g w) = w
  acc : ∀ S B k, V.keptAcc S B k → (walk k).length = aWords → X86WP.WrOK (wb k) (8 * aWords)
  /-- the memo of a state the view admits has `aWords` words, no stamp above the generation, and an area that
  does not wrap. All three are facts about the IMAGE, so `keptOK` is their only possible source: a view's
  access predicate says what is writable, never where the area lies (`WrOK` is modulo `2 ^ 64`). -/
  memo : ∀ fe im k σ, V.keptOK fe im k σ →
    (walk k).length = aWords ∧ StampsLe (gen k) (walk k) ∧ (wb k).toNat + 8 * aWords ≤ 2 ^ 64
  put_ok : ∀ fe im k σ g w, V.keptOK fe im k σ → w.length = aWords → StampsLe g w →
    V.keptOK fe im (put k g w) σ
  put_geom : ∀ k g w, w.length = aWords → (walk k).length = aWords → V.keptGeom k (put k g w)
  /-- **what the literal flags and the exit class stand on**: at a state the view admits, the H slots of the literal
  names hold their handles and the literal word holds the flags of the table (`HNames`), the slots are the view's
  well-known names (`HWk`), and `sorryAx`'s slot too (`HSorry`). -/
  hnames : ∀ fe im k (σ : RState) hs, V.keptOK fe im k σ → V.hOK fe σ.store hs →
    HNames σ.store fe (lit k) hs ∧ HWk hs fe.wk ∧ HSorry hs fe.wk

variable [XHost] (T : ConLecheX86.F2.Prove.F11.TierI)

/-- The cells-form ghost of a knot call (`c := 0`: `unres_class` and `cv_resolve` do not use `cr_names`'
count field). -/
def cOf (L : UcLink T.V) (a : KArgs T.V EArg) : CArgs where
  S := a.S
  B := a.B
  st := a.σ.store
  img := a.x.img
  V := a.fe
  e := L.env.img a.x.env
  f := a.φ
  lr := L.lit a.x.kept
  hs := a.x.hs
  lim := a.lim
  gen := L.gen a.x.kept
  A := L.wb a.x.kept
  aws := L.walk a.x.kept
  lo := a.lo
  h := a.a.e
  c := 0

/-- The knot's cells the cells form does not own: the store's other tables, the kept tables besides the walk
memo, and the tower word. -/
def restU (L : UcLink T.V) (a : KArgs T.V EArg) : SepProp :=
  T.V.T.cells a.S a.x.tv ∗ L.rest a.S a.B a.x.kept ∗ TowerCell a.S a.e

/-- The cells-form ghost at the memo the callee left. -/
def cPut (L : UcLink T.V) (a : KArgs T.V EArg) (g : BitVec 32) (w : List (BitVec 64)) : KImg T.V :=
  { a.x with kept := L.put a.x.kept g w }

/-! ## The pre, the entry facts and the access facts -/

/-- **The knot's cells are the cells form's plus the rest** (the template's `pre_split`). -/
theorem pre_eq (L : UcLink T.V) (nd : Nat) (a : KArgs T.V EArg) (t : MachineData) :
    (unresDC T nd).pre a t = (ucTopC.pre (cOf T L a) t ∗ restU T L a) := by
  simp only [unresDC, unresBase, ConLecheX86.F2.Prove.F7.rmC, ucTopC, TopCells, F2.Prove.F9.Cr.TopCells, cOf, restU, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KnotWords,
    LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.Env.FuelCell, L.cells, L.env.cells]
  simp only [sepConj_assoc]
  ac_nf

/-- The entry facts of the cells form, out of the knot's. -/
theorem args_of (L : UcLink T.V) {nd : Nat} (hnd : 96 ≤ nd) (a : KArgs T.V EArg) (t : MachineData)
    (h14 : t.regs.r14.toBitVec = a.S) (h15 : t.regs.r15.toBitVec = a.B)
    (hdi : t.regs.rdi.toBitVec.toNat = a.a.e) (hlive : LiveE a.σ.store a.a.e)
    (hrep : KRep T.V a.fe a.x a.σ) (hφ : a.φ ≤ fuelTop)
    (hslack : a.lo.toNat + cStackSlack ≤ a.lim.toNat)
    (hneed : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat)
    (hsorry : SorryLive a.σ.store a.fe.wk) :
    TopArgs (cOf T L a) t := by
  obtain ⟨him, -, henv, hh, hkept⟩ := hrep
  obtain ⟨hn, hw, hs⟩ := L.hnames a.fe a.x.img a.x.kept a.σ a.x.hs hkept hh
  obtain ⟨hlen, hstp, hroom⟩ := L.memo a.fe a.x.img a.x.kept a.σ hkept
  refine ⟨h14, h15, hdi, him, L.env.ok a.fe a.σ.store a.x.img a.x.env henv, ?_, hn, hw, hs, hsorry,
    hlen, hstp, ?_, ?_, hroom, ?_⟩
  · obtain ⟨w, hw'⟩ := Option.isSome_iff_exists.1 hlive
    exact ⟨w, ConLecheX86.Link.node?_of_viewE hw'⟩
  · show a.lo.toNat + 64 ≤ a.lim.toNat
    simp only [cStackSlack] at hslack; omega
  · show a.lo.toNat + 96 ≤ t.regs.rsp.toBitVec.toNat
    omega
  · show a.φ < 2 ^ 64
    simp only [fuelTop] at hφ; omega

/-- The access facts of the cells form, out of the knot's (the three state-block words come from
`StoreAcc`'s first component, as the template's `hacc'` does). `hlen` is the memo's length, which `L.acc`
needs and which the caller reads off `L.memo` at the same `keptOK` that `args_of` uses. -/
theorem acc_of (L : UcLink T.V) (a : KArgs T.V EArg) (t : MachineData)
    (hka : KAcc T.V a.S a.B a.x) (harea : StackArea a.lo t.regs.rsp.toBitVec)
    (hlen : (L.walk a.x.kept).length = aWords) :
    TopAcc (cOf T L a) t := by
  obtain ⟨hsa, -, henv, hhs, hkept⟩ := hka
  exact ⟨hsa, L.env.acc a.S a.B a.x.env henv, hhs, RdOK.of_wr (hsa.1.sub 56 8 (by omega)),
    hsa.1.sub 532 4 (by omega), RdOK.of_wr (hsa.1.sub 928 8 (by omega)),
    L.acc a.S a.B a.x.kept hkept hlen, harea⟩

/-- **The cells of the memo a callee left**, in the knot's form and in the cells form. -/
theorem cells_eq (L : UcLink T.V) (a : KArgs T.V EArg) (g : BitVec 32) (w : List (BitVec 64)) (f : Nat)
    (rsp : BitVec 64) :
    (ConLecheX86.F2.Prove.F7.KCells T.V a.S a.B (cPut T L a g w) ∗ KnotWords a.S a.lim f a.e ∗ emp ∗
        memRegion a.lo (rsp.toNat - a.lo.toNat))
      = (TopCells (cOf T L a) g w f rsp ∗ restU T L a) := by
  simp only [cOf, cPut, restU, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, TopCells, F2.Prove.F9.Cr.TopCells, KnotWords, LimitCell,
    ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.Env.FuelCell, L.cells, L.env.cells,
    L.put_rest, L.put_lit, L.put_wb, L.put_gen, L.put_walk]
  simp only [sepConj_assoc]
  ac_nf

end ConLecheX86.F2.Prove.F9.Uc
