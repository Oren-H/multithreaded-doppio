import ConLecheX86.F2.Prove.F5.InstLiftC
import ConLecheX86.F2.Prove.F5.InstLiftModel
import ConLecheX86.F2.Prove.Walk.LiftGoC
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Compose.Bridge.FreshT
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.Prove.F5.InstLiftK
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.View.RBitsIntern

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F11.Tbl (ILA)
open ConLecheX86.Prove.F11.Leaf (u32s)
open ConLecheX86.Prove.F11 (IbList)
open ConLecheX86.Compose.Bridge (withArea meets_area)
open ConLecheX86.F2.Compose.Bridge (FreshFrom freshT freshT_keep)
open ConLecheX86.Prove.F5.InstLift (valsOf rangeAt ilKind VsOK)
open ConLecheX86.Prove.F5.InstLiftK (runStoreW_ok decode_live live_of_decode valsOf_u32s vsOK_of valsDec_of range_eq
  sigZ)

namespace ConLecheX86.F2.Prove.F5.InstLiftK

open ConLecheX86.F2.Prove.F7 (KView KImg KArgs KCells rmC StoreStep2)
open ConLecheX86.F2.Prove.F11 (TierI)
open ConLecheX86.F2.Prove.F5.InstLift (Args instLiftC instLiftW_policy_indep)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc)

/-! ## The view of the walk words and the scratch words -/

section View

variable [XHost]

/-- **Where `inst_lift`'s state words are in a knot view's kept tables**, and what the view says of them. -/
structure ILView (V : KView) where
  /-- `S_WALK_GEN` (S+532, u32) -/
  gen : V.Kept → BitVec 32
  /-- `S_WALK_BASE` (S+928): the T14 area's base -/
  wb : V.Kept → BitVec 64
  /-- the T14 area's words -/
  walk : V.Kept → List (BitVec 64)
  /-- `S_ILIFT_TOP` (S+472) -/
  ilTop : V.Kept → BitVec 64
  /-- `S_ILIFT_K` (S+480) -/
  ilK : V.Kept → BitVec 64
  num : V.Kept → NumSt
  numOk : ∀ k, NumOK (num k)
  /-- the other kept cells -/
  rest : BitVec 64 → BitVec 64 → V.Kept → SepProp
  cells : ∀ S B k, V.keptCells S B k =
    (((S + 532#64) ↦₃₂ gen k) ∗ ((S + 928#64) ↦₆₄ wb k) ∗ (wb k ↦₆₄* walk k) ∗
      ((S + 472#64) ↦₆₄ ilTop k) ∗ ((S + 480#64) ↦₆₄ ilK k) ∗ NumCells S (num k) ∗ memRegion (S + 3920#64) 8) ∗ rest S B k
  ok : ∀ {fe img k σ}, V.keptOK fe img k σ →
    (walk k).length = aWords ∧ StampsLe (gen k) (walk k) ∧ (wb k).toNat + 8 * aWords ≤ 2 ^ 64
  acc : ∀ {S B k}, V.keptAcc S B k → WrOK (wb k) (8 * (walk k).length)
  numAcc : ∀ {S B k}, V.keptAcc S B k → NumAcc S
  upd : V.Kept → BitVec 32 → List (BitVec 64) → BitVec 64 → BitVec 64 → (c : NumSt) → NumOK c → V.Kept
  upd_gen : ∀ k g w a b c h, gen (upd k g w a b c h) = g
  upd_wb : ∀ k g w a b c h, wb (upd k g w a b c h) = wb k
  upd_walk : ∀ k g w a b c h, walk (upd k g w a b c h) = w
  upd_top : ∀ k g w a b c h, ilTop (upd k g w a b c h) = a
  upd_k : ∀ k g w a b c h, ilK (upd k g w a b c h) = b
  upd_num : ∀ k g w a b c h, num (upd k g w a b c h) = c
  upd_rest : ∀ S B k g w a b c h, rest S B (upd k g w a b c h) = rest S B k
  upd_ok : ∀ {fe img k σ g w a b c h}, V.keptOK fe img k σ → w.length = aWords → StampsLe g w →
    (∀ kk, kk < 16 → kk ≠ liftKind → kk ≠ ilKind → LiveFrom kk (gen k) (walk k) g w) →
    V.keptOK fe img (upd k g w a b c h) σ
  upd_geom : ∀ k g w a b c h, w.length = (walk k).length → V.keptGeom k (upd k g w a b c h)

end View

/-! ## The tables view of the native -/

/-- **`V.T` with the geometry of `tv0`** in its predicate (KGeom's `tGeom`). -/
def geomT (V : KView) (tv0 : V.T.Img) : Tables2 where
  Img := V.T.Img
  cells := V.T.cells
  ok st img vi := V.T.ok st img vi ∧ V.tGeom tv0 vi
  acc := V.T.acc
  noro := V.T.noro

/-! ## The model -/

/-- The knot form's model from the memo-free walk. -/
theorem model_ok (T : TierI) {e d : Nat} {vs : List Handle} {σ : RState} {r : Handle} {st' : Store}
    (h : instLiftWF2 memoNever σ.store e vs.toArray.reverse d = some (r, st')) :
    (@instantiateLiftFastF2 RState T.I coreWalkFuel e vs.toArray d) σ = .ok (r, { σ with store := st' }) := by
  have h1 := @runStoreW_ok RState T.I Handle (fun st => instLiftWF2 memoNever st e vs.toArray.reverse d) σ r st'
    (by rw [T.store_eq]; exact h)
  rw [T.setStore_eq] at h1
  exact h1

/-! ## The knot form -/

section Knot

variable [XHost]

def instLiftKZ (T : TierI) (nd : Nat) : Contract (KArgs T.V ILA) :=
  rmC T.V (sigZ nd) (fun x _ _ => @instantiateLiftFastF2 RState T.I coreWalkFuel x.e x.vs.toArray x.d)
    ConLecheX86.Prove.F7.fuelTop

/-- The knot form at one grant `dd + 16 = rsp - lo`, entry store `st0` and tables image `tv0`. -/
def fixK (T : TierI) (nd dd : Nat) (st0 : Store) (tv0 : T.V.T.Img) : Contract (KArgs T.V ILA) :=
  { instLiftKZ T nd with
    args := fun a t => (instLiftKZ T nd).args a t ∧ t.regs.rsp.toBitVec.toNat = a.lo.toNat + (dd + 16) ∧
      a.σ.store = st0 ∧ a.x.tv = tv0 }

/-- What the native does not touch: the environment's cells, the H area, the other kept cells, fuel and tower. -/
def frameOf (T : TierI) (IV : ILView T.V) (y : KArgs T.V ILA) : SepProp :=
  T.V.envCells y.S y.B y.x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
    IV.rest y.S y.B y.x.kept ∗
    ConLecheX86.Prove.F7.FuelCell y.S y.φ ∗ ConLecheX86.Prove.F7.TowerCell y.S y.e

/-- The image after the call. -/
def newImg (T : TierI) (IV : ILView T.V) (y : KArgs T.V ILA) (img' : StoreImg2) (vi' : T.V.T.Img)
    (gen' : BitVec 32) (ws' : List (BitVec 64)) (n1 n2 : BitVec 64) (c' : NumSt) (hc : NumOK c') : KImg T.V :=
  ⟨img', vi', y.x.env, IV.upd y.x.kept gen' ws' n1 n2 c' hc, y.x.hs⟩

end Knot

section Knot2

open ConLecheX86.F2.Compose.Bridge (storeStep_of_fresh mkVC_fresh fresh_internE)
open ConLecheX86.Prove.F7 (LiveE KnotWords LimitCell FuelCell TowerCell cStackSlack)
open ConLecheX86.F2.Prove.F7 (KRep cacheWords2)

variable [XHost]

end Knot2

end ConLecheX86.F2.Prove.F5.InstLiftK
