import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F5c.CalleesC
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F5c.LPModel
import ConLecheX86.F2.Prove.F5c.LiftIlpCore
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.Prove.F7.KWalk
import ConLecheX86.Prove.F5c.Contracts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvAcc EnvCells)
open ConLecheX86.Prove.F7 (ILA resLv KLoc LimitCell FuelCell TowerCell KnotWords)
open ConLecheX86.F2.Prove.F7 (KView KImg KArgs KRep KGeom KCells StoreStep2 EnvOKW lvlSubstK areaWs)
open ConLecheX86.Prove.View (oRuleB oRuleM oRuleS oLeqvB oLeqvM oLeqvS)
open ConLecheX86.F2.Prove.View (WholeLaws wholeKView wT wTGeom keptOKW keptCellsW)
open ConLecheX86.Prove.F5c (LPLists StackCells LvOK)
open ConLecheX86.F2.Prove.F5c (SubstArgs lvlSubstC substLW_grows)
open ConLecheX86.F2.Prove.F5c.Lift.Ilp (uloc lists lentOf OKL addr_uloc cells_uloc okl_of_holds holds_uloc
  lends_own sigC sigC_meets VW ilRest kcells_eq ilQ ilOwn ilLent noro_rest)

namespace ConLecheX86.F2.Compose.Bridge

namespace LvlSubstLift

/-! ## The model side of `lvl_subst` -/

/-- A level handle that decodes is a live level node. -/
theorem liveL_of_dec {st : Store} {u : Handle} (hd : (st.decodeL u).isSome) : (st.viewL? u).isSome := by
  rw [Store.decodeL.eq_def] at hd
  cases hv : st.viewL? u with
  | none => rw [hv] at hd; simp at hd
  | some _ => rfl

theorem substLH_ok {σ : RState} {ks vs : List Handle} {h r : Handle} {st' : Store}
    (hrun : substLWF2 σ.store ks vs h = some (r, st')) :
    Red.substLHF2 ks vs h σ = .ok (r, { σ with store := st' }) := by
  simp only [Red.substLHF2, Red.runW, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hrun, set,
    StateT.set, MonadStateOf.set, Pure.pure, StateT.pure, Except.bind, Except.pure]

section Acc

variable [XHost]

theorem acc_uloc' {e : EnvImg} (he : EnvAcc e) {k : KLoc} (hk : OKL e k) (hx : k.acc) : (uloc e k).acc := by
  cases k with
  | arena q => trivial
  | env base q =>
    have hk' : base = e.eb ∨ base = e.rb := hk
    show RdOK base (8 * (areaWs e base).length)
    unfold areaWs
    by_cases h1 : base = e.eb
    · rw [ite_eq_left h1, h1]; exact RdOK.of_wr he.1
    · rw [ite_eq_right h1, hk'.resolve_left h1]; exact RdOK.of_wr he.2.2.2
  | buf a cs => exact hx

end Acc

/-! ## The view, the forms, the contracts -/

section Main

variable [XHost] {L2 : Lim2} (L : WholeLaws L2)

/-- **`lvlSubstC`'s memory** at the state block `S`, arena `B`, stack pointer `r`, with the image `img`, `vi`
(the walk memo area is NOT in it). -/
def subMem {i0 : StoreTImg} (y : SubstArgs (wTg i0)) (B S r : BitVec 64) (img : StoreImg2) (vi : StoreTImg) :
    SepProp :=
  StoreCells2 B S img ∗ wT.cells S vi ∗ y.L.cells ∗ LimitCell S y.lim ∗ StackCells y.lo r

/-! ## What the caller keeps holds no read-only cell -/

/-! ## The model side at the whole view -/

/-! ## The three steps -/

end Main

end LvlSubstLift

end ConLecheX86.F2.Compose.Bridge
