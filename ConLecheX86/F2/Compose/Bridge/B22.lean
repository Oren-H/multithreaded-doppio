import ConLecheX86.Compose.Bridge.B22
import ConLecheX86.Prove.F11.StreamClosedK
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.Prove.Store.Acc
import ConLecheX86.M3a.RedBase
import X86WP.Heap.Store
import X86WP.Mech.Contract
import ConLecheX86.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Compose.Bridge.B22
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge
open_if_ns ConLecheX86.Compose.Bridge.B22

open ConLecheX86.Prove.F11.Dread ConLecheX86.Prove.F11.WalkPureAux

/-! ## The model: M3a's handle readers are the pure readings -/

/-- **The to-form's model runs**: M4b's `getAppFn` then `getAppArgs` at `coreWalkFuel`, at the tier's context, on a
live node below `2^32` of a well-formed store, answer the pure readings and leave the state as it was. -/
theorem spine_run (T : ConLecheX86.F2.Prove.F11.TierI) {σ : RState} (hwf : σ.store.WF) {e : Handle} (hl : LiveX σ.store e)
    (h32 : e < 2 ^ 32) :
    (do
      let h ← @getAppFn RState T.I coreWalkFuel e
      let as ← @getAppArgs RState T.I coreWalkFuel e
      pure (as.length, h) : AM RState (Nat × Handle)).run σ =
      .ok (((appArgsP σ.store e).length, appFnP σ.store e), σ) := by
  have hwf' : (@IndCtx.store RState T.I σ).WF := by rw [T.store_eq]; exact hwf
  have hl' : LiveX (@IndCtx.store RState T.I σ) e := by rw [T.store_eq]; exact hl
  rw [StateT.run_bind, @getAppFn_run RState T.I σ hwf' coreWalkFuel e hl' (lt_fuel h32), ok_bind,
    StateT.run_bind, @getAppArgs_run RState T.I σ hwf' coreWalkFuel e hl' (lt_fuel h32), ok_bind,
    StateT.run_pure, T.store_eq]
  rfl

/-! ## The frame: the knot's cells besides the arena words -/

open ConLecheX86.Prove.F11.StreamClosedK (meets_refine_res)

def storeRestU (S : BitVec 64) (img : StoreImg2) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    HotCellsApp2 S img.tapp ∗
    HotCellsLam2 S img.tlam ∗
    HotCellsPi2 S img.tpi

def kRestU (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V) :
    SepProp :=
  V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    V.keptCells S B x.kept

/-- The knot's geometry from an image to itself. -/
theorem kgeom_reflU (V : ConLecheX86.F2.Prove.F7.KView) (x : ConLecheX86.F2.Prove.F7.KImg V) :
    ConLecheX86.F2.Prove.F7.KGeom V x x :=
  ⟨⟨rfl, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, V.tGeom_refl _, rfl, rfl, V.keptGeom_refl _⟩

/-- The knot's pre is the arena units beside the frame. -/
theorem pre_split {V : ConLecheX86.F2.Prove.F7.KView} {S B r15 : BitVec 64} (h15 : r15 = B)
    (x : ConLecheX86.F2.Prove.F7.KImg V) (W : SepProp) :
    ConLecheX86.F2.Prove.F7.KCells V S B x ∗ W ⊢
      (X86WP.Heap.pointsToWords32 r15 x.img.us) ∗ (storeRestU S x.img ∗ kRestU V S B x ∗ W) := by
  rw [h15]
  have e : ConLecheX86.F2.Prove.F7.KCells V S B x =
      ((X86WP.Heap.pointsToWords32 B x.img.us) ∗ storeRestU S x.img) ∗ kRestU V S B x := by
    simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2, storeRestU, kRestU, sepConj_assoc]
  rw [e, sepConj_assoc, sepConj_assoc]
  exact entails_refl _

/-- The arena units beside the frame are the knot's cells. -/
theorem post_join {V : ConLecheX86.F2.Prove.F7.KView} {S B r15 : BitVec 64} (h15 : r15 = B)
    (x : ConLecheX86.F2.Prove.F7.KImg V) (W : SepProp) :
    (X86WP.Heap.pointsToWords32 r15 x.img.us) ∗ (storeRestU S x.img ∗ kRestU V S B x ∗ W) ⊢
      ConLecheX86.F2.Prove.F7.KCells V S B x ∗ W := by
  rw [h15]
  have e : ConLecheX86.F2.Prove.F7.KCells V S B x =
      ((X86WP.Heap.pointsToWords32 B x.img.us) ∗ storeRestU S x.img) ∗ kRestU V S B x := by
    simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2, storeRestU, kRestU, sepConj_assoc]
  rw [e, sepConj_assoc, sepConj_assoc]
  exact entails_refl _

/-! ## The bridge -/

variable [XHost]

theorem spineLenK_of_spineLenC {T : ConLecheX86.F2.Prove.F11.TierI} {nd d : Nat} {e : Int64}
    (h : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets d e) : (ConLecheX86.F2.Prove.F11.spineLenK T nd).Meets d e := by
  refine meets_refine_res h ?_
  intro y t _ _ hargs hacc _
  obtain ⟨_, h15, ⟨hrdi, hlive⟩, hrep, -, -, -, -⟩ := hargs
  obtain ⟨hka, -, -⟩ := hacc
  refine ⟨⟨y.σ.store, y.x.img, y.a.e⟩,
    storeRestU y.S y.x.img ∗ kRestU T.V y.S y.B y.x ∗
      (KnotWords y.S y.lim y.φ y.e ∗ emp ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    exact pre_split h15 y.x _
  ·
    exact ⟨hrep.1, hlive, hrdi⟩
  ·
    show RdOK t.noMem.regs.r15.toBitVec (4 * y.x.img.us.length)
    rw [h15]; exact hka.1.2.1
  ·
    intro s hr
    obtain ⟨k, hh, hk, hhd, hrax, hrdx, hlh⟩ := hr
    have hwf : y.σ.store.WF := hrep.1.wf
    have hl : LiveX y.σ.store y.a.e := hlive
    have h32 : y.a.e < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hlive
    have e1 : hh = appFnP y.σ.store y.a.e := by
      have := appFnS_eq hwf y.a.e hl
      rw [hhd] at this
      exact Option.some.inj this
    have e2 : k = (appArgsP y.σ.store y.a.e).length := by
      have := numArgsS_eq hwf y.a.e 0 hl
      rw [hk, Nat.zero_add] at this
      exact Option.some.inj this
    have hrun := spine_run T hwf hl h32
    rw [← e1, ← e2] at hrun
    refine entails_trans (post_join h15 y.x _) ?_
    exact Entails.sepExists_right (k, hh) (Entails.sepExists_right y.σ (Entails.sepExists_right y.x
      (Entails.sepExists_right y.φ (SepProp.pure_intro
        ⟨hrun, ⟨hrax, hrdx, hlh⟩, hrep, kgeom_reflU T.V y.x, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩))))
  ·
    intro _ _; trivial
  ·
    intro _ _ he; exact he.elim

end ConLecheX86.F2.Compose.Bridge.B22
