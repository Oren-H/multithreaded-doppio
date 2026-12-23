import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailCuts
import ConLecheX86.F2.Prove.F7.EnvKView
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.ConsRecsBareCode
import ConLecheX86.F2.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Prove.F11.Drv.TailModel
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail.R2V
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.CheckBlockTail

open_if_ns ConLecheX86.F2.Prove.F11.Drv

/-! ## The environment's cells with the word `S_OVL_N` apart -/

/-- `EnvCells S e` without the word `S_OVL_N` (`S + 536`). -/
def EnvCellsO (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws)

/-- **The word `S_OVL_N` first**: `EnvCells S e = (S + 536 ↦ n) ∗ EnvCellsO S e`. -/
theorem EnvCells_ovl (S : BitVec 64) (e : EnvImg) :
    EnvCells S e = (((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ EnvCellsO S e) := by
  unfold EnvCells EnvCellsO
  rw [sepConj_left_comm ((S + 1264#64) ↦₆₄ _), sepConj_left_comm ((S + 1256#64) ↦₆₄ _),
    sepConj_left_comm ((S + 1248#64) ↦₆₄ _)]

/-- The rearrangement behind `KCells_ovl_n`, over plain parts (no view in the types). -/
theorem cells_ovl (A T H Kp : SepProp) (S : BitVec 64) (e : EnvImg) :
    (A ∗ T ∗ EnvCells S e ∗ H ∗ Kp) =
      (((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ (A ∗ T ∗ EnvCellsO S e ∗ H ∗ Kp)) := by
  rw [EnvCells_ovl, sepConj_assoc, sepConj_left_comm T, sepConj_left_comm A]

section
variable [XHost] (W : ConLecheX86.F2.Prove.F7.KView)

/-- The knot cells at `KView.withEnv W` without the word `S_OVL_N`. -/
def OvlRest (S B : BitVec 64) (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) : SepProp :=
  StoreCells2 B S x.img ∗ (ConLecheX86.F2.Prove.F7.KView.withEnv W).T.cells S x.tv ∗ EnvCellsO S x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    (ConLecheX86.F2.Prove.F7.KView.withEnv W).keptCells S B x.kept

/-- **The knot cells with the word `S_OVL_N` first** (its value the image's count `e.n`). -/
theorem KCells_ovl_n {S B r : BitVec 64} (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (h : S = r) :
    KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x =
      (((r + 536#64) ↦₆₄ BitVec.ofNat 64 (EnvImg.n x.env)) ∗ OvlRest W S B x) := by
  subst h
  exact cells_ovl _ _ _ _ S x.env

/-- **`EnvRep`'s overlay count**: the view's overlay has the image's `e.n` entries. -/
theorem ovl_n {fe : EnvV} {x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {σ : RState} (hrep : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ) :
    fe.ovl.length = EnvImg.n x.env :=
  hrep.2.2.1.1.ovl_len

/-- The overlay count fits a word (it is at most `C_OVL = 2^20`). -/
theorem ovl_lt {fe : EnvV} {x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {σ : RState} (hrep : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ) :
    fe.ovl.length < 2 ^ 64 := by
  have h1 := hrep.2.2.1.1.ovl_len
  have h2 := hrep.2.2.1.1.n_le
  unfold COVL at h2
  omega

/-- **The knot cells with the word `S_OVL_N` first, its value the view's overlay count** (`S = r`: the cells' base
and the value of `r14` the load names). -/
theorem KCells_ovl {fe : EnvV} {x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {σ : RState} {S B r : BitVec 64}
    (hrep : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ) (h : S = r) :
    KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x =
      (((r + 536#64) ↦₆₄ BitVec.ofNat 64 fe.ovl.length) ∗ OvlRest W S B x) :=
  (KCells_ovl_n W x h).trans
    (congrArg (fun v => ((r + 536#64) ↦₆₄ BitVec.ofNat 64 v) ∗ OvlRest W S B x) (ovl_n W hrep).symm)

end

theorem ovl_acc [XHost] {V : ConLecheX86.F2.Prove.F7.KView} {S B r : BitVec 64} {x : KImg V} (hacc : KAcc V S B x) (h : S = r) :
    RdOK (r + 536#64) 8 := by
  subst h
  exact (RdOK.of_wr hacc.1.1).sub 536 8 (by omega)

/-! ## At the tier `tierE W K I hI hN` (the cut table's form `T.V`) -/

section Tier
variable [XHost] {W : ConLecheX86.F2.Prove.F7.KView} {K : EnvV → Nat → Bool → KnotH} {I : IndCtx RState}
  {hI : I = indCtxK K I.checkConstantVal false} {hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)}

/-- `KCells_ovl` at `(tierE W K I hI hN).V`: `rw [KCells_ovlE hrep hS]` with `hS : a.S = s.regs.r14.toBitVec`. -/
theorem KCells_ovlE {fe : EnvV} {x : KImg (tierE W K I hI hN).V} {σ : RState} {S B r : BitVec 64}
    (hrep : KRep (tierE W K I hI hN).V fe x σ) (h : S = r) :
    KCells (tierE W K I hI hN).V S B x =
      (((r + 536#64) ↦₆₄ BitVec.ofNat 64 fe.ovl.length) ∗ OvlRest W S B x) :=
  KCells_ovl W hrep h

theorem ovl_ltE {fe : EnvV} {x : KImg (tierE W K I hI hN).V} {σ : RState}
    (hrep : KRep (tierE W K I hI hN).V fe x σ) : fe.ovl.length < 2 ^ 64 :=
  ovl_lt W hrep

end Tier

/-! ## Test: the two instructions stepped by `xrun` over the equation (the recipe of the main proof) -/

namespace Test

open Kraken.X64.Parser

variable [XHost] (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
  (hI : I = indCtxK K I.checkConstantVal false) (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))

end Test

end ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail.R2V
