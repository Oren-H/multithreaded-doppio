import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailCuts
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailR3
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailR2
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailR1
import ConLecheX86.F2.Compose.Bridge.OpenPisEC
import ConLecheX86.F2.Compose.Bridge.Ovl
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
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsCheck
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailCode
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailR2L
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailR2V
import ConLecheX86.F2.Prove.F11.Drv.ConsRecsBare
import ConLecheX86.F2.Prove.F11.Drv.ConsRecsBareCode
import ConLecheX86.F2.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Prove.F11.Drv.TailModel
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Bound
import ConLecheX86.F2.Prove.F11.G2.BoundE
import ConLecheX86.F2.Prove.F11.G2.ConsEnvKeep
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G2.IdxSorts
import ConLecheX86.F2.Prove.F11.G2.IdxSortsE
import ConLecheX86.F2.Prove.F11.G2.IsRec
import ConLecheX86.F2.Prove.F11.G2.IsRecCuts
import ConLecheX86.F2.Prove.F11.G2.IsRecK
import ConLecheX86.F2.Prove.F11.G2.IsRecR0
import ConLecheX86.F2.Prove.F11.G2.IsRecR1
import ConLecheX86.F2.Prove.F11.G2.IsRecR2
import ConLecheX86.F2.Prove.F11.G2.IsRecR3
import ConLecheX86.F2.Prove.F11.G2.OvlPushKeep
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
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamRecsCheck
import ConLecheX86.F2.Prove.F11.StreamRulesShape
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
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

namespace ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv

open_if_ns ConLecheX86.F2.Prove.F11.Drv

/-! ## The entry -/

/-- A record of existentially many witnesses with a fact in front, taken apart. -/
theorem sat_exists_pure {ι : Sort _} {F : ι → Prop} {P : ι → SepProp} {m : Mem 64}
    (h : m ⊨ ∃∗ w, ⌜F w⌝ ∗ P w) : ∃ w, F w ∧ m ⊨ P w := by
  obtain ⟨hh, ⟨w, hw⟩, hk⟩ := h
  dsimp only at hw
  rw [pure_sepConj] at hw
  exact ⟨w, hw.1, hh, hw.2, hk⟩

/-- **The entry's memory with the PASS record unpacked**: its witnesses' fact in front, its new chunks joined with
the caller's. -/
theorem unpack_ent {X Y K W I bc PR Q M Fr : SepProp} {R : RO} {ι : Type} {F : ι → Prop} {Rn : ι → RO}
    {G : ι → SepProp} (hP : PR ⊢ ∃∗ w, ⌜F w⌝ ∗ (ROCells (Rn w) ∗ G w)) :
    (X ∗ Y ∗ ((K ∗ W ∗ I ∗ (ROCells R ∗ bc ∗ PR ∗ Q) ∗ M) ∗ Fr)) ⊢
      ∃∗ w, ⌜F w⌝ ∗ (X ∗ Y ∗ ((K ∗ W ∗ I ∗ (ROCells (Rn w ++ R) ∗ bc ∗ G w ∗ Q) ∗ M) ∗ Fr)) := by
  refine SepProp.entails_trans (sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_left <|
    sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_left <|
    sepConj_mono_right <| sepConj_mono_right <| sepConj_mono_left hP) ?_
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Entails.sepExists_elim fun w => Entails.sepExists_right w ?_
  rw [roCells_append]
  conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
  refine pure_elim fun hF => ?_
  refine SepProp.entails_trans ?_ (pure_intro hF)
  xent

/-! ## The composition -/

variable [XHost] (T : TierI)

/-! ## The row's theorem: the three regions discharged -/

end ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail
