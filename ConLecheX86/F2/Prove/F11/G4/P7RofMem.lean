import ConLecheX86.F2.Prove.F11.G4.P7RulesOfWIP
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G2.IdxSorts
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Lemmas
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P7Code
import ConLecheX86.F2.Prove.F11.G4.P7RcModel
import ConLecheX86.F2.Prove.F11.G4.P7RoLemmas
import ConLecheX86.F2.Prove.F11.G4.P7RuleCheck
import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamClosed
import ConLecheX86.F2.Prove.F11.StreamClosedCode
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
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
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4
open_if_ns ConLecheX86.Prove.F11.G4.P7
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P7

namespace ConLecheX86.F2.Prove.F11.G4.P7.RulesOf
open_if_ns ConLecheX86.Prove.F11.G4.P7.RulesOf
open_if_ns ConLecheX86.Prove

/-- **Four neighbouring byte regions are one.** -/
theorem rofm_room4 {A B C D E : BitVec 64} (h1 : A.toNat ≤ B.toNat) (h2 : B.toNat ≤ C.toNat)
    (h3 : C.toNat ≤ D.toNat) (h4 : D.toNat ≤ E.toNat) :
    (memRegion A (B.toNat - A.toNat) ∗ (memRegion B (C.toNat - B.toNat) ∗
      (memRegion C (D.toNat - C.toNat) ∗ memRegion D (E.toNat - D.toNat)))) = memRegion A (E.toNat - A.toNat) := by
  rw [junk_join h3 h4, junk_join h2 (Nat.le_trans h3 h4), junk_join h1 (Nat.le_trans h2 (Nat.le_trans h3 h4))]

/-- **The answer's cells after one more rule**: `u32s (acc ++ [h])` at `rt` is `u32s acc` and the cell at
`rt + 4 |acc|`. -/
theorem rofm_ans_eq {rt : BitVec 64} {acc : List Handle} {h : Handle} {j : Nat} (hj : acc.length = j) :
    X86WP.Heap.pointsToWords32 rt (u32s (acc ++ [h])) =
      X86WP.Heap.pointsToWords32 rt (u32s acc) ∗ ((rt + BitVec.ofNat 64 (4 * j)) ↦₃₂ (BitVec.ofNat 32 h : BitVec 32)) := by
  simp only [u32s]
  rw [List.map_append, X86WP.Heap.WordList.words32_append, List.length_map, hj]
  simp only [List.map_cons, List.map_nil, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil,
    sepConj_emp]

variable [XHost] (T : TierI)

/-- **`loopMem` after `j + 1` constructors** (`r` the stack pointer at the `jmp`, as at the cut after `j`): from the
frame, the knot's cells at the image `x3` and fuel `φ3`, the room from `rt3`, the function's read-only cells and
pins, the answer's first `j` cells and its cell `j` holding `gh`, the answer's bytes above it, the four byte regions
of the callees' room `[top1, rtj)`, `[rtj, rt1)`, `[rt1, rt2)`, `[rt2, rt3)`, the stack area and the frame `R`.
`hacl : |acc| = j`; `hrt` .. `hrt3` the room tops in order (`LoopRegs`' `top1 ≤ rtj` and the three calls' posts). -/
theorem loopMem_step (a : IArgs T RoA) (R : SepProp) (ra : Int64) (t : MachineData) (r : BitVec 64)
    {j : Nat} {σ3 : RState} {x3 : KImg T.V} {φ3 : Nat} {rtj rt1 rt2 rt3 : BitVec 64} {acc : List Handle}
    {as : List (BitVec 64)} {gh : Handle}
    (hacl : acc.length = j) (hrt : (top1 T a).toNat ≤ rtj.toNat) (hrt1 : rtj.toNat ≤ rt1.toNat)
    (hrt2 : rt1.toNat ≤ rt2.toNat) (hrt3 : rt2.toNat ≤ rt3.toNat) :
    (frameMem T a ra t r ∗ KCells T.V a.S a.B x3 ∗ KnotWords a.S a.lim φ3 false ∗ IbRoom a.S a.rb rt3 a.rl ∗
      xcOf T a ∗ pinMem T a as ∗ X86WP.Heap.pointsToWords32 a.rt (u32s acc) ∗
      ((a.rt + BitVec.ofNat 64 (4 * j)) ↦₃₂ (BitVec.ofNat 32 gh : BitVec 32)) ∗
      memRegion (a.rt + BitVec.ofNat 64 (4 * (j + 1))) (round8 (4 * nOf T a) - 4 * (j + 1)) ∗
      memRegion (top1 T a) (rtj.toNat - (top1 T a).toNat) ∗ memRegion rtj (rt1.toNat - rtj.toNat) ∗
      memRegion rt1 (rt2.toNat - rt1.toNat) ∗ memRegion rt2 (rt3.toNat - rt2.toNat) ∗
      memRegion a.lo (r.toNat - a.lo.toNat) ∗ R) ⊢
    loopMem T a R ra t r ⟨j + 1, σ3, x3, φ3, rt3, acc ++ [gh], as⟩ := by
  unfold loopMem
  dsimp only
  rw [rofm_ans_eq hacl, ← rofm_room4 hrt hrt1 hrt2 hrt3]
  exact Entails.of_eq (by ac_rfl)

end ConLecheX86.F2.Prove.F11.G4.P7.RulesOf
