import ConLecheX86.F2.Prove.F11.DgenRFtMadeC
import ConLecheX86.F2.Prove.F11.DgenMadeR
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchLvls
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P3Spec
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
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierLendE
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.ReadC2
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.G2.Ctors
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Dgen.RFt
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen

open_if_ns ConLecheX86.Prove.F11.G4.P3
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dgen ConLecheX86.F2.Prove.F11.G4.P3

variable (T : TierI)

theorem nfsV3_keep {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {fts : List Handle}
    {tbl : List NestCtorNf} : ∀ (ms : List TargetMajor) (σ σ' : RState) (v : List TargetMajor),
    @classesNfsF2 RState T.I mode fe p fts tbl ms σ = .ok (v, σ') →
    v.length = ms.length ∧ ∀ i (h1 : i < v.length) (h2 : i < ms.length), v[i] = { ms[i] with nfs := v[i].nfs }
  | [], σ, σ', v, h => by
    simp only [classesNfsF2] at h
    obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h
    exact ⟨rfl, fun i h1 => absurd h1 (by simp)⟩
  | m :: ms, σ, σ', v, h => by
    simp only [classesNfsF2] at h
    obtain ⟨esF2, s1, -, h2⟩ := ConLecheX86.Link.RM.bind_ok.mp h
    obtain ⟨rest, s2, h3, h4⟩ := ConLecheX86.Link.RM.bind_ok.mp h2
    obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h4
    obtain ⟨l1, l2⟩ := nfsV3_keep ms s1 _ rest h3
    refine ⟨by simp [l1], fun i h1 h2 => ?_⟩
    cases i with
    | zero => rfl
    | succ i => simpa using l2 i (by simp at h1; omega) (by simp at h2; omega)

variable [XHost]

theorem satImp_drop_any (B : SepProp) : SatImp (B ∗ anyHeap) B := by
  intro m F hm
  rw [sepConj_assoc] at hm
  exact SepProp.Satisfies.drop_mid hm

/-! ## `noRO_C` at `ccSig`: `ib_classes_ctors`' out is owned cells and pure facts (`ctorsOut`, `RoomRecs`) -/

end ConLecheX86.F2.Prove.F11.Dgen.RFt
