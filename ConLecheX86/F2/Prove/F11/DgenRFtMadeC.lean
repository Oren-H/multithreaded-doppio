import ConLecheX86.F2.Prove.F11.DgenRFcMade
import ConLecheX86.F2.Prove.F11.DgenRFt
import ConLecheX86.F2.Prove.F11.DgenRFtMade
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
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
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

/-! ## The classes' NFS lists fit the table -/

variable [XHost]
variable {tas : List (BitVec 64)} {tbl : List NestCtorNf}

/-! ## The opening of MS' -/

/-- **The room's write access** (the entry's `IbRoomAcc`): bytes between the entry's top and the limit. -/
theorem ftC_roomW (P : Ph T) (a : IArgs T GA) (hent : EntOK T P a) (gr : BitVec 64) (N : Nat)
    (h1 : a.rt.toNat ≤ gr.toNat) (h2 : gr.toNat + N ≤ a.rl.toNat) : WrOK gr N := by
  obtain ⟨s0, -, hacc⟩ := hent
  obtain ⟨-, hra, -, -⟩ := hacc
  obtain ⟨-, -, -, hW⟩ := hra
  have e : gr = a.rt + BitVec.ofNat 64 (gr.toNat - a.rt.toNat) := by
    apply BitVec.eq_of_toNat_eq
    have := gr.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [e]
  exact hW.sub _ _ (by omega)

/-! ## The view the callee is lent -/

/-! ## The call [64] at `MN := MNm` -/

/-! ## The fields `lendC`, `roC`, `viewInC` (exactly the field types at `P0C T nd`) -/

/-! ## The field `inC` (exactly the field type at `P0C T nd`, `MN := MNm T a`) -/

end ConLecheX86.F2.Prove.F11.Dgen.RFt
