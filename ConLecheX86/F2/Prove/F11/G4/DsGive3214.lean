import ConLecheX86.F2.Prove.F11.G4.AuxFire32151
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.FireBase151
import ConLecheX86.F2.Prove.F11.G4.FireEntry151
import ConLecheX86.F2.Prove.F11.G4.FireLem151
import ConLecheX86.F2.Prove.F11.G4.FireLev151
import ConLecheX86.F2.Prove.F11.G4.FirePin151
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4.RecsIC32283
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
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
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.G4.DsGive3214
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4

open ConLecheX86.F2.Prove.F11.G4.AuxFire151 ConLecheX86.F2.Prove.F11.G4.AuxFire32151
open_if_ns ConLecheX86.F2.Prove.F11.G4
open ConLecheX86.F2.Prove.F11.G4.DsAt32293 (DsAt32)

section Ds

variable (T : TierI) [XHost]

theorem ds_give32 (y : IArgs T FireArgs32) (b : BitVec 64) (i : Nat) (h : DsAt32 T y b i)
    (hi : i < y.a.M.ds.length) :
    ((b ↦₃₂ᵣ BitVec.ofNat 32 (y.a.M.ds.getD i 0)) ∗ Dgen.ROCells32 y.a.R32) ⊢ Dgen.ROCells32 y.a.R32 := by
  obtain ⟨tm, -, -, ⟨ws, hin32, hmap⟩, hb⟩ := h
  have hlen : ws.length = y.a.M.ds.length := by rw [← hmap, List.length_map]
  have hiw : i < ws.length := by omega
  have hval : BitVec.ofNat 32 (y.a.M.ds.getD i 0) = ws.getD i 0#32 := by
    rw [← hmap, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hiw), Option.getD_some,
      List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw, Option.getD_some,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have haddr : b = tmDs tm + BitVec.ofNat 64 i * 4#64 := by
    rw [hb, ConLecheX86.Prove.F9.ofNat_mul4]
  have hD : (ws.drop i).take [ws.getD i 0#32].length = [ws.getD i 0#32] := by
    rw [List.drop_eq_getElem_cons hiw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw,
      Option.getD_some]
    rfl
  have hg := ConLecheX86.Prove.F11.Blk.RbLoops.ro32_give (tmDs tm) ws i [ws.getD i 0#32]
    (by simp only [List.length_singleton]; omega) hD
  rw [ConLecheX86.Prove.F9.pointsToWords32RO_cons, ConLecheX86.Prove.F9.pointsToWords32RO_nil,
    ← ConLecheX86.Prove.F9.ofNat_mul4] at hg
  rw [hval, haddr, ← ConLecheX86.Prove.F11.StreamRO32.ro_eq32 hin32]
  refine SepProp.entails_trans ?_ (SepProp.sepConj_mono_right hg)
  xent

end Ds

end ConLecheX86.F2.Prove.F11.G4.DsGive3214
