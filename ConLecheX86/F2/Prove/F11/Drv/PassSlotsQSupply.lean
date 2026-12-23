import ConLecheX86.F2.Prove.F11.Drv.PassSizeQSupply
import ConLecheX86.F2.Prove.F11.Drv.ClassReadRoom
import ConLecheX86.F2.Prove.F11.G4.Part144.CbcEntryModel
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR10
import ConLecheX86.Prove.F11.DgenMajors
import ConLecheX86.Prove.F11.Drv.ClassReadRoom
import ConLecheX86.Prove.F11.G4.Part144.CbcEntryModel

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.Pass
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.Pass

open_if_ns ConLecheX86.F2.Prove.F11.Drv
open ConLecheX86.Prove.F11.Drv.CheckBlockPassCode

variable [XHost] (T : TierI)

theorem passSlotsQ_of (FA : FlagsView) (nd : Nat) (a : IArgs T PassA) (t : MachineData)
    (h : ∀ (s : MachineData) (g : KS T) (fe1 : EnvV) (p1 : BlockShape) (σ1 σ2 σ3 σ4 : RState) (r1 : BitVec 64)
      (hdr0 hdr1 : List (BitVec 64)) (C : BitVec 64) (ctx : NestCtx) (holes : List Handle)
      (cw : List (BitVec 64)) (rt2 rt3 : BitVec 64) (x : G4.P4.CbA) (rd : ClassRead) (ms : List TargetMajor),
      RegC T FA nd a t s → ConLecheX86.F2.Prove.F11.Drv.Pass.KS.OK T a fe1 g →
      F4 T FA a fe1 p1 σ1 σ2 σ3 r1 hdr0 hdr1 C ctx holes rt2 rt3 →
      NctxP C ctx holes cw → ClsOK T a fe1 p1 σ3 σ4 r1 hdr1 ctx cw x rd ms →
      (∃ σ' : RState, @classReadF2 RState T.I p1 fe1 p1.nP p1.recs σ3 = .ok (some rd, σ')) ∧ σ3.store.WF) :
    ConLecheX86.F2.Prove.F11.Drv.Pass.PassSlotsQ T FA nd a t := by
  intro s g fe1 p1 σ1 σ2 σ3 σ4 r1 hdr0 hdr1 C ctx holes cw rt2 rt3 x rd ms hreg hks hf4 hnc hcls
  letI : IndCtx RState := T.I
  letI : ConLecheX86.Link.Ind.IndLaw RState := ConLecheX86.F2.Prove.F11.G4.Part144.EntryModel.emptyLaw_w90 T
  obtain ⟨⟨σ', hrun⟩, hwf⟩ :=
    h s g fe1 p1 σ1 σ2 σ3 σ4 r1 hdr0 hdr1 C ctx holes cw rt2 rt3 x rd ms hreg hks hf4 hnc hcls
  obtain ⟨-, hxp, -, -, -, -, -, ⟨sm, hregs⟩, -, hcbc, -⟩ := id hcls
  obtain ⟨-, -, -, -, -, -, -, -, -, hlv, -, -, -, -, -⟩ := id hregs
  rw [hxp] at hlv
  obtain ⟨-, -, -, -, rc0, rest, hrecs, hsl⟩ := ConLecheX86.F2.Prove.F11.Drv.PassFreezeModel.classes_facts hcbc
  have hmem : rc0 ∈ p1.recs := by rw [hrecs]; simp
  have hst : ConLecheX86.Model.Ind.IndCtx.store σ3 = σ3.store := T.store_eq σ3
  refine ConLecheX86.F2.Prove.F11.Drv.ClassReadRoom.classRead_slots_room_free' (σ := RState) (rc0 := rc0)
    ?_ ?_ ?_ hrun
  · rw [hst]; exact hwf
  · show LiveE (ConLecheX86.Model.Ind.IndCtx.store σ3) rc0.cvR.type
    rw [hst]; exact hlv rc0 hmem
  · rw [hrecs]; rfl

end ConLecheX86.F2.Prove.F11.Drv.Pass
