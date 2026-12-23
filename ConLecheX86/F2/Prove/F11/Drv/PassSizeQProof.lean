import ConLecheX86.F2.Prove.F11.Drv.PassSlotsQSupply
import ConLecheX86.F2.Prove.F11.Drv.PassIdxQSupply
import ConLecheX86.F2.Prove.F11.DgenClassRun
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

variable [XHost] (T : TierI)

def PassWf3 (FA : FlagsView) (nd : Nat) (a : IArgs T PassA) (t : MachineData) : Prop :=
  ∀ (s : MachineData) (g : KS T) (fe1 : EnvV) (p1 : BlockShape) (σ1 σ2 σ3 σ4 : RState) (r1 : BitVec 64)
    (hdr0 hdr1 : List (BitVec 64)) (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64))
    (rt2 rt3 : BitVec 64) (x : G4.P4.CbA) (rd : ClassRead) (ms : List TargetMajor),
    RegC T FA nd a t s → ConLecheX86.F2.Prove.F11.Drv.Pass.KS.OK T a fe1 g →
    F4 T FA a fe1 p1 σ1 σ2 σ3 r1 hdr0 hdr1 C ctx holes rt2 rt3 →
    NctxP C ctx holes cw → ClsOK T a fe1 p1 σ3 σ4 r1 hdr1 ctx cw x rd ms → σ3.store.WF

theorem passSizeQ (FA : FlagsView) (nd : Nat) (a : IArgs T PassA) (t : MachineData)
    (hwf3 : ConLecheX86.F2.Prove.F11.Drv.Pass.PassWf3 T FA nd a t) :
    ConLecheX86.F2.Prove.F11.Drv.Pass.PassSizeQ T FA nd a t :=
  ConLecheX86.F2.Prove.F11.Drv.Pass.passSizeQ_of T FA nd a t
    (ConLecheX86.F2.Prove.F11.Drv.Pass.passSlotsQ_of T FA nd a t
      fun s g fe1 p1 σ1 σ2 σ3 σ4 r1 hdr0 hdr1 C ctx holes cw rt2 rt3 x rd ms hreg hks hf4 hnc hcls =>
      ⟨by
        letI : IndCtx RState := T.I
        obtain ⟨-, -, -, -, -, -, -, -, -, hcbc, -⟩ := id hcls
        exact ConLecheX86.F2.Prove.F11.Dgen.classRead_run_of_classes (σ := RState) hcbc,
       hwf3 s g fe1 p1 σ1 σ2 σ3 σ4 r1 hdr0 hdr1 C ctx holes cw rt2 rt3 x rd ms hreg hks hf4 hnc hcls⟩)
    (ConLecheX86.F2.Prove.F11.Drv.Pass.passIdxQ T FA nd a t)

theorem passWf3 (FA : FlagsView) (nd : Nat) (a : IArgs T PassA) (t : MachineData) :
    ConLecheX86.F2.Prove.F11.Drv.Pass.PassWf3 T FA nd a t := by
  intro _s _g _fe1 _p1 _σ1 _σ2 _σ3 _σ4 _r1 _hdr0 _hdr1 _C _ctx _holes _cw _rt2 _rt3 _x _rd _ms
    _hreg _hks hf4 _hnc _hcls
  obtain ⟨-, -, hnctx, -⟩ := id hf4
  obtain ⟨-, -, -, -, -, -, -, -, -, hwf⟩ := id hnctx
  exact hwf

theorem passSizeQ' (FA : FlagsView) (nd : Nat) (a : IArgs T PassA) (t : MachineData) :
    ConLecheX86.F2.Prove.F11.Drv.Pass.PassSizeQ T FA nd a t :=
  ConLecheX86.F2.Prove.F11.Drv.Pass.passSizeQ T FA nd a t (ConLecheX86.F2.Prove.F11.Drv.Pass.passWf3 T FA nd a t)

end ConLecheX86.F2.Prove.F11.Drv.Pass
