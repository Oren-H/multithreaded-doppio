import ConLecheX86.F2.Prove.F11.Drv.PassCtorClassSupply
import ConLecheX86.F2.Prove.F11.Drv.PassSlotsQSupply
import ConLecheX86.F2.Prove.F11.DgenClassRun
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR10
import ConLecheX86.Prove.F11.DgenMajors
import ConLecheX86.Prove.F11.DgenSize
import ConLecheX86.Prove.F11.Drv.PassCtorClassBound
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

def PassCtorB (FA : FlagsView) (nd : Nat) (a : IArgs T PassA) (t : MachineData) : Prop :=
  ∀ (s : MachineData) (g : KS T) (fe1 : EnvV) (p1 : BlockShape) (σ1 σ2 σ3 σ4 : RState) (r1 : BitVec 64)
    (hdr0 hdr1 : List (BitVec 64)) (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64))
    (rt2 rt3 : BitVec 64) (x : G4.P4.CbA) (rd : ClassRead) (ms : List TargetMajor),
    RegC T FA nd a t s → ConLecheX86.F2.Prove.F11.Drv.Pass.KS.OK T a fe1 g →
    F4 T FA a fe1 p1 σ1 σ2 σ3 r1 hdr0 hdr1 C ctx holes rt2 rt3 →
    NctxP C ctx holes cw → ClsOK T a fe1 p1 σ3 σ4 r1 hdr1 ctx cw x rd ms →
    ∀ m ∈ p1.members, ∀ c ∈ m.ctors, 3 * c.2 < 2 ^ 32

theorem passSlotsQ_closed (FA : FlagsView) (nd : Nat) (a : IArgs T PassA) (t : MachineData) :
    ConLecheX86.F2.Prove.F11.Drv.Pass.PassSlotsQ T FA nd a t :=
  ConLecheX86.F2.Prove.F11.Drv.Pass.passSlotsQ_of T FA nd a t
    fun s g fe1 p1 σ1 σ2 σ3 σ4 r1 hdr0 hdr1 C ctx holes cw rt2 rt3 x rd ms hreg hks hf4 hnc hcls => by
    letI : IndCtx RState := T.I
    refine ⟨?_, ?_⟩
    · obtain ⟨-, -, -, -, -, -, -, -, -, hcbc, -⟩ := id hcls
      exact ConLecheX86.F2.Prove.F11.Dgen.classRead_run_of_classes (σ := RState) hcbc
    · obtain ⟨-, -, hnctx, -⟩ := id hf4
      obtain ⟨-, -, -, -, -, -, -, -, -, hwf⟩ := id hnctx
      exact hwf

/-- **The classes' guard, read off `ClsOK`'s last per-class conjunct.** -/
theorem clsGuard_of_clsOK (FA : FlagsView) (nd : Nat) (a : IArgs T PassA) (t : MachineData) :
    ∀ (s : MachineData) (g : KS T) (fe1 : EnvV) (p1 : BlockShape) (σ1 σ2 σ3 σ4 : RState)
      (r1 : BitVec 64) (hdr0 hdr1 : List (BitVec 64)) (C : BitVec 64) (ctx : NestCtx) (holes : List Handle)
      (cw : List (BitVec 64)) (rt2 rt3 : BitVec 64) (x : G4.P4.CbA) (rd : ClassRead) (ms : List TargetMajor),
      RegC T FA nd a t s → ConLecheX86.F2.Prove.F11.Drv.Pass.KS.OK T a fe1 g →
      F4 T FA a fe1 p1 σ1 σ2 σ3 r1 hdr0 hdr1 C ctx holes rt2 rt3 →
      NctxP C ctx holes cw → ClsOK T a fe1 p1 σ3 σ4 r1 hdr1 ctx cw x rd ms →
      ∀ M ∈ ms, M.member = none → ∀ c ∈ M.ctors, 3 * c.2 < 2 ^ 32 := by
  intro s g fe1 p1 σ1 σ2 σ3 σ4 r1 hdr0 hdr1 C ctx holes cw rt2 rt3 x rd ms hreg hks hf4 hnc hcls
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hres⟩ := id hcls
  intro M hM
  exact (hres M hM).2.2.2.2

theorem passCtorSizeQ (FA : FlagsView) (nd : Nat) (a : IArgs T PassA) (t : MachineData)
    (hmem : ConLecheX86.F2.Prove.F11.Drv.Pass.PassCtorB T FA nd a t) :
    ConLecheX86.F2.Prove.F11.Drv.Pass.PassCtorSizeQ T FA nd a t :=
  ConLecheX86.F2.Prove.F11.Drv.Pass.passCtorSizeQ_of_guarded T FA nd a t
    (ConLecheX86.F2.Prove.F11.Drv.Pass.passSlotsQ_closed T FA nd a t)
    (fun s g fe1 p1 σ1 σ2 σ3 σ4 r1 hdr0 hdr1 C ctx holes cw rt2 rt3 x rd ms hreg hks hf4 hnc hcls =>
      hmem s g fe1 p1 σ1 σ2 σ3 σ4 r1 hdr0 hdr1 C ctx holes cw rt2 rt3 x rd ms hreg hks hf4 hnc hcls)
    (ConLecheX86.F2.Prove.F11.Drv.Pass.clsGuard_of_clsOK T FA nd a t)

/-- **The members' bound, read off `F4`'s last conjunct** (`CtorFieldsB p1`). -/
theorem passCtorB_holds (FA : FlagsView) (nd : Nat) (a : IArgs T PassA) (t : MachineData) :
    ConLecheX86.F2.Prove.F11.Drv.Pass.PassCtorB T FA nd a t := by
  intro s g fe1 p1 σ1 σ2 σ3 σ4 r1 hdr0 hdr1 C ctx holes cw rt2 rt3 x rd ms hreg hks hf4 hnc hcls
  exact hf4.2.2.2.2

theorem passCtorSizeQ' (FA : FlagsView) (nd : Nat) (a : IArgs T PassA) (t : MachineData) :
    ConLecheX86.F2.Prove.F11.Drv.Pass.PassCtorSizeQ T FA nd a t :=
  ConLecheX86.F2.Prove.F11.Drv.Pass.passCtorSizeQ T FA nd a t
    (ConLecheX86.F2.Prove.F11.Drv.Pass.passCtorB_holds T FA nd a t)

end ConLecheX86.F2.Prove.F11.Drv.Pass
