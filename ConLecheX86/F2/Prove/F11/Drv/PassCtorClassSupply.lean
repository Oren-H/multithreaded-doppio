import ConLecheX86.F2.Prove.F11.Drv.CheckBlockPassSizeQ
import ConLecheX86.F2.Prove.F11.Drv.PassCtorClassBound
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR10
import ConLecheX86.Prove.F11.DgenMajors
import ConLecheX86.Prove.F11.DgenSize
import ConLecheX86.Prove.F11.Drv.PassCtorClassBound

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

/-! ## The route a region takes: both halves as premises -/

theorem passCtorQ_of_guarded (FA : FlagsView) (nd : Nat) (a : IArgs T PassA) (t : MachineData)
    (hmem : ∀ (s : MachineData) (g : KS T) (fe1 : EnvV) (p1 : BlockShape) (σ1 σ2 σ3 σ4 : RState)
      (r1 : BitVec 64) (hdr0 hdr1 : List (BitVec 64)) (C : BitVec 64) (ctx : NestCtx) (holes : List Handle)
      (cw : List (BitVec 64)) (rt2 rt3 : BitVec 64) (x : G4.P4.CbA) (rd : ClassRead) (ms : List TargetMajor),
      RegC T FA nd a t s → ConLecheX86.F2.Prove.F11.Drv.Pass.KS.OK T a fe1 g → F4 T FA a fe1 p1 σ1 σ2 σ3 r1 hdr0 hdr1 C ctx holes rt2 rt3 →
      NctxP C ctx holes cw → ClsOK T a fe1 p1 σ3 σ4 r1 hdr1 ctx cw x rd ms →
      ∀ m ∈ p1.members, ∀ c ∈ m.ctors, 3 * c.2 < 2 ^ 32)
    (hg : ∀ (s : MachineData) (g : KS T) (fe1 : EnvV) (p1 : BlockShape) (σ1 σ2 σ3 σ4 : RState)
      (r1 : BitVec 64) (hdr0 hdr1 : List (BitVec 64)) (C : BitVec 64) (ctx : NestCtx) (holes : List Handle)
      (cw : List (BitVec 64)) (rt2 rt3 : BitVec 64) (x : G4.P4.CbA) (rd : ClassRead) (ms : List TargetMajor),
      RegC T FA nd a t s → ConLecheX86.F2.Prove.F11.Drv.Pass.KS.OK T a fe1 g → F4 T FA a fe1 p1 σ1 σ2 σ3 r1 hdr0 hdr1 C ctx holes rt2 rt3 →
      NctxP C ctx holes cw → ClsOK T a fe1 p1 σ3 σ4 r1 hdr1 ctx cw x rd ms →
      ∀ M ∈ ms, M.member = none → ∀ c ∈ M.ctors, 3 * c.2 < 2 ^ 32) :
    ConLecheX86.F2.Prove.F11.Drv.Pass.PassCtorQ T FA nd a t := by
  refine ConLecheX86.F2.Prove.F11.Drv.Pass.passCtorQ_of_pointwise T FA nd a t ?_
  intro s g fe1 p1 σ1 σ2 σ3 σ4 r1 hdr0 hdr1 C ctx holes cw rt2 rt3 x rd ms hreg hks hf4 hnc hcl
  have hm := hmem s g fe1 p1 σ1 σ2 σ3 σ4 r1 hdr0 hdr1 C ctx holes cw rt2 rt3 x rd ms hreg hks hf4 hnc hcl
  have hgm := hg s g fe1 p1 σ1 σ2 σ3 σ4 r1 hdr0 hdr1 C ctx holes cw rt2 rt3 x rd ms hreg hks hf4 hnc hcl
  obtain ⟨-, -, -, -, -, -, -, -, -, hrun, -⟩ := id hcl
  exact ⟨hm, @ConLecheX86.F2.Prove.F11.Drv.ClsCtor.clsCtorPointwise_of_guarded RState T.I _ _ _ _ _ _ _ _ hrun hm hgm⟩

/-- **`PassCtorSizeQ` — region 10's second argument — from the slot half, the member conjunct and the
contract's guarded class conjunct.** With this, `r10`'s remaining argument is one application and three
readings off the region's own facts. -/
theorem passCtorSizeQ_of_guarded (FA : FlagsView) (nd : Nat) (a : IArgs T PassA) (t : MachineData)
    (hslots : ConLecheX86.F2.Prove.F11.Drv.Pass.PassSlotsQ T FA nd a t)
    (hmem : ∀ (s : MachineData) (g : KS T) (fe1 : EnvV) (p1 : BlockShape) (σ1 σ2 σ3 σ4 : RState)
      (r1 : BitVec 64) (hdr0 hdr1 : List (BitVec 64)) (C : BitVec 64) (ctx : NestCtx) (holes : List Handle)
      (cw : List (BitVec 64)) (rt2 rt3 : BitVec 64) (x : G4.P4.CbA) (rd : ClassRead) (ms : List TargetMajor),
      RegC T FA nd a t s → ConLecheX86.F2.Prove.F11.Drv.Pass.KS.OK T a fe1 g → F4 T FA a fe1 p1 σ1 σ2 σ3 r1 hdr0 hdr1 C ctx holes rt2 rt3 →
      NctxP C ctx holes cw → ClsOK T a fe1 p1 σ3 σ4 r1 hdr1 ctx cw x rd ms →
      ∀ m ∈ p1.members, ∀ c ∈ m.ctors, 3 * c.2 < 2 ^ 32)
    (hg : ∀ (s : MachineData) (g : KS T) (fe1 : EnvV) (p1 : BlockShape) (σ1 σ2 σ3 σ4 : RState)
      (r1 : BitVec 64) (hdr0 hdr1 : List (BitVec 64)) (C : BitVec 64) (ctx : NestCtx) (holes : List Handle)
      (cw : List (BitVec 64)) (rt2 rt3 : BitVec 64) (x : G4.P4.CbA) (rd : ClassRead) (ms : List TargetMajor),
      RegC T FA nd a t s → ConLecheX86.F2.Prove.F11.Drv.Pass.KS.OK T a fe1 g → F4 T FA a fe1 p1 σ1 σ2 σ3 r1 hdr0 hdr1 C ctx holes rt2 rt3 →
      NctxP C ctx holes cw → ClsOK T a fe1 p1 σ3 σ4 r1 hdr1 ctx cw x rd ms →
      ∀ M ∈ ms, M.member = none → ∀ c ∈ M.ctors, 3 * c.2 < 2 ^ 32) :
    ConLecheX86.F2.Prove.F11.Drv.Pass.PassCtorSizeQ T FA nd a t :=
  ConLecheX86.F2.Prove.F11.Drv.Pass.passCtorSizeQ_of T FA nd a t hslots (ConLecheX86.F2.Prove.F11.Drv.Pass.passCtorQ_of_guarded T FA nd a t hmem hg)

end ConLecheX86.F2.Prove.F11.Drv.Pass
