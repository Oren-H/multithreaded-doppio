import ConLecheX86.F2.Prove.F11.Drv.PassSizeQSupply
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR10
import ConLecheX86.Prove.F11.DgenMajors
import ConLecheX86.Prove.F11.DgenSize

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

def PassCtorQ (FA : FlagsView) (nd : Nat) (a : IArgs T PassA) (t : MachineData) : Prop :=
  ∀ (s : MachineData) (g : KS T) (fe1 : EnvV) (p1 : BlockShape) (σ1 σ2 σ3 σ4 : RState) (r1 : BitVec 64)
    (hdr0 hdr1 : List (BitVec 64)) (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64))
    (rt2 rt3 : BitVec 64) (x : G4.P4.CbA) (rd : ClassRead) (ms : List TargetMajor),
    RegC T FA nd a t s → ConLecheX86.F2.Prove.F11.Drv.Pass.KS.OK T a fe1 g → F4 T FA a fe1 p1 σ1 σ2 σ3 r1 hdr0 hdr1 C ctx holes rt2 rt3 →
    NctxP C ctx holes cw → ClsOK T a fe1 p1 σ3 σ4 r1 hdr1 ctx cw x rd ms →
    ∃ D₁, (∀ m ∈ p1.members, ∀ c ∈ m.ctors, c.2 ≤ D₁) ∧ (∀ M ∈ ms, ∀ c ∈ M.ctors, c.2 ≤ D₁) ∧
      3 * D₁ < 2 ^ 32

theorem passCtorSizeQ_of (FA : FlagsView) (nd : Nat) (a : IArgs T PassA) (t : MachineData)
    (h₀ : ConLecheX86.F2.Prove.F11.Drv.Pass.PassSlotsQ T FA nd a t) (h₁ : ConLecheX86.F2.Prove.F11.Drv.Pass.PassCtorQ T FA nd a t) : ConLecheX86.F2.Prove.F11.Drv.Pass.PassCtorSizeQ T FA nd a t := by
  intro s g fe1 p1 σ1 σ2 σ3 σ4 r1 hdr0 hdr1 C ctx holes cw rt2 rt3 x rd ms hreg hks hf4 hnc hcls
  obtain ⟨D₀, hs0, hs1⟩ :=
    h₀ s g fe1 p1 σ1 σ2 σ3 σ4 r1 hdr0 hdr1 C ctx holes cw rt2 rt3 x rd ms hreg hks hf4 hnc hcls
  obtain ⟨D₁, hm, hc, hd1⟩ :=
    h₁ s g fe1 p1 σ1 σ2 σ3 σ4 r1 hdr0 hdr1 C ctx holes cw rt2 rt3 x rd ms hreg hks hf4 hnc hcls
  exact ⟨fun m hmm c hcc => Dgen.size_of_depths2 hs0 (hm m hmm c hcc) hs1 hd1,
    fun M hMM c hcc => Dgen.size_of_depths2 hs0 (hc M hMM c hcc) hs1 hd1⟩

theorem passCtorQ_of_pointwise (FA : FlagsView) (nd : Nat) (a : IArgs T PassA) (t : MachineData)
    (h : ∀ (s : MachineData) (g : KS T) (fe1 : EnvV) (p1 : BlockShape) (σ1 σ2 σ3 σ4 : RState) (r1 : BitVec 64)
      (hdr0 hdr1 : List (BitVec 64)) (C : BitVec 64) (ctx : NestCtx) (holes : List Handle)
      (cw : List (BitVec 64)) (rt2 rt3 : BitVec 64) (x : G4.P4.CbA) (rd : ClassRead) (ms : List TargetMajor),
      RegC T FA nd a t s → ConLecheX86.F2.Prove.F11.Drv.Pass.KS.OK T a fe1 g → F4 T FA a fe1 p1 σ1 σ2 σ3 r1 hdr0 hdr1 C ctx holes rt2 rt3 →
      NctxP C ctx holes cw → ClsOK T a fe1 p1 σ3 σ4 r1 hdr1 ctx cw x rd ms →
      (∀ m ∈ p1.members, ∀ c ∈ m.ctors, 3 * c.2 < 2 ^ 32) ∧
        (∀ M ∈ ms, ∀ c ∈ M.ctors, 3 * c.2 < 2 ^ 32)) :
    ConLecheX86.F2.Prove.F11.Drv.Pass.PassCtorQ T FA nd a t := by
  intro s g fe1 p1 σ1 σ2 σ3 σ4 r1 hdr0 hdr1 C ctx holes cw rt2 rt3 x rd ms hreg hks hf4 hnc hcls
  obtain ⟨hm, hc⟩ :=
    h s g fe1 p1 σ1 σ2 σ3 σ4 r1 hdr0 hdr1 C ctx holes cw rt2 rt3 x rd ms hreg hks hf4 hnc hcls
  refine ⟨1431655765, ?_, ?_, by omega⟩
  · intro m hmm c hcc
    have := hm m hmm c hcc
    omega
  · intro M hMM c hcc
    have := hc M hMM c hcc
    omega

end ConLecheX86.F2.Prove.F11.Drv.Pass
