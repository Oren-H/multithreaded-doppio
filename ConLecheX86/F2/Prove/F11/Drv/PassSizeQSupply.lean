import ConLecheX86.F2.Prove.F11.Drv.CheckBlockPassR10
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR10
import ConLecheX86.Prove.F11.DgenMajors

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

/-- **`PassSizeQ`'s first half**: the pre-pass's slot layout has room.  `classReadF2` opens `nP` binders of the
FIRST recursor's type and `classReadSlotsF2` reads at most `rc0.rP - nP` more, one per binder
(`Dgen.classRead_slots_le`); the depth `D₀` that bounds the sum is that type's forall spine, which is below
`2 ^ 32 / 3` in a well-formed store.  `PassCtorSizeQ` asks for the same half. -/
def PassSlotsQ (FA : FlagsView) (nd : Nat) (a : IArgs T PassA) (t : MachineData) : Prop :=
  ∀ (s : MachineData) (g : KS T) (fe1 : EnvV) (p1 : BlockShape) (σ1 σ2 σ3 σ4 : RState) (r1 : BitVec 64)
    (hdr0 hdr1 : List (BitVec 64)) (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64))
    (rt2 rt3 : BitVec 64) (x : G4.P4.CbA) (rd : ClassRead) (ms : List TargetMajor),
    RegC T FA nd a t s → ConLecheX86.F2.Prove.F11.Drv.Pass.KS.OK T a fe1 g → F4 T FA a fe1 p1 σ1 σ2 σ3 r1 hdr0 hdr1 C ctx holes rt2 rt3 →
    NctxP C ctx holes cw → ClsOK T a fe1 p1 σ3 σ4 r1 hdr1 ctx cw x rd ms →
    ∃ D₀, p1.nP + rd.slots.length ≤ D₀ ∧ 3 * D₀ < 2 ^ 32

/-- **`PassSizeQ`'s second half**: every class's index count has room (`ClsOK`'s per-class room conjunct). -/
def PassIdxQ (FA : FlagsView) (nd : Nat) (a : IArgs T PassA) (t : MachineData) : Prop :=
  ∀ (s : MachineData) (g : KS T) (fe1 : EnvV) (p1 : BlockShape) (σ1 σ2 σ3 σ4 : RState) (r1 : BitVec 64)
    (hdr0 hdr1 : List (BitVec 64)) (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) (cw : List (BitVec 64))
    (rt2 rt3 : BitVec 64) (x : G4.P4.CbA) (rd : ClassRead) (ms : List TargetMajor),
    RegC T FA nd a t s → ConLecheX86.F2.Prove.F11.Drv.Pass.KS.OK T a fe1 g → F4 T FA a fe1 p1 σ1 σ2 σ3 r1 hdr0 hdr1 C ctx holes rt2 rt3 →
    NctxP C ctx holes cw → ClsOK T a fe1 p1 σ3 σ4 r1 hdr1 ctx cw x rd ms →
    ∀ M ∈ ms, ∃ D₁, M.nIdx ≤ D₁ ∧ 3 * D₁ < 2 ^ 32

theorem passSizeQ_of (FA : FlagsView) (nd : Nat) (a : IArgs T PassA) (t : MachineData)
    (h₀ : ConLecheX86.F2.Prove.F11.Drv.Pass.PassSlotsQ T FA nd a t)
    (h₁ : ConLecheX86.F2.Prove.F11.Drv.Pass.PassIdxQ T FA nd a t) :
    ConLecheX86.F2.Prove.F11.Drv.Pass.PassSizeQ T FA nd a t := by
  intro s g fe1 p1 σ1 σ2 σ3 σ4 r1 hdr0 hdr1 C ctx holes cw rt2 rt3 x rd ms hreg hks hf4 hnc hcls c hc M hM
  obtain ⟨D₀, hs0, hs1⟩ :=
    h₀ s g fe1 p1 σ1 σ2 σ3 σ4 r1 hdr0 hdr1 C ctx holes cw rt2 rt3 x rd ms hreg hks hf4 hnc hcls
  obtain ⟨D₁, hi0, hi1⟩ :=
    Dgen.genIn_h1_of_majors
      (h₁ s g fe1 p1 σ1 σ2 σ3 σ4 r1 hdr0 hdr1 C ctx holes cw rt2 rt3 x rd ms hreg hks hf4 hnc hcls)
      c hc M hM
  exact Dgen.size_of_depths hs0 hi0 hs1 hi1

end ConLecheX86.F2.Prove.F11.Drv.Pass
