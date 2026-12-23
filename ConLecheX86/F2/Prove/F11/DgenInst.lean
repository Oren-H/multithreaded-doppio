import ConLecheX86.F2.Prove.F11.DgenCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Dgen
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen

open_if_ns ConLecheX86.F2.Prove.F11

/-- **The three words of `GA`** are words of `GenIn`'s records: `membA` the SHAPE's `SH_MEMBERS`, `slotsA` and
`msA` RD's `RD_SLOTS` and `RD_MS` (with the RD's facts of `GRd` at these words). -/
def GAW (x : GA) : Prop :=
  (∃ hdr mw cw rw, GShape x.R x.b x.pa x.p x.lv x.block hdr mw cw rw ∧ x.membA = shMembers hdr) ∧
    ∃ rw, InRO x.R x.wR rw ∧ rw.length = 4 ∧ (lo32 rw 0).toNat = x.rd.slots.length ∧
      (hi32 rw 0).toNat = x.ms.length ∧ GSlots x.R x.R32 (rw.getD 1 0#64) x.rd.slots ∧
      U32In x.R32 (rw.getD 2 0#64) x.rd.recCls ∧ GMs x.R x.R32 x.b x.E (rw.getD 3 0#64) x.ms ∧
      x.slotsA = rw.getD 1 0#64 ∧ x.msA = rw.getD 3 0#64

/-- The ghost `GA` of a `GenA` and the three words. -/
def liftA (x : GenA) (membA msA slotsA : BitVec 64) : GA := ⟨x, membA, msA, slotsA⟩

/-- **`GenIn` gives the three words.** -/
theorem gaw_of (x : GenA) (h : GenIn x) : ∃ membA msA slotsA : BitVec 64, GAW (liftA x membA msA slotsA) := by
  obtain ⟨⟨hdr, mw, cw, rw, hS⟩, hR, -⟩ := h
  obtain ⟨rdw, h1, h2, h3, h4, h5, h6, h7⟩ := hR
  exact ⟨shMembers hdr, rdw.getD 3 0#64, rdw.getD 1 0#64, ⟨hdr, mw, cw, rw, hS, rfl⟩,
    rdw, h1, h2, h3, h4, h5, h6, h7, rfl, rfl⟩

variable [XHost]

/-- **`genRecC`'s signature on `GA`**: `genSig nd` at the `GenA` part; `regs` with `GAW`. -/
def gaSig (nd : Nat) : ISig GA Ans where
  regs σ x t := (genSig nd).regs σ x.toGenA t ∧ GAW x
  res := (genSig nd).res
  xcells x := (genSig nd).xcells x.toGenA
  xacc x := (genSig nd).xacc x.toGenA
  out x := (genSig nd).out x.toGenA
  view x := (genSig nd).view x.toGenA
  need := (genSig nd).need

variable (T : TierI)

/-- **The cuts' `Ph` at `genRecC`**: the signature `gaSig nd`, the records made `made`. -/
def P0 (nd : Nat) (made : K → IArgs T GA → G T → SepProp) : Ph T := ⟨gaSig nd, made⟩

/-- The arguments of `genRecC` at `GA`. -/
def liftI (y : IArgs T GenA) (membA msA slotsA : BitVec 64) : IArgs T GA :=
  { y with a := liftA y.a membA msA slotsA }

/-- What the regions may assume of the arguments: the contract's arguments and access facts at the entry. -/
def EntOK (P : Ph T) (a : IArgs T GA) : Prop := ∃ s0 : MachineData, (C T P).args a s0 ∧ (C T P).acc a s0

end ConLecheX86.F2.Prove.F11.Dgen
