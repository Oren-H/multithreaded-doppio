import ConLecheX86.Prove.F11.DgenSpec
import ConLecheX86.Prove.F11.DgenLaws110
import ConLecheX86.Prove.F7.MajorC
import ConLecheX86.Prove.F7.ProjLit
import ConLecheX86.Prove.F7.KCallX
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F7.KOut
import ConLecheX86.Prove.F7.SlcLink
import ConLecheX86.Prove.F5.Spine
import X86WP.Heap.Field
import AsmRead
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.Prove.F11.G4T.MajorOfOutModel

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11

section Own

variable [XHost] (T : TierI)

/-- `FireArgs` with the u32 chunks the class's `ds` list lies in. A strict extension: `.toFireArgs` is the old
argument and `R`, `M`, `m`, `rP` keep their names. -/
structure FireArgs32 extends FireArgs where
  R32 : Dgen.RO32

/-- `RecsArgs` with the u32 chunks the classes' `ds` lists lie in. A strict extension, so `.toRecsArgs` is the old argument at one call site. -/
structure RecsArgs32 extends RecsArgs where
  R32 : Dgen.RO32

def fireFR32 (st : Store) (R : RO) (R32 : Dgen.RO32) (m : BitVec 64) (M : TargetMajor) (_rP : Nat) : Prop :=
  ∃ tm, InRO R m tm ∧ TmOK M tm ∧ Dgen.U32In R32 (tmDs tm) M.ds ∧
    (st.decodeLs M.lvls).isSome ∧ ∀ d ∈ M.ds, LiveE st d

/-- `NestedArgs` with the u32 chunks its class's `ds` list lies in. The predicate travels
`recs → nested → fire`: `recsCheckIC`'s `regs` asks `FR` at each OE entry's TMAJ, the callee hypothesis of
`StreamRecsCheck.ib_stream_recs_check_meets` is `(nestedOkIC T FR nn).Meets`, and `NestedArgs.regs` asks `FR` in
ITS precondition in turn. So the middle contract needs the slot as well, or `R32` never reaches the leaf that
reads the u32 cells. -/
structure NestedArgs32 extends NestedArgs where
  R32 : Dgen.RO32

/-- The register form of `ib_stream_nested_ok` at the u32 chunks: `NestedArgs.regs`' own text with `FR` taken at
this argument's `R32`. -/
def NestedArgs32.regs (FR32 : Store → RO → Dgen.RO32 → BitVec 64 → TargetMajor → Nat → Prop)
    (σ : RState) (x : NestedArgs32) (t : MachineData) : Prop :=
  NestedArgs.regs (fun st R m M rP => FR32 st R x.R32 m M rP) σ x.toNestedArgs t

def RecsArgs32.regs (FR32 : Store → RO → Dgen.RO32 → BitVec 64 → TargetMajor → Nat → Prop)
    (σ : RState) (x : RecsArgs32) (t : MachineData) : Prop :=
  RecsArgs.regs (fun st R m M rP => FR32 st R x.R32 m M rP) σ x.toRecsArgs t

end Own

end ConLecheX86.Prove.F11
