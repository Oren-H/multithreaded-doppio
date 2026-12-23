import ConLecheX86.F2.Prove.F11.DgenInst
import ConLecheX86.F2.Prove.F11.DgenRMcCc
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.DgenMadeR
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Code.IbGenRecCheck
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenCtorsLink
import ConLecheX86.F2.Prove.F11.DgenCuts
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchLvls
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorNfs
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

open ConLecheX86.Prove.F11.G4T
open_if_ns ConLecheX86.Prove.F11.G4T.ClassesCtors
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4T ConLecheX86.F2.Prove.F11.G4T.ClassesCtors
open_if_ns ConLecheX86.Prove.F11.G4.P3
open_if_ns ConLecheX86.F2.Prove.F11.G4.P3

variable (T : TierI) [XHost]

/-- Slot `i` of the ghost's frame words. -/
abbrev slotW (g : G T) (i : Nat) : BitVec 64 := g.w.getD i 0#64

/-- The formers' types. -/
abbrev ftsM (a : IArgs T GA) : List Handle := a.a.p.formers.map (·.type)

/-- The end of MS' and its NFS words: `ib_classes_nfs`' room `[slot 5, msEnd)` (`64 |ms|` bytes of TMAJ records,
then `8 |tbl|` bytes per class). -/
def msEnd (a : IArgs T GA) (g : G T) : Nat :=
  (slotW T g 5).toNat + 64 * nCls T a + 8 * a.a.tbl.length * nCls T a

/-- **The entry's bytes and formerTys** with its first `n` u32 cells filled (`vs`: the first `n` formers' types),
the rest of its block up to `hi`. -/
def ftPart (a : IArgs T GA) (g : G T) (n : Nat) (hi : BitVec 64) : SepProp :=
  ∃∗ vs : List (BitVec 32),
    ⌜vs.length = n ∧ vs.map BitVec.toNat = (ftsM T a).take n ∧ n ≤ kM T a ∧
      a.rt.toNat ≤ (slotW T g 4).toNat ∧ (slotW T g 4).toNat + 4 * kM T a ≤ hi.toNat ∧
      WrOK (slotW T g 4) (4 * kM T a)⌝ ∗
    memRegion a.rt ((slotW T g 4).toNat - a.rt.toNat) ∗ X86WP.Heap.pointsToWords32 (slotW T g 4) vs ∗
    memRegion (slotW T g 4 + BitVec.ofNat 64 (4 * n)) (hi.toNat - ((slotW T g 4).toNat + 4 * n))

def MsLink (a : IArgs T GA) (ms2 : List TargetMajor) (msw : List (List (BitVec 64))) : Prop :=
  msw.length = nCls T a ∧ ∀ c (_hc : c < nCls T a),
    InRO a.a.R (a.a.msA + BitVec.ofNat 64 (64 * c)) (msw.getD c []) ∧ (msw.getD c []).length = tmWords ∧
    ∀ (h2 : c < ms2.length), U32In a.a.R32 (tmDs (msw.getD c [])) ms2[c].ds ∧
      U32In a.a.R32 (tmPfvs (msw.getD c [])) ms2[c].pfvs ∧
      ∃ cw, InRO a.a.R (tmCtors (msw.getD c [])) cw ∧ CsRep ms2[c].ctors cw

def msPart (a : IArgs T GA) (g : G T) : SepProp :=
  ⌜msEnd T a g < 2 ^ 64 ∧ WrOK (slotW T g 5) (msEnd T a g - (slotW T g 5).toNat) ∧
    ∀ M ∈ g.ms2, M.nfs.length ≤ a.a.tbl.length⌝ ∗
    ∃∗ msw : List (List (BitVec 64)), ⌜MsLink T a g.ms2 msw⌝ ∗
      msMadeR a.a.as a.a.tbl (slotW T g 5) (slotW T g 5 + BitVec.ofNat 64 (64 * nCls T a)) a.a.tbl.length g.ms2 msw

def ctRest (a : IArgs T GA) (g : G T) (hi : BitVec 64) (as : List (BitVec 64)) : SepProp :=
  ∃∗ rs : List (BitVec 64 × List (BitVec 64)), ∃∗ J : SepProp,
    ⌜msEnd T a g ≤ hi.toNat ∧
      WrOK (BitVec.ofNat 64 (msEnd T a g)) (hi.toNat - (BitVec.ofNat 64 (msEnd T a g)).toNat) ∧
      CtorsAt rs g.ctors (slotW T g 6) ∧ (slotW T g 6, as) ∈ rs ∧
      (((slotW T g 6) ↦₆₄* as) ∗ ConLecheX86.F2.Prove.F11.Dgen.RMcCc.cctlNs as g.ctors ∗ J ⊢
        RoomRecs (BitVec.ofNat 64 (msEnd T a g)) hi rs)⌝ ∗ J

/-- **The CTORS array and the CCTLs' count words split off**, beside `Q as`. -/
def ccMade (_a : IArgs T GA) (g : G T) (Q : List (BitVec 64) → SepProp) : SepProp :=
  ∃∗ as : List (BitVec 64),
    ⌜as.length = g.ctors.length ∧ RdOK (slotW T g 6) (8 * as.length) ∧ ∀ c ∈ as, RdOK c 8⌝ ∗
      ((slotW T g 6) ↦₆₄* as) ∗ ConLecheX86.F2.Prove.F11.Dgen.RMcCc.cctlNs as g.ctors ∗ Q as

/-- What the two calls of `ft`'s exit made, `ib_classes_ctors`' room ending at `hi`: formerTys complete (up to
MS'), MS', the CTORS records' rest. -/
def callsPart (a : IArgs T GA) (g : G T) (hi : BitVec 64) (as : List (BitVec 64)) : SepProp :=
  ftPart T a g (kM T a) (slotW T g 5) ∗ msPart T a g ∗ ctRest T a g hi as

/-- **formerTysC** at slot 7 with its first `n` u32 cells filled (`us`: the former types `g.ftc`), the rest of its
block (`round8 (4 nCls)` bytes), then the bytes the calls of `ib_class_former_ty` took, up to the top. -/
def fcPart (a : IArgs T GA) (g : G T) (n : Nat) : SepProp :=
  ∃∗ us : List (BitVec 32),
    ⌜us.length = n ∧ g.ftc.length = n ∧ us.map BitVec.toNat = g.ftc ∧ n ≤ nCls T a ∧
      (slotW T g 7).toNat + round8 (4 * nCls T a) ≤ g.rt.toNat ∧ WrOK (slotW T g 7) (4 * nCls T a)⌝ ∗
    X86WP.Heap.pointsToWords32 (slotW T g 7) us ∗
    memRegion (slotW T g 7 + BitVec.ofNat 64 (4 * n)) (round8 (4 * nCls T a) - 4 * n) ∗
    memRegion (slotW T g 7 + BitVec.ofNat 64 (round8 (4 * nCls T a)))
      (g.rt.toNat - ((slotW T g 7).toNat + round8 (4 * nCls T a)))

/-- **The records made at the cut of each stage** (the concrete `Ph.made`). -/
def madeC : K → IArgs T GA → G T → SepProp
  | .any, a, g => memRegion a.rt (g.rt.toNat - a.rt.toNat)
  | .guard, a, g => memRegion a.rt (g.rt.toNat - a.rt.toNat)
  | .formers, a, g => memRegion a.rt (g.rt.toNat - a.rt.toNat)
  | .ft, a, g => ftPart T a g g.j g.rt
  | .mc, a, g => ccMade T a g (callsPart T a g g.rt)
  | .cc, a, g => ccMade T a g (callsPart T a g g.rt)
  | .fc, a, g => ccMade T a g (callsPart T a g (slotW T g 7)) ∗ fcPart T a g g.j
  | .ed, a, g => ccMade T a g (callsPart T a g (slotW T g 7)) ∗ fcPart T a g (nCls T a)

/-- **The instantiation**: `genSig nd` at the `GenA` part (`gaSig`), the records made `madeC`. -/
def P0C (nd : Nat) : Ph T := P0 T nd (madeC T)

/-! ## The forms the regions' laws read (by `rfl`) -/

theorem madeC_formers (nd : Nat) (a : IArgs T GA) (g : G T) :
    (P0C T nd).made .formers a g = memRegion a.rt (g.rt.toNat - a.rt.toNat) := rfl
theorem madeC_ft (nd : Nat) (a : IArgs T GA) (g : G T) :
    (P0C T nd).made .ft a g = ftPart T a g g.j g.rt := rfl
theorem madeC_cc (nd : Nat) (a : IArgs T GA) (g : G T) :
    (P0C T nd).made .cc a g = ∃∗ as : List (BitVec 64),
      ⌜as.length = g.ctors.length ∧ RdOK (g.w.getD 6 0#64) (8 * as.length) ∧ ∀ c ∈ as, RdOK c 8⌝ ∗
        ((g.w.getD 6 0#64) ↦₆₄* as) ∗ ConLecheX86.F2.Prove.F11.Dgen.RMcCc.cctlNs as g.ctors ∗ callsPart T a g g.rt as := rfl

end ConLecheX86.F2.Prove.F11.Dgen
