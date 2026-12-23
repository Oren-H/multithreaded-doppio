import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.Prove.F11.StreamRec
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.Prove.F11.Drv.Shape
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.M1.LinkBase
import ConLecheX86.Prove.F11.DgenSpec
import ConLecheX86.Prove.F11.Drv.ROCoh
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv

variable [XHost]

def ShapeRd (R : RO) (b : Blk) (a : BitVec 64) (p : BlockShape) : Prop :=
  ∃ hdr mw cw, Drv.ShapeIn R a p hdr mw cw ∧ G2.ShapeHdr R b p hdr ∧
    (∃ rs, InRO R (shRecs hdr) rs ∧ RsTgt p rs) ∧
    p.noRules = ((lo32 hdr 3).getLsbD 2 && !(lo32 hdr 3).getLsbD 0) ∧
    ∀ j (hj : j < p.recs.length), ∃ e, InRO R (shRecs hdr + BitVec.ofNat 64 (48 * j)) e ∧ e.length = rsWords ∧
      RsNRules p.recs[j] e ∧ RsIsK p.recs[j] e

/-- **What the pass needs of the entry SHAPE**: the readers' view and
every recursor live, and `FA` (`PassPS`). -/
def PassPS0 : PassShape := fun st R b pa p => ShapeRd R b pa p ∧ ∀ rc ∈ p.recs, RcLive st rc

def PassNames (st : Store) (p : BlockShape) : Prop :=
  (∀ rc ∈ p.recs, G2.CVLiveN st rc.cvR ∧ ∀ r ∈ rc.rules, Leaf.LiveNm st r.ctor) ∧ Leaf.LiveNm st p.elim

def PassPSG : PassShapeB := fun st R b block pa p =>
  PassPS0 st R b pa p ∧
    (∃ lv hdr mw cw rw, Dgen.GShape R b pa p lv block hdr mw cw rw ∧ G4T.ParamLvlsAt st p.lps lv) ∧
    PassNames st p

def ShNIdxRoom (p : BlockShape) : Prop := ∀ ms ∈ p.members, ∃ D, ms.nIdx ≤ D ∧ 3 * D < 2 ^ 32

def ShKRoom (p : BlockShape) : Prop := p.members.length < 2 ^ 16

def PassPS (FA : FlagsView) : PassShapeB := fun st R b block pa p =>
  PassPSG st R b block pa p ∧ FA R pa p ∧ ShNIdxRoom p ∧ ShKRoom p

/-! ## Store monotonicity -/

end ConLecheX86.F2.Prove.F11.Drv
