import ConLecheX86.Prove.F11.G2.Forms
import ConLecheX86.Prove.F11.Tbl.BtTabLive
import ConLecheX86.Prove.F11.Blk.ReadBlockLps
import ConLecheX86.M4b.BlockShape

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7
  ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Blk.IndInstPremises

/-- **A constant entry of the view**, independent of the store: one of the overlay's, or one of the table's. -/
def ViewEntry (fe : EnvV) (ci : CInfoH) : Prop := ci ∈ fe.ovl ∨ ∃ k : Nat, fe.base.consts[k]? = some ci

/-- **Where a rule's constructor handle comes from** (`streamRulesShape`'s answer through `targetMajorOf`'s two
branches): a member's constructor, or the name of a constructor entry of the view `fe` (an outside inductive's,
through `nestContainer`; stated without the store, since the lookup there runs at a store of the middle of the
check). -/
def RuleCtorSrc (fe : EnvV) (p : BlockShape) : Prop :=
  ∀ rc ∈ p.recs, ∀ rl ∈ rc.rules,
    (∃ ms ∈ p.members, ∃ c ∈ ms.ctors, rl.ctor = c.1.name) ∨
      (∃ cv nPc nF T, ViewEntry fe (.ctorInfo cv nPc nF T) ∧ rl.ctor = cv.name)

end ConLecheX86.Prove.F11.Blk.IndInstPremises
