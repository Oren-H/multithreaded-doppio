import ConLecheX86.Prove.F11.DgenSpec
import ConLecheX86.Prove.F11.GenView
import ConLecheX86.Prove.F11.G4.P1Spec
import ConLecheX86.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.M4b.GenRec
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.P7Spec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P7
open_if_ns ConLecheX86.Prove.F11.G4.P7
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P7

open_if_ns ConLecheX86.F2.Prove.F11

/-! ## `ib_class_rule_check` -/

variable [XHost]

variable (T : TierI)

/-- **The contract of `ib_class_rule_check`**: M4b's `classRuleCheck mode fe pushed cvR n gen` at `T.I` (`fe` the
view of the call: the rule-less recursors pushed, M4b's `feR`). -/
def rcC (mode : ConLeche.CheckMode) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G4.P7.RcA) :=
  ibC T (ConLecheX86.Prove.F11.G4.P7.rcSig nd) (fun x fe => @classRuleCheckF2 RState T.I mode fe x.pushed x.cvR x.n x.gen)

/-- **LOCAL: `ib_mentions_any(rdi S + 8288, rsi 1, rdx e)`**: the names list is the H slot 24 (`BI_N_SORRY_AX`)
inside the state block (owned by `KCells`, so no `xcells`; `ibWC`'s `wargs` ties the name `n` to the image's H
area): M4b's `mentionsAnyConst [n] e` at `T.I`. -/
def mentionsAnyHIC (nd : Nat) : Contract (IArgs T NE) :=
  ibWC T { regs := fun σ x t => t.regs.rdi.toBitVec = t.regs.r14.toBitVec + 8288#64 ∧ t.regs.rsi.toBitVec.toNat = 1 ∧
            t.regs.rdx.toBitVec.toNat = x.e ∧ LiveE σ.store x.e,
           res := resB, need := nd } (fun _ => emp)
    (fun x _ => @mentionsAnyConst RState T.I [x.n] x.e)
    (fun a => a.a.n = (a.x.hs.getD 24 0#32).toNat)

/-! ## `ib_class_rules_of` -/

/-- **The contract of `ib_class_rules_of`**: M4b's `classRulesOk mode fe pushed g recCls cvGs cvR c xs` at `T.I`, the
pushed list the recursors' names, `xs` the class's constructors. -/
def rulesOfC (mode : ConLeche.CheckMode) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G4.P7.RoA) :=
  ibC T (ConLecheX86.Prove.F11.G4.P7.rulesOfSig nd) (fun x fe => @ConLecheX86.Model.Ind.classRulesOkMkF2 RState T.I mode fe (x.cvGs.map (·.name)) x.g x.q.rd.recCls x.cvGs
    x.cvR x.c (x.g.ctors.getD x.c []))

/-! ## `ib_class_rules_ok` -/

/-- **The contract of `ib_class_rules_ok`**: M4b's `classRecsRulesOk mode fe pushed g recCls cvGs cvGs recCls` at
`T.I` (the walked lists the whole lists), the pushed list the recursors' names. -/
def rulesOkC (mode : ConLeche.CheckMode) (nd : Nat) : Contract (IArgs T ConLecheX86.Prove.F11.G4.P7.RkA) :=
  ibC T (ConLecheX86.Prove.F11.G4.P7.rulesOkSig nd) (fun x fe => @classRecsRulesOkF2 RState T.I mode fe (x.cvGs.map (·.name)) x.g x.q.rd.recCls
    x.cvGs x.cvGs x.q.rd.recCls)

end ConLecheX86.F2.Prove.F11.G4.P7
