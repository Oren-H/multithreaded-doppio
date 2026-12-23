import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.Prove.F11.G4.P6RO
import ConLecheX86.Prove.F11.G4.P1Lists
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.Prove.F9.Halves
import ConLecheX86.Prove.Store.StoreLemmas
import X86WP.Heap.Lend
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.FSpec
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
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.P7RoLemmas

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P7.RulesOf
open_if_ns ConLecheX86.Prove.F11.G4.P7.RulesOf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P7 ConLecheX86.Prove.F11.G4.P7.RulesOf

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P7
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)
open ConLecheX86.Prove.F9.Pin (halves halves_cons halves_length unpack64_split)
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO RdFits)

/-! ## Words as u32 halves, read-only -/

/-! ## A counted level list lent out of the chunks -/

/-! ## The G's eight words as single cells; copies of the G's parts -/

/-! ## A CCT lent out of its CCTL -/

/-! ## The model, one constructor at a time -/

/-- **The constructors done after `j`**: every run of `classRulesOk` on the rest from `σj` with answer `r` is a run
on all from `σ0` with answer `acc ++ r`. -/
def RDone (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (pushed : List Handle) (g : ClassGen)
    (recCls : List Nat) (cvGs : List CValH) (cvR : CValH) (c : Nat) (xs : List ClassCtor) (σ0 : RState) (j : Nat)
    (σj : RState) (acc : List Handle) : Prop :=
  ∀ r σ', @classRulesOkMkF2 RState I mode fe pushed g recCls cvGs cvR c (xs.drop j) σj = .ok (r, σ') →
    @classRulesOkMkF2 RState I mode fe pushed g recCls cvGs cvR c xs σ0 = .ok (acc ++ r, σ')

theorem RDone.zero {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {pushed : List Handle}
    {g : ClassGen} {recCls : List Nat} {cvGs : List CValH} {cvR : CValH} {c : Nat} {xs : List ClassCtor}
    {σ0 : RState} : RDone I mode fe pushed g recCls cvGs cvR c xs σ0 0 σ0 [] := by
  intro r σ' h; simpa using h

theorem RDone.step {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {pushed : List Handle}
    {g : ClassGen} {recCls : List Nat} {cvGs : List CValH} {cvR : CValH} {c : Nat} {xs : List ClassCtor}
    {σ0 σj σa σb σc : RState} {j : Nat} {acc : List Handle} {rl gen : Handle} (hj : j < xs.length)
    (hd : RDone I mode fe pushed g recCls cvGs cvR c xs σ0 j σj acc)
    (hP : @paramLevelsMkF2 RState I cvR.lps σj = .ok (rl, σa))
    (hG : @classGenRuleF2 RState I g recCls cvGs rl c xs[j] σa = .ok (some gen, σb))
    (hR : @classRuleCheckF2 RState I mode fe pushed cvR (g.nP + g.slots.length + xs[j].nF) gen σb = .ok ((), σc)) :
    RDone I mode fe pushed g recCls cvGs cvR c xs σ0 (j + 1) σc (acc ++ [gen]) := by
  intro r σ' h
  have e := hd (gen :: r) σ'
  rw [List.append_assoc, List.singleton_append]
  apply e
  rw [List.drop_eq_getElem_cons hj]
  simp only [classRulesOkMkF2]
  rw [RM.bind_ok (show (@paramLevelsMkF2 RState I cvR.levelParams) σj = .ok (rl, σa) from hP)]
  try dsimp only
  rw [RM.bind_ok hG]
  try dsimp only
  simp only [classRuleOkF2]
  rw [RM.bind_ok (RM.bind_ok hR)]
  try dsimp only
  rw [RM.bind_ok h]
  rfl

theorem RDone.last {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {pushed : List Handle}
    {g : ClassGen} {recCls : List Nat} {cvGs : List CValH} {cvR : CValH} {c : Nat} {xs : List ClassCtor}
    {σ0 σn : RState} {acc : List Handle} (hd : RDone I mode fe pushed g recCls cvGs cvR c xs σ0 xs.length σn acc) :
    @classRulesOkMkF2 RState I mode fe pushed g recCls cvGs cvR c xs σ0 = .ok (acc, σn) := by
  have := hd [] σn (by rw [List.drop_length]; rfl)
  simpa using this

/-- A level-list answer is a u32. -/
theorem decodeLs_lt32 {st : Store} {u : Handle} (hwf : st.WF2) (h : (st.decodeLs u).isSome) : u < 2 ^ 32 := by
  rcases hn : st.node? u with _ | v
  · exfalso
    simp [ConLecheX86.Model.Store.decodeLs, ConLecheX86.Model.Store.viewLs?, hn] at h
  · exact (ConLecheX86.Prove.Store.handle_bounds hwf.toWF hn).2

end ConLecheX86.F2.Prove.F11.G4.P7.RulesOf
