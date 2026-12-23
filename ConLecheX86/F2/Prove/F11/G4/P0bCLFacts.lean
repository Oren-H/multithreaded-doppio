import ConLecheX86.F2.Prove.F11.G4.P0bCuts
import ConLecheX86.F2.Prove.F7.KFacts
import X86WP.Loop.Tactic
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.P0bCLFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P0bCuts
open_if_ns ConLecheX86.Prove.F11.G4.P0bCuts
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P0bCuts

open_if_ns ConLecheX86.Prove.F11.G4.P0b
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P0b

set_option linter.unusedSectionVars false

variable (T : TierI)

/-! ## The model -/

/-- `closeLamsGo` = the domains from `k`, the body at `k + |bs|`, the lams. -/
theorem closeLamsGo_eq (i : Nat) (bs : List Handle) (body : Handle) : ∀ k,
    @closeLamsGoF2 RState T.I i k bs body = (do
      let ds ← domsGo T i k bs
      let b ← @abstractRangeFastF2 RState T.I coreWalkFuel body i (k + bs.length) 0
      lamsFold T ds b) := by
  induction bs with
  | nil => intro k; simp [closeLamsGoF2, domsGo, lamsFold]
  | cons d bs ih =>
    intro k
    simp only [closeLamsGoF2, domsGo, lamsFold, ih (k + 1), bind_assoc, pure_bind, List.length_cons]
    rw [show k + 1 + bs.length = k + (bs.length + 1) by omega]

variable [XHost]

/-- The model's rest at `dom` with no domain made: the whole model. -/
theorem domRest_zero (a : IArgs T ClA) : domRest T a 0 [] = clM T a := by
  simp only [domRest, clM, closeLamsF2, closeLamsGo_eq, List.drop_zero, List.nil_append, Nat.zero_add]

/-- The rest at `dom` after the domain `k` (`d = abs bs[k] i k 0`). -/
theorem domRest_step (a : IArgs T ClA) (k : Nat) (ds : List Handle) (hk : k < a.a.bs.length)
    {σ σ1 : RState} {d : Handle}
    (hd : @abstractRangeFastF2 RState T.I coreWalkFuel (a.a.bs[k]) a.a.i k 0 σ = .ok (d, σ1)) :
    domRest T a k ds σ = domRest T a (k + 1) (ds ++ [d]) σ1 := by
  simp only [domRest]
  rw [List.drop_eq_getElem_cons hk]
  simp only [domsGo, bind_assoc, pure_bind]
  simp only [bind, StateT.bind, Except.bind, hd]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- `domRest_step` with the domain as `getD` (the ghost of the call). -/
theorem domRest_step' (a : IArgs T ClA) (k : Nat) (ds : List Handle) (hk : k < a.a.bs.length)
    {σ σ1 : RState} {d : Handle}
    (hd : @abstractRangeFastF2 RState T.I coreWalkFuel (a.a.bs.getD k 0) a.a.i k 0 σ = .ok (d, σ1)) :
    domRest T a k ds σ = domRest T a (k + 1) (ds ++ [d]) σ1 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hd
  exact domRest_step T a k ds hk hd

/-- The rest at `dom` with all domains made: the body, then the lams. -/
theorem domRest_done (a : IArgs T ClA) (ds : List Handle) :
    domRest T a a.a.bs.length ds = (do
      let b ← @abstractRangeFastF2 RState T.I coreWalkFuel a.a.body a.a.i a.a.bs.length 0
      lamsFold T ds b) := by
  simp only [domRest, List.drop_length, domsGo, pure_bind, List.append_nil]

/-- `lamsFold` of `xs ++ [d]`: the lam of `d` first, then the rest. -/
theorem lamsFold_snoc (xs : List Handle) (d acc : Handle) :
    lamsFold T (xs ++ [d]) acc = (do
      let a' ← @internEF2 RState T.I (.lam d acc)
      lamsFold T xs a') := by
  induction xs with
  | nil => simp [lamsFold]
  | cons x xs ih => simp only [List.cons_append, lamsFold, ih, bind_assoc]

/-- The rest at `lams` with `k + 1` lams left, one lam on. -/
theorem lamsFold_take_succ (ds : List Handle) (k : Nat) (hk : k < ds.length) (acc : Handle) {σ σ1 : RState}
    {r : Handle} (hr : @internEF2 RState T.I (.lam (ds[k]) acc) σ = .ok (r, σ1)) :
    lamsFold T (ds.take (k + 1)) acc σ = lamsFold T (ds.take k) r σ1 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, lamsFold_snoc]
  simp only [bind, StateT.bind, Except.bind, hr]

/-! ## D's bytes -/

abbrev clCode : Program := ConLecheX86.F2.Prove.F11.G4.P0bCode.c0 ++ ConLecheX86.F2.Prove.F11.G4.P0bCode.c1 ++ ConLecheX86.F2.Prove.F11.G4.P0bCode.c2 ++ ConLecheX86.F2.Prove.F11.G4.P0bCode.c3 ++ ConLecheX86.F2.Prove.F11.G4.P0bCode.c4

theorem clCode_of {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.G4.P0bCode.code k) : XInfixAt (clCode) k :=
  infix_append_left (b := ConLecheX86.F2.Prove.F11.G4.P0bCode.gcode) hk

/-! ## Opening the memory assertion inside a block -/

end ConLecheX86.F2.Prove.F11.G4.P0bCuts
