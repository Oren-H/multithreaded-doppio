import ConLecheX86.F2.Prove.F11.DgenRFtMadeOC
import ConLecheX86.F2.Prove.F11.DgenRFtMadeC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchLvls
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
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
import ConLecheX86.F2.Prove.F11.TierLendE
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F11.G2.Ctors
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Dgen.RMcCc
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen

open ConLecheX86.F2.Prove.F11.Dgen.RFt
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dgen

variable (T : TierI) [XHost]

/-! ## `gFc` keeps the slots but 7 -/

omit [XHost] in
theorem gFc_slot (a : IArgs T GA) (g : G T) (i : Nat) (hi : i ≠ 7) : slotW T (gFc T a g) i = slotW T g i := by
  simp only [slotW, gFc, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hi)]

omit [XHost] in
theorem gFc_slot7 (a : IArgs T GA) (g : G T) (hw : g.w.length = 11) : slotW T (gFc T a g) 7 = g.rt := by
  simp only [slotW, gFc, List.getD_eq_getElem?_getD, List.getElem?_set_self (show 7 < g.w.length by omega),
    Option.getD_some]

/-! ## The records of `cc` read slots 4, 5, 6, `ms2` and `ctors` only -/

theorem ctRest_congr (a : IArgs T GA) (g g' : G T) (hi : BitVec 64) (as : List (BitVec 64))
    (h5 : slotW T g' 5 = slotW T g 5) (h6 : slotW T g' 6 = slotW T g 6) (hct : g'.ctors = g.ctors) :
    ctRest T a g' hi as = ctRest T a g hi as := by
  unfold ctRest
  rw [ftOC_msEnd_congr T a g g' h5, h6, hct]

theorem callsPart_congr (a : IArgs T GA) (g g' : G T) (hi : BitVec 64)
    (h4 : slotW T g' 4 = slotW T g 4) (h5 : slotW T g' 5 = slotW T g 5) (h6 : slotW T g' 6 = slotW T g 6)
    (hms : g'.ms2 = g.ms2) (hct : g'.ctors = g.ctors) : callsPart T a g' hi = callsPart T a g hi := by
  funext as
  unfold callsPart
  rw [ftOC_ftPart_congr T a g g' _ _ h4, h5, ftOC_msPart_congr T a g g' h5 hms,
    ctRest_congr T a g g' hi as h5 h6 hct]

theorem ccMade_congr (a : IArgs T GA) (g g' : G T) (Q : List (BitVec 64) → SepProp)
    (h6 : slotW T g' 6 = slotW T g 6) (hct : g'.ctors = g.ctors) : ccMade T a g' Q = ccMade T a g Q := by
  unfold ccMade
  rw [h6, hct]

/-! ## The five fields -/

theorem made_mc_step_C (nd : Nat) (a : IArgs T GA) :
    ∀ g : G T, (P0C T nd).made .mc a g ⊢ (P0C T nd).made .mc a { g with j := g.j + 1 } :=
  fun _ => Entails.of_eq rfl

theorem made_mc_cc_C (nd : Nat) (a : IArgs T GA) :
    ∀ g : G T, (P0C T nd).made .mc a g ⊢ (P0C T nd).made .cc a { g with j := 0 } :=
  fun _ => Entails.of_eq rfl

theorem made_cc_step_C (nd : Nat) (a : IArgs T GA) :
    ∀ g : G T, (P0C T nd).made .cc a g ⊢ (P0C T nd).made .cc a { g with j := g.j + 1 } :=
  fun _ => Entails.of_eq rfl

theorem made_cc_C (nd : Nat) (a : IArgs T GA) : ∀ g : G T, Prog T a .cc g → ∃ Q : List (BitVec 64) → SepProp,
    (P0C T nd).made .cc a g = ∃∗ as : List (BitVec 64),
      ⌜as.length = g.ctors.length ∧ RdOK (g.w.getD 6 0#64) (8 * as.length) ∧ ∀ c ∈ as, RdOK c 8⌝ ∗
        ((g.w.getD 6 0#64) ↦₆₄* as) ∗ cctlNs as g.ctors ∗ Q as :=
  fun g _ => ⟨callsPart T a g g.rt, madeC_cc T nd a g⟩

/-- **`made_cc_fc` at `madeC`**: `ib_alloc`'s bytes become formerTysC, no cell filled. -/
theorem made_cc_fc_C (nd : Nat) (a : IArgs T GA) : ∀ g : G T, EntOK T (P0C T nd) a → Prog T a .cc g →
    CcGhost T a g → g.w.length = 11 → g.j = nCls T a →
    (a.a.rd.slots.filter ClassSlot.isMinor).length = (g.ctors.map List.length).sum →
    a.rt.toNat ≤ g.rt.toNat → IbRoomOK a.rb g.rt a.rl → 4 * nCls T a ≤ a.rl.toNat - g.rt.toNat →
    (gFc T a g).rt.toNat = g.rt.toNat + round8 (4 * nCls T a) → IbRoomOK a.rb (gFc T a g).rt a.rl →
    (P0C T nd).made .cc a g ∗ memRegion g.rt (round8 (4 * nCls T a)) ⊢ (P0C T nd).made .fc a (gFc T a g) := by
  intro g hent _ _ hw _ _ hrt hR hfit hrt' _
  have h7 := gFc_slot7 T a g hw
  have hwr : WrOK g.rt (4 * nCls T a) :=
    ftC_roomW T (P0C T nd) a hent g.rt _ hrt (by have := hR.le2; omega)
  show ccMade T a g (callsPart T a g g.rt) ∗ memRegion g.rt (round8 (4 * nCls T a)) ⊢
    ccMade T a (gFc T a g) (callsPart T a (gFc T a g) (slotW T (gFc T a g) 7)) ∗ fcPart T a (gFc T a g) 0
  rw [h7, callsPart_congr T a g (gFc T a g) g.rt (gFc_slot T a g 4 (by decide)) (gFc_slot T a g 5 (by decide))
      (gFc_slot T a g 6 (by decide)) rfl rfl,
    ccMade_congr T a g (gFc T a g) _ (gFc_slot T a g 6 (by decide)) rfl]
  refine sepConj_mono_right ?_
  unfold fcPart
  refine SepProp.entails_trans ?_ (sepExists_intro [])
  rw [h7, hrt', Nat.mul_zero, Nat.sub_zero, Nat.sub_self, memRegion_zero, sepConj_emp,
    X86WP.Heap.pointsToWords32_nil, emp_sepConj, show g.rt + BitVec.ofNat 64 0 = g.rt from BitVec.add_zero g.rt,
    pure_sepConj_of_true ⟨rfl, rfl, rfl, Nat.zero_le _, Nat.le_refl _, hwr⟩]
  exact Entails.refl _

/-- **Regions `mc` and `cc`'s `Laws` at `P0C T nd`** from their two fields that do not read `made` (`xcells`,
`need`). -/
theorem laws_P0C (nd : Nat) (a : IArgs T GA)
    (hxc : EntOK T (P0C T nd) a → ∃ (RC : BitVec 64) (Ps : List (BitVec 64)) (X : SepProp),
      (P0C T nd).sig.xcells a.a = G4T.MinorSlot.RdRO a.a.rdA a.a.rd (nCls T a) a.a.slotsA RC Ps ∗ X ∧
        G4T.MinorSlot.RdFits a.a.rd Ps ∧ nCls T a < 2 ^ 32 ∧ RdOK a.a.rdA 8 ∧ RdOK a.a.slotsA (24 * nSlots T a)) :
    Laws T (P0C T nd) a :=
  ⟨made_mc_step_C T nd a, made_mc_cc_C T nd a, made_cc_step_C T nd a, made_cc_C T nd a, made_cc_fc_C T nd a, hxc,
    by show 128 ≤ nd + 128; omega⟩

end ConLecheX86.F2.Prove.F11.Dgen.RMcCc
