import ConLecheX86.F2.Prove.F11.G4.P7RulesOfWIP
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G2.IdxSorts
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Lemmas
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P7Code
import ConLecheX86.F2.Prove.F11.G4.P7RcModel
import ConLecheX86.F2.Prove.F11.G4.P7RoLemmas
import ConLecheX86.F2.Prove.F11.G4.P7RuleCheck
import ConLecheX86.F2.Prove.F11.G4.P7Spec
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
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamClosed
import ConLecheX86.F2.Prove.F11.StreamClosedCode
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
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4
open_if_ns ConLecheX86.Prove.F11.G4.P7
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P7

namespace ConLecheX86.F2.Prove.F11.G4.P7.RulesOf
open_if_ns ConLecheX86.Prove.F11.G4.P7.RulesOf
open_if_ns ConLecheX86.Prove

/-- The low half of a word. -/
theorem bv_lo (v : BitVec 64) : v.extractLsb' 0 32 = BitVec.setWidth 32 v := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth]

/-- The high half of a word. -/
theorem bv_hi (v : BitVec 64) : v.extractLsb' 32 32 = BitVec.setWidth 32 (v >>> 32) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]

variable [XHost] (T : TierI)

/-! ## The two reads inside the G's words -/

theorem g_np_dup {A : BitVec 64} {gw : List (BitVec 64)} (h : 0 < gw.length) :
    (A ↦₆₄ᵣ* gw) ⊢ (A ↦₃₂ᵣ lo32 gw 0) ∗ (A ↦₆₄ᵣ* gw) := by
  refine dup_part (J := ((A + 4#64) ↦₃₂ᵣ hi32 gw 0) ∗ ((A + 8#64) ↦₆₄ᵣ* gw.drop 1))
    (ROPlain.pointsTo32RO _ _) ?_
  match gw, h with
  | w :: ws, _ =>
    rw [pointsToWords64RO_cons, pts64RO_halves]
    simp only [lo32, hi32, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero, bv_lo, bv_hi]
    exact Entails.of_eq (by ac_rfl)

/-- **`G_RD`, the G's word 4** (`movq 32(%rcx), %rcx`), as a read-only copy, the G's words staying whole. -/
theorem g_rd_dup {A : BitVec 64} {gw : List (BitVec 64)} (h : 4 < gw.length) :
    (A ↦₆₄ᵣ* gw) ⊢ ((A + 32#64) ↦₆₄ᵣ gRD gw) ∗ (A ↦₆₄ᵣ* gw) := by
  refine dup_part (J := (A ↦₆₄ᵣ* gw.take 4) ∗ ((A + 32#64 + 8#64) ↦₆₄ᵣ* gw.drop 5))
    (ROPlain.pointsTo64RO _ _) ?_
  rw [words64RO_at A gw 4 h, show (8 * 4 : Nat) = 32 from rfl]
  exact entails_refl _

/-! ## The three cells of `pinMem` the body reads, and the CCT entry of constructor `j` -/

/-! ## The two `addq`s -/

/-- **The length the text computes IS the model's**: `G_NPARAMS + the RD's slot count + CCT_NFIELDS` is
`g.nP + g.slots.length + xs[j].nF`, the `n` that `RDone.step` hands `classRuleCheck`. -/
theorem n_model {g : ClassGen} {q : GGhost} {xs : List ClassCtor} {j : Nat} {v : BitVec 32}
    (hok : GOK g q.gw) (hsl : q.rd.slots = g.slots) (hj : j < xs.length)
    (hv : v.toNat = (xs.getD j default).nF) :
    (lo32 q.gw 0).toNat + q.rd.slots.length + v.toNat = g.nP + g.slots.length + xs[j].nF := by
  have hg : xs.getD j default = xs[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  rw [hok.np, hsl, hv, hg]

end ConLecheX86.F2.Prove.F11.G4.P7.RulesOf
