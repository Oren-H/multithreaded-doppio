import ConLecheX86.F2.Prove.F11.G4T.K53EntryD
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53
import ConLecheX86.F2.Prove.F11.G4T.K53Erase
import ConLecheX86.F2.Prove.F11.G4T.KSpec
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
import ConLecheX86.F2.Prove.F5.SpineC2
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

set_option linter.unusedSimpArgs false

namespace ConLecheX86.F2.Prove.F11.G4T.K53
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.K53

open ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf (spine_model)
open ConLecheX86.Prove.F11.G4T.IbTargetMajorOf (app_fn_gap)

section EntryS

variable [XHost]

omit [XHost] in
theorem e_numArgs_le {st : Store} (hwf : st.WF2) : ∀ (N : Nat) {h : Handle} {n k : Nat}, h < N →
    Red.numArgsS st h n = some k → k ≤ n + h
  | 0, _, _, _, hh, _ => absurd hh (Nat.not_lt_zero _)
  | N + 1, h, n, k, hh, hk => by
    cases hv : st.viewE? h with
    | none => rw [Red.numArgsS, hv] at hk; cases hk
    | some v =>
      by_cases hap : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hap
        by_cases hf : f < h
        · rw [F5.Spine.numArgsS_app hv hf] at hk
          have := e_numArgs_le hwf N (Nat.lt_of_lt_of_le hf (Nat.le_of_lt_succ hh)) hk
          have := app_fn_gap hwf.toWF hv
          simp only [Handle] at *
          omega
        · rw [Red.numArgsS, hv] at hk; simp [hf] at hk
      · have hna : ∀ f a, v ≠ .app f a := fun f a e => hap ⟨f, a, e⟩
        rw [F5.Spine.numArgsS_other hv hna] at hk
        cases hk; omega

omit [XHost] in
/-- A spine's arguments are live. -/
theorem e_args_live {st : Store} (hwf : st.WF2) : ∀ (N : Nat) {h : Handle} {acc r : List Handle}, h < N →
    (∀ a ∈ acc, LiveE st a) → Red.appArgsAccS st h acc = some r → ∀ a ∈ r, LiveE st a
  | 0, _, _, _, hh, _, _ => absurd hh (Nat.not_lt_zero _)
  | N + 1, h, acc, r, hh, hacc, hr => by
    cases hv : st.viewE? h with
    | none => rw [Red.appArgsAccS, hv] at hr; cases hr
    | some v =>
      by_cases hna : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hna
        obtain ⟨hf, -, -, ha⟩ := F5.Spine.app_kids hwf.toWF hv
        rw [F5.Spine.appArgsAccS_app hv hf] at hr
        refine e_args_live hwf N (h := f) (by simp only [Handle] at *; omega) ?_ hr
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ha
        · exact hacc x hx
      · have hna' : ∀ f a, v ≠ .app f a := fun f a he => hna ⟨f, a, he⟩
        rw [F5.Spine.appArgsAccS_other hv hna'] at hr; cases hr; exact hacc

omit [XHost] in
/-- The children of a live constant node are below it. -/
theorem e_const_kids {st : Store} (hwf : st.WF2) {h n us : Nat} (hv : st.viewE? h = some (.const n us)) :
    n < h ∧ us < h := by
  have hn := F5.Spine.node_of_viewE hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  have hd := hwf.decodes h ent hent
  rw [hev] at hd
  change (st.decodeE h).isSome at hd
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  rw [Store.decodeE.eq_def, hv] at hE
  simp only at hE
  obtain ⟨N, L, hN, hL, -⟩ := ConLecheX86.Link.opt2_eq_some.mp hE
  simp only [ConLecheX86.Model.below] at hN hL
  split at hN
  · split at hL
    · exact ⟨‹_›, ‹_›⟩
    · cases hL
  · cases hN

omit [XHost] in
/-- The tag test of the text (`movzbl`, `cmpl $4`) on a header word. -/
theorem e_tag (us : List (BitVec 32)) (j : Nat) :
    (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD j 0#32)) = 4#32) ↔
      ConLecheX86.Prove.Store.fld (hdrAt us j) 0 8 = 4 := by
  rw [← ConLecheX86.F2.Prove.F5.Spine.tag_byte]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))] at this
    simpa using this
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), h]; rfl

omit [XHost] in
theorem e_name32 {f f' : Nat} (hf : f < 2 ^ 32) (hf' : f' < 2 ^ 32) :
    (BitVec.ofNat 32 f = BitVec.ofNat 32 f') ↔ f = f' := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
  · intro h; rw [h]

variable (T : TierI)

set_option hygiene false in
local notation "kQ" => (fun s' : MachineData => Runs (Host.addrOf (k + List.length ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53.b0)) s'
  ((cuts T nd x R ra t).Tgt ((k53C T nd).Outcome 0 x R ra t) (2 ^ 64)))

set_option hygiene false in
local notation "kE" => (fun (a : Int64) (s' : MachineData) => Runs a s'
  ((cuts T nd x R ra t).Tgt ((k53C T nd).Outcome 0 x R ra t) (2 ^ 64)))

end EntryS

end ConLecheX86.F2.Prove.F11.G4T.K53
