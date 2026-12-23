import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86Text.F2
import X86WP.Loop.Tactic
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.Prove.Env.PushLemmas
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.RecOf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.RecOf

theorem tag_v {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : fld (hdrAt us h) 0 8 = Store.tagOf (.e v) := by
  obtain ⟨ent, he, hn⟩ := node?_eq_some (ConLecheX86.Prove.F11.WalkPureAux.node_of_viewE hv)
  have := (har.node h ent he).1.tag
  rwa [hn] at this

theorem fields_v {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : FieldsOK2 us h (.e v) := by
  obtain ⟨ent, he, hn⟩ := node?_eq_some (ConLecheX86.Prove.F11.WalkPureAux.node_of_viewE hv)
  have := (har.node h ent he).2
  rwa [hn] at this

/-- An expression node's units lie inside the arena. -/
theorem span_e {st : Store} (hwf : st.WF2) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    h + (Node.e v).units ≤ st.cap := by
  have hn := ConLecheX86.Prove.F11.WalkPureAux.node_of_viewE hv
  obtain ⟨ent, hent, hn'⟩ := node?_eq_some hn
  have h1 := (hwf.span h ent hent).2
  have h3 := hwf.top_le
  rw [hn'] at h1
  simp only [Handle] at h1 ⊢
  omega

/-- The tag byte as `cmpb $c, (%r15,%rdx,4)` sees it. -/
theorem tag8 {us : List (BitVec 32)} {r : BitVec 64} {h c : Nat} (hr : r.toNat = h) (hh : h < 2 ^ 32)
    (ht : fld (hdrAt us h) 0 8 = c) :
    BitVec.setWidth 8 (us.getD ((r * 4#64).toNat / 4) 0#32) = BitVec.ofNat 8 c := by
  have e : (r * 4#64).toNat / 4 = h := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  rw [e]
  apply BitVec.eq_of_toNat_eq
  unfold ConLecheX86.Prove.Store.fld hdrAt at ht
  have : c < 256 := by rw [← ht]; exact Nat.mod_lt _ (by decide)
  rw [show (0#32 : BitVec 32) = 0 from rfl]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.pow_zero, Nat.div_one] at ht ⊢
  have := (us.getD h 0).isLt
  omega

theorem tag8n {us : List (BitVec 32)} {r : BitVec 64} {h c : Nat} (hr : r.toNat = h)
    (ht : fld (hdrAt us h) 0 8 = c) :
    BitVec.setWidth 8 (us.getD r.toNat 0#32) = BitVec.ofNat 8 c := by
  rw [hr]
  apply BitVec.eq_of_toNat_eq
  unfold ConLecheX86.Prove.Store.fld hdrAt at ht
  have : c < 256 := by rw [← ht]; exact Nat.mod_lt _ (by decide)
  rw [show (0#32 : BitVec 32) = 0 from rfl]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.pow_zero, Nat.div_one] at ht ⊢
  have := (us.getD h 0).isLt
  omega

theorem ne8 {X : BitVec 8} {c : Nat} (hX : X = BitVec.ofNat 8 c) (d : Nat)
    (hcd : c ≠ d ∧ c < 256 ∧ d < 256) : X ≠ BitVec.ofNat 8 d := by
  rw [hX]; intro he
  have := congrArg BitVec.toNat he
  simp only [BitVec.toNat_ofNat] at this
  omega

theorem unit32n {us : List (BitVec 32)} {r : BitVec 64} {h b : Nat} (j : Nat) (hr : r.toNat = h)
    (hf : us.getD (h + j) 0 = BitVec.ofNat 32 b) (hb : b < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (us.getD (r.toNat + j) 0#32))).toNat = b := by
  rw [hr, show (0#32 : BitVec 32) = 0 from rfl, hf]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-! ## The model: `piTele` -/

section Model

variable [I : IndCtx RState] (hI : ILaw I)
include hI

theorem piTele_pi {F : Nat} {h t b : Handle} {σ : RState} (hv : σ.store.viewE? h = some (.forallE t b)) :
    (piTele (F + 1) h : AM RState (Nat × Handle)) σ =
      ((do let r ← piTele F b; pure (r.1 + 1, r.2)) : AM RState (Nat × Handle)) σ := by
  rw [piTele]
  rm_simp [tagOf_run hI hv]
  rw [if_pos (show etag (NodeE.forallE t b) = ETag.forallE from rfl), viewBind_def]
  rm_simp [getStore_run, hI.store, hv]

theorem piTele_other {F : Nat} {h : Handle} {v : NodeE} {σ : RState} (hv : σ.store.viewE? h = some v)
    (hne : Store.tagOf (.e v) ≠ 7) :
    (piTele (F + 1) h : AM RState (Nat × Handle)) σ = .ok ((0, h), σ) := by
  rw [piTele]
  rm_simp [tagOf_run hI hv]
  cases v <;> first | rfl | exact absurd rfl hne

end Model

end ConLecheX86.F2.Prove.F11.Iota.RecOf
