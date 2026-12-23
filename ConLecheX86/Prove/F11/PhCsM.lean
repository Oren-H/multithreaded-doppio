import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.Prove.F11.RappC
import ConLecheX86.Prove.F11.RappsCode
import ConLecheX86.Prove.F11.RappPolicy
import ConLecheX86.Prove.F11.WalkArena
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.M1.LinkIntern

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F11.Rapp.PhCsM

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Replace ConLecheX86.Prove.F11.Rapp
open ConLecheX86.Prove.F11.RappsCode (code)
open ConLecheX86.Prove.F9 (words32RO_splitB)

theorem tag_app {v : NodeE} (h : tagOf (.e v) = 5) : ∃ f a, v = .app f a := by
  cases v <;> simp [tagOf] at h ⊢

theorem tag_const {v : NodeE} (h : tagOf (.e v) = 4) : ∃ c u, v = .const c u := by
  cases v <;> simp [tagOf] at h ⊢

theorem tag_fvar {v : NodeE} (h : tagOf (.e v) = 2) : ∃ i ty, v = .fvar i ty := by
  cases v <;> simp [tagOf] at h ⊢

/-- An `fvar` node's index fits in 32 bits (`Node.fits`). -/
theorem fvar_fits {st : Store} (hwf : st.WF) {h : Nat} {i : Nat} {ty : Handle}
    (hv : st.viewE? h = some (.fvar i ty)) : i < 2 ^ 32 := by
  obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
  have := hwf.fits h ent he
  rw [hn] at this
  simpa [Node.fits] using this

theorem sub1_toNat {r : BitVec 64} (h : r.toNat ≠ 0) : (r - 1#64).toNat = r.toNat - 1 := by
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

theorem ne0_of_beq {r : BitVec 64} (h : (r == 0#64) = false) : r.toNat ≠ 0 := by
  intro h0
  have : r = 0#64 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
  rw [this, beq_self_eq_true] at h
  cases h

/-! ### The model's steps (`phAppS` at `b = 0`) -/

theorem phAppS_const0 {st : Store} {e c u : Handle} (hv : st.viewE? e = some (.const c u)) :
    phAppS 0 st e 0 = some (some (c, u)) := by
  rw [phAppS, hv]

theorem phAppS_notconst0 {st : Store} {e : Handle} {v : NodeE} (hv : st.viewE? e = some v)
    (hn : tagOf (.e v) ≠ 4) : phAppS 0 st e 0 = some none := by
  rw [phAppS, hv]
  cases v <;> simp_all [tagOf]

theorem phAppS_notapp {st : Store} {e : Handle} {v : NodeE} (hv : st.viewE? e = some v)
    (hn : tagOf (.e v) ≠ 5) (n : Nat) : phAppS 0 st e (n + 1) = some none := by
  rw [phAppS, hv]
  cases v <;> simp_all [tagOf]

theorem phAppS_nofv {st : Store} {e f a : Handle} {w : NodeE} (hv : st.viewE? e = some (.app f a))
    (ha : st.viewE? a = some w) (hn : tagOf (.e w) ≠ 2) (n : Nat) : phAppS 0 st e (n + 1) = some none := by
  rw [phAppS, hv]
  simp only
  rw [ha]
  cases w <;> simp_all [tagOf]

theorem phAppS_badidx {st : Store} {e f a ty : Handle} {i n : Nat} (hv : st.viewE? e = some (.app f a))
    (ha : st.viewE? a = some (.fvar i ty)) (hi : i ≠ n) : phAppS 0 st e (n + 1) = some none := by
  rw [phAppS, hv]
  simp only
  rw [ha]
  simp [hi]

theorem phAppS_step {st : Store} {e f a ty : Handle} {i n : Nat} (hv : st.viewE? e = some (.app f a))
    (ha : st.viewE? a = some (.fvar i ty)) (hi : i = n) : phAppS 0 st e (n + 1) = phAppS 0 st f n := by
  rw [phAppS, hv]
  simp only
  rw [ha]
  simp [hi]

/-! ## `ib_ph_app` -/

variable [XHost]

/-! ## `ib_canon_sub` -/

end ConLecheX86.Prove.F11.Rapp.PhCsM
