import ConLecheX86.Prove.F5.ReadC
import ConLecheX86.Prove.F5.Spine
import AsmRead
import X86WP.Mech.CallRoom
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F5.Wscoped

/-! ## The code, one definition per block -/

/-! ## The model: one step of `wscopedBW` at each kind, and its totality on live handles -/

section Model

variable {st : Store}

theorem viewE_of_dE {h : Nat} (hd : (st.decodeE h).isSome) : ∃ v, st.viewE? h = some v := by
  obtain ⟨v, hv⟩ := live_of_decodeE hd
  exact ⟨v, Spine.viewE_of_node hv⟩

theorem opt2_isSome {α β γ : Type} {f : α → β → γ} {a : Option α} {b : Option β}
    (h : (opt2 f a b).isSome) : a.isSome ∧ b.isSome := by
  cases a <;> cases b <;> simp_all [opt2]

theorem opt3_isSome {α β γ δ : Type} {f : α → β → γ → δ} {a : Option α} {b : Option β} {c : Option γ}
    (h : (opt3 f a b c).isSome) : a.isSome ∧ b.isSome ∧ c.isSome := by
  cases a <;> cases b <;> cases c <;> simp_all [opt3]

theorem kids_app {h f a : Nat} (hd : (st.decodeE h).isSome) (hv : st.viewE? h = some (.app f a)) :
    f < h ∧ a < h ∧ (st.decodeE f).isSome ∧ (st.decodeE a).isSome := by
  rw [Store.decodeE.eq_def, hv] at hd
  simp only at hd
  by_cases hf : f < h
  · by_cases ha : a < h
    · rw [dif_pos hf, dif_pos ha] at hd
      exact ⟨hf, ha, opt2_isSome hd⟩
    · rw [dif_pos hf, dif_neg ha] at hd; simp at hd
  · rw [dif_neg hf] at hd; simp at hd

theorem kids_lam {h ty b : Nat} (hd : (st.decodeE h).isSome) (hv : st.viewE? h = some (.lam ty b)) :
    ty < h ∧ b < h ∧ (st.decodeE ty).isSome ∧ (st.decodeE b).isSome := by
  rw [Store.decodeE.eq_def, hv] at hd
  simp only at hd
  by_cases hf : ty < h
  · by_cases ha : b < h
    · rw [dif_pos hf, dif_pos ha] at hd
      exact ⟨hf, ha, opt2_isSome hd⟩
    · rw [dif_pos hf, dif_neg ha] at hd; simp at hd
  · rw [dif_neg hf] at hd; simp at hd

theorem kids_pi {h ty b : Nat} (hd : (st.decodeE h).isSome) (hv : st.viewE? h = some (.forallE ty b)) :
    ty < h ∧ b < h ∧ (st.decodeE ty).isSome ∧ (st.decodeE b).isSome := by
  rw [Store.decodeE.eq_def, hv] at hd
  simp only at hd
  by_cases hf : ty < h
  · by_cases ha : b < h
    · rw [dif_pos hf, dif_pos ha] at hd
      exact ⟨hf, ha, opt2_isSome hd⟩
    · rw [dif_pos hf, dif_neg ha] at hd; simp at hd
  · rw [dif_neg hf] at hd; simp at hd

theorem kids_let {h ty v b : Nat} (hd : (st.decodeE h).isSome) (hv : st.viewE? h = some (.letE ty v b)) :
    ty < h ∧ v < h ∧ b < h ∧ (st.decodeE ty).isSome ∧ (st.decodeE v).isSome ∧ (st.decodeE b).isSome := by
  rw [Store.decodeE.eq_def, hv] at hd
  simp only at hd
  by_cases h1 : ty < h
  · by_cases h2 : v < h
    · by_cases h3 : b < h
      · rw [dif_pos h1, dif_pos h2, dif_pos h3] at hd
        exact ⟨h1, h2, h3, opt3_isSome hd⟩
      · rw [dif_pos h1, dif_pos h2, dif_neg h3] at hd; simp at hd
    · rw [dif_pos h1, dif_neg h2] at hd; simp at hd
  · rw [dif_neg h1] at hd; simp at hd

theorem kids_fvar {h i ty : Nat} (hd : (st.decodeE h).isSome) (hv : st.viewE? h = some (.fvar i ty)) :
    ty < h ∧ (st.decodeE ty).isSome := by
  rw [Store.decodeE.eq_def, hv] at hd
  simp only at hd
  by_cases h1 : ty < h
  · rw [dif_pos h1] at hd
    exact ⟨h1, by simpa using hd⟩
  · rw [dif_neg h1] at hd; simp at hd

theorem kids_proj {h sn i e : Nat} (hd : (st.decodeE h).isSome) (hv : st.viewE? h = some (.proj sn i e)) :
    sn < h ∧ e < h ∧ (st.decodeE e).isSome := by
  rw [Store.decodeE.eq_def, hv] at hd
  simp only at hd
  by_cases h1 : e < h
  · rw [dif_pos h1] at hd
    obtain ⟨hs, he⟩ := opt2_isSome hd
    refine ⟨?_, h1, he⟩
    by_cases h2 : sn < h
    · exact h2
    · simp [below, h2] at hs
  · rw [dif_neg h1] at hd; simp at hd

theorem ws_nofv {d h : Nat} (hfv : st.hasFV h = false) : wscopedBW st d h = some true := by
  rw [wscopedBW, hfv]; rfl

theorem ws_app {d h f a : Nat} (hfv : st.hasFV h = true) (hv : st.viewE? h = some (.app f a)) (hf : f < h)
    (ha : a < h) : wscopedBW st d h = andO (wscopedBW st d f) (fun _ => wscopedBW st d a) := by
  rw [wscopedBW, hfv, hv]; simp only [Bool.not_true, Bool.false_eq_true, ite_false, dif_pos hf, dif_pos ha]

theorem ws_lam {d h ty b : Nat} (hfv : st.hasFV h = true) (hv : st.viewE? h = some (.lam ty b)) (h1 : ty < h)
    (h2 : b < h) : wscopedBW st d h = andO (wscopedBW st d ty) (fun _ => wscopedBW st d b) := by
  rw [wscopedBW, hfv, hv]; simp only [Bool.not_true, Bool.false_eq_true, ite_false, dif_pos h1, dif_pos h2]

theorem ws_pi {d h ty b : Nat} (hfv : st.hasFV h = true) (hv : st.viewE? h = some (.forallE ty b)) (h1 : ty < h)
    (h2 : b < h) : wscopedBW st d h = andO (wscopedBW st d ty) (fun _ => wscopedBW st d b) := by
  rw [wscopedBW, hfv, hv]; simp only [Bool.not_true, Bool.false_eq_true, ite_false, dif_pos h1, dif_pos h2]

theorem ws_let {d h ty v b : Nat} (hfv : st.hasFV h = true) (hv : st.viewE? h = some (.letE ty v b))
    (h1 : ty < h) (h2 : v < h) (h3 : b < h) :
    wscopedBW st d h = andO (wscopedBW st d ty) (fun _ => andO (wscopedBW st d v) (fun _ => wscopedBW st d b)) := by
  rw [wscopedBW, hfv, hv]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, dif_pos h1, dif_pos h2, dif_pos h3]

theorem ws_fvar {d h i ty : Nat} (hfv : st.hasFV h = true) (hv : st.viewE? h = some (.fvar i ty)) (h1 : ty < h) :
    wscopedBW st d h = if i < d then wscopedBW st i ty else some false := by
  rw [wscopedBW, hfv, hv]; simp only [Bool.not_true, Bool.false_eq_true, ite_false, dif_pos h1]

theorem ws_proj {d h sn i e : Nat} (hfv : st.hasFV h = true) (hv : st.viewE? h = some (.proj sn i e))
    (h1 : e < h) : wscopedBW st d h = wscopedBW st d e := by
  rw [wscopedBW, hfv, hv]; simp only [Bool.not_true, Bool.false_eq_true, ite_false, dif_pos h1]

/-- The leaves (and every tag the text does not branch on): `some true`. -/
theorem ws_leaf {d h : Nat} {v : NodeE} (hv : st.viewE? h = some v) (h5 : tagOf (.e v) ≠ 5)
    (h2 : tagOf (.e v) ≠ 2) (h6 : tagOf (.e v) ≠ 6) (h7 : tagOf (.e v) ≠ 7) (h8 : tagOf (.e v) ≠ 8)
    (h11 : tagOf (.e v) ≠ 11) : wscopedBW st d h = some true := by
  cases hfv : st.hasFV h
  · exact ws_nofv hfv
  · rw [wscopedBW, hfv, hv]
    cases v <;> simp_all [tagOf]

theorem andO_some_false {y : Unit → Option Bool} : andO (some false) y = some false := rfl

theorem andO_some_true {y : Unit → Option Bool} : andO (some true) y = y () := rfl

end Model

/-- Bit 8 of a word, read through its low 32 bits and the mask `256`, is the header field `fld w 8 1`. -/
theorem rd_and256_iff (w : BitVec 64) :
    (BitVec.setWidth 32 w &&& 256#32 = 0#32) ↔ ¬ (ConLecheX86.Prove.Store.fld w 8 1 = 1) := by
  unfold ConLecheX86.Prove.Store.fld
  have key : (BitVec.setWidth 32 w &&& 256#32 = 0#32) ↔ w.getLsbD 8 = false := by
    constructor
    · intro h
      have := congrArg (fun x => x.getLsbD 8) h
      simpa [BitVec.getLsbD_and, BitVec.getLsbD_setWidth] using this
    · intro h
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
      by_cases h8 : i = 8
      · subst h8
        rw [BitVec.getLsbD_eq_getElem (by omega)] at h
        simp [h]
      · have : (256#32).getLsbD i = false := by
          rw [BitVec.getLsbD_ofNat]
          have : Nat.testBit 256 i = false := by
            rw [show (256 : Nat) = 2 ^ 8 by rfl, Nat.testBit_two_pow]
            simp; omega
          simp [this]
        simp [this]
  rw [key, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  simp

/-- Every tag fits in a byte. -/
theorem rd_tagOf_lt (v : Node) : tagOf v < 256 := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf]

theorem tag_eq_of {w : BitVec 64} {v : Node} {c : Nat} (hw : BitVec.setWidth 8 w = BitVec.ofNat 8 (tagOf v))
    (h : BitVec.setWidth 8 w = BitVec.ofNat 8 c) (hc : c < 256) : tagOf v = c := by
  rw [hw] at h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  have h1 := rd_tagOf_lt v
  omega

theorem tag_ne_of {w : BitVec 64} {v : Node} {c : Nat} (hw : BitVec.setWidth 8 w = BitVec.ofNat 8 (tagOf v))
    (h : (BitVec.setWidth 8 w == BitVec.ofNat 8 c) = false) : tagOf v ≠ c := by
  intro he
  rw [hw, he] at h
  simp at h

open ConLecheX86.Prove.F5.Read

variable [XHost]

/-! ## Memory and outcome helpers -/

omit [XHost] in
/-- The index of an fvar fits in 32 bits (`Node.fits`, `Store.WF`). -/
theorem fvar_idx_lt {st : Store} (hwf : st.WF) {h i ty : Nat} (hn : st.node? h = some (.e (.fvar i ty))) :
    i < 2 ^ 32 := by
  obtain ⟨ent, hent, he⟩ := node?_eq_some hn
  have := hwf.fits h ent hent
  rw [he] at this; simpa [Node.fits] using this

omit [XHost] in
/-- A handle that decodes is below `2 ^ 32`. -/
theorem dE_lt32 {st : Store} (hwf : st.WF) {h : Nat} (hd : (st.decodeE h).isSome) : h < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := live_of_decodeE hd
  exact (handle_bounds hwf hv).2

omit [XHost] in
/-- `movl` of a register that holds a number below `2^32` keeps it. -/
theorem zx32 {v : BitVec 64} {a : Nat} (h : v.toNat = a) (ha : a < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 v)).toNat = a := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, h, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega)]

omit [XHost] in
/-- Every part but the frame `R` is dropped into `anyHeap`. -/
theorem any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

omit [XHost] in
/-- One part next to `anyHeap` is absorbed into it. -/
theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

omit [XHost] in
theorem below8 {lo T : BitVec 64} (h : lo.toNat + 8 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion lo ((T - 8#64).toNat - lo.toNat) := by
  have hT := T.isLt
  have e : (T - 8#64).toNat = T.toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  rw [memRegion_split_below (n := 8) h, e]

omit [XHost] in
theorem sub_sub8 {T : BitVec 64} {a b : Nat} (hab : a + 8 = b) (_hb : b < 2 ^ 64) (_h : b ≤ T.toNat) :
    T - BitVec.ofNat 64 a - 8#64 = T - BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq
  have hT := T.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHost] in
theorem toNat_subk {T : BitVec 64} {a : Nat} (h : a ≤ T.toNat) : (T - BitVec.ofNat 64 a).toNat = T.toNat - a := by
  have hT := T.isLt
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem resB_true {v : Bool} {r : BitVec 64} (h : r.toNat = v.toNat)
    (hb : (BitVec.setWidth 32 r == 0#32) = false) : v = true := by
  cases v
  · exfalso
    have e : r = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h)
    subst e; simp at hb
  · rfl

omit [XHost] in
theorem resB_false {v : Bool} {r : BitVec 64} (h : r.toNat = v.toNat)
    (hb : BitVec.setWidth 32 r = 0#32) : v = false := by
  cases v
  · rfl
  · exfalso
    have := congrArg BitVec.toNat hb
    rw [BitVec.toNat_setWidth, h] at this
    simp at this

/-! ## The induction on the handle -/

end ConLecheX86.Prove.F5.Wscoped
