import ConLecheX86.F2.Again.Unresolve.Read

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.F2.Flush.Rehash

namespace ConLecheX86.F2.Again.Unresolve

/-! ## The kinds by the tag byte -/

/-- At `a` stands a node, whose tag byte is its kind's number, or a pad, whose tag byte is 0. -/
theorem at_unit {x : UrArgs} (hx : Args x) {a : Nat} {us bv : List (BitVec 32)} (hi : Inv x a us bv) (hlt : a < x.P) :
    (x.st.nodes[a]? = none ∧ (us.getD a 0).toNat % 256 = 0) ∨ ∃ v, x.st.node? a = some v ∧ (us.getD a 0).toNat % 256 = tagOf v := by
  cases hn : x.st.nodes[a]? with
  | none => exact Or.inl ⟨rfl, (hi.tag_pad hx hlt hn).2⟩
  | some e =>
    have hv : x.st.node? a = some e.node := by unfold node?; rw [hn]; rfl
    exact Or.inr ⟨e.node, hv, hi.tag hx hlt hv⟩

theorem tag_pos (v : Node) : 1 ≤ tagOf v := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_|_) <;> simp [tagOf]

/-- Tags up to 11 are the expressions'. -/
theorem e_of_tag {v : Node} (h : tagOf v ≤ 11) : ∃ n, v = .e n := by
  rcases v with (n|(_|_|_|_|_)|_|(_|_|_)|_|_)
  · exact ⟨n, rfl⟩
  all_goals exact absurd h (by simp [tagOf])

theorem not_e_of_tag {v : Node} (h : 11 < tagOf v) : ∀ n, v ≠ .e n := by
  rintro n rfl
  cases n <;> simp [tagOf] at h

/-- Tags 5, 6 and 7: the nodes of three units, with two children each. -/
theorem bin_of_tag {n : NodeE} (h5 : 5 ≤ tagOf (.e n)) (h7 : tagOf (.e n) ≤ 7) : ∃ f b, Node.e n = .e (.app f b) ∨ Node.e n = .e (.lam f b) ∨ Node.e n = .e (.forallE f b) := by
  cases n <;> first | exact ⟨_, _, Or.inl rfl⟩ | exact ⟨_, _, Or.inr (Or.inl rfl)⟩ | exact ⟨_, _, Or.inr (Or.inr rfl)⟩ | (simp [tagOf] at h5 h7)

theorem big_of_tag {n : NodeE} (h : ¬ (5 ≤ tagOf (.e n) ∧ tagOf (.e n) ≤ 7)) : (Node.e n).small = false := by
  cases n <;> first | rfl | (simp [tagOf] at h)

theorem small_e_of_tag {n : NodeE} (h : tagOf (.e n) < 5) : (∃ i, n = .bvar i) ∨ (∃ i ty, n = .fvar i ty) ∨ (∃ u, n = .sort u) ∨ ∃ c ls, n = .const c ls := by
  cases n <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr (Or.inl ⟨_, _, rfl⟩) | exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)) | exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)) | (simp [tagOf] at h)

/-- The tag byte as the text holds it: a byte widened. -/
theorem tag8 (w : BitVec 32) : (BitVec.setWidth 32 (BitVec.setWidth 8 w)).toNat = w.toNat % 256 := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]; omega

/-! The comparisons of the dispatch, as numbers. -/

theorem t_ne {T c : BitVec 32} (h : (T == c) = false) : T.toNat ≠ c.toNat := fun e => by
  rw [BitVec.eq_of_toNat_eq e] at h; simp at h
theorem t_lt {T c : BitVec 32} (h : T.ult c = true) : T.toNat < c.toNat := by simpa [BitVec.ult] using h
theorem t_ge {T c : BitVec 32} (h : T.ult c = false) : c.toNat ≤ T.toNat := by simpa [BitVec.ult] using h

/-- `subl $5; cmpl $2; jbe`: 5, 6 or 7. -/
theorem t_bin {T : BitVec 32} (hT : T.toNat < 256) : (2#32).ult (T - 5#32) = false ↔ 5 ≤ T.toNat ∧ T.toNat ≤ 7 := by
  have e5 : (5#32).toNat = 5 := rfl
  have e2 : (2#32).toNat = 2 := rfl
  rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_sub, e5, e2]
  omega

/-- The units after the first store, in the form of the stepper. -/
theorem z45_of {us : List (BitVec 32)} {j a : Nat} (h : j = a) : (us.set (j + 4) 0#32).set (j + 4 + 1) 0#32 = z45 us a := by rw [h]; rfl

theorem t8_lt (w : BitVec 32) : (BitVec.setWidth 32 (BitVec.setWidth 8 w)).toNat < 256 := by rw [tag8]; exact Nat.mod_lt _ (by decide)
theorem w64 (T : BitVec 32) : (BitVec.setWidth 64 T).toNat = T.toNat := by rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := T.isLt; omega)

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- The dispatch by tag. -/
theorem r_node {k : Nat} (hk : XInfixAt codeUnresolve k) (x : UrArgs) (R : SepProp) (ra : Int64) (t : MachineData) (us bv : List (BitVec 32)) (a : Nat) :
    (cuts x R ra t).Region (capUnresolveC.Outcome 0 x R ra t) (.node us bv a) := by
  xenter hk
  obtain ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, hi⟩ := hpre
  have ha : a < us.length := by rw [hi.len]; have := hx.top; have := hx.fits; omega
  have hdl : s.regs.rdi.toBitVec.toNat < us.length := by rw [hdi]; exact ha
  have hw : WrOK s.regs.r15.toBitVec (4 * us.length) := by rw [hi.len]; exact hacc.1
  simp only [cells]
  have htg := at_unit hx hi hlt
  rw [← hdi, ← tag8] at htg
  have hT : ∀ v : Node, tagOf v < 256 := ConLecheX86.Prove.F10.B3.rd_tagOf_lt
  xrun hk
  ·
    rename_i h11
    have h := t_lt h11
    have e11 : (11#32).toNat = 11 := rfl
    rcases htg with ⟨-, h0⟩ | ⟨v, hv, hvt⟩
    · rw [show (0 : BitVec 32) = 0#32 from rfl] at h0; omega
    rw [hdi] at hv
    rw [show (0 : BitVec 32) = 0#32 from rfl] at hvt
    xcut (.other us bv a v)
    · exact ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, hi, hv, not_e_of_tag (by omega), (w64 _).trans hvt⟩
    · simp only [cells]
      xsep hm
    · omega
  ·
    rename_i h0 h11 h2
    obtain ⟨h5, h7⟩ := (t_bin (t8_lt _)).mp h2
    rcases htg with ⟨-, h0⟩ | ⟨v, hv, hvt⟩
    · rw [show (0 : BitVec 32) = 0#32 from rfl] at h0; omega
    rw [hdi] at hv
    rw [show (0 : BitVec 32) = 0#32 from rfl] at hvt
    obtain ⟨n, rfl⟩ := e_of_tag (v := v) (by omega)
    obtain ⟨f, b, hfb⟩ := bin_of_tag (n := n) (by omega) (by omega)
    xcut (.bin us bv a f b)
    · exact ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, hi, _, hv, hfb⟩
    · simp only [cells]
      xsep hm
    · omega
  ·
    rename_i h0 h11 h2
    have hn2 : ¬ (5 ≤ (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD s.regs.rdi.toBitVec.toNat 0#32))).toNat ∧ (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD s.regs.rdi.toBitVec.toNat 0#32))).toNat ≤ 7) :=
      fun h => by rw [(t_bin (t8_lt _)).mpr h] at h2; cases h2
    have hne0 := t_ne h0
    have hge := t_ge h11
    have e11 : (11#32).toNat = 11 := rfl
    have e0 : (0#32).toNat = 0 := rfl
    rcases htg with ⟨-, h0⟩ | ⟨v, hv, hvt⟩
    · rw [show (0 : BitVec 32) = 0#32 from rfl] at h0; omega
    rw [hdi] at hv
    rw [show (0 : BitVec 32) = 0#32 from rfl] at hvt
    obtain ⟨n, rfl⟩ := e_of_tag (v := v) (by omega)
    have hbig := big_of_tag (n := n) (by omega)
    have hr : 1 ≤ tagOf (.e n) ∧ tagOf (.e n) ≤ 11 ∧ ¬ (5 ≤ tagOf (.e n) ∧ tagOf (.e n) ≤ 7) := ⟨tag_pos _, by omega, by omega⟩
    clear hn2 hne0 hge e11 e0 hT
    have hsp6 := (hi.span hx hlt hv).1
    have h6 := units_ge_six_e hbig
    have hl5 : a + 5 < us.length := by rw [hi.len]; have := hx.top; have := hx.fits; omega
    have hf5 : s.regs.rdi.toBitVec.toNat + 5 < us.length := by rw [hdi]; exact hl5
    have hz := z45_of (us := us) hdi
    xrun hk
    ·
      rename_i h4
      have h4' : tagOf (.e n) = 4 := hvt.symm.trans (congrArg BitVec.toNat h4)
      obtain ⟨c, ls, rfl⟩ : ∃ c ls, n = .const c ls := by
        rcases small_e_of_tag (n := n) (by omega) with ⟨i, rfl⟩ | ⟨i, ty, rfl⟩ | ⟨u, rfl⟩ | ⟨c, ls, rfl⟩
        · exact absurd h4' (by simp [tagOf])
        · exact absurd h4' (by simp [tagOf])
        · exact absurd h4' (by simp [tagOf])
        · exact ⟨c, ls, rfl⟩
      xcut (.const us bv a c ls)
      · exact ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, hi, hv, rfl, rfl⟩
      · rw [hz] at hm
        simp only [cells]
        xsep hm
      · omega
    ·
      rename_i h4 h4'
      have h5 := t_lt h4'
      have e4 : (4#32).toNat = 4 := rfl
      xcut (.lit us bv a n)
      · exact ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, hi, hv, ⟨rfl, rfl⟩, (w64 _).trans hvt, by omega⟩
      · rw [hz] at hm
        simp only [cells]
        xsep hm
      · omega
    ·
      rename_i h4 h4' hb
      have hb' := t_lt hb
      have e2 : (2#32).toNat = 2 := rfl
      have hb2 : tagOf (.e n) < 2 := by omega
      obtain ⟨i, rfl⟩ : ∃ i, n = .bvar i := by
        rcases small_e_of_tag (n := n) (by omega) with ⟨i, rfl⟩ | ⟨i, ty, rfl⟩ | ⟨u, rfl⟩ | ⟨c, ls, rfl⟩
        · exact ⟨i, rfl⟩
        · exact absurd hb2 (by simp [tagOf])
        · exact absurd hb2 (by simp [tagOf])
        · exact absurd hb2 (by simp [tagOf])
      xcut (.bvar us bv a i)
      · exact ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, hi, hv, rfl, rfl⟩
      · rw [hz] at hm
        simp only [cells]
        xsep hm
      · omega
    ·
      rename_i h4 h4' hb hf
      have hf' : tagOf (.e n) = 2 := hvt.symm.trans (congrArg BitVec.toNat hf)
      obtain ⟨i, ty, rfl⟩ : ∃ i ty, n = .fvar i ty := by
        rcases small_e_of_tag (n := n) (by omega) with ⟨i, rfl⟩ | ⟨i, ty, rfl⟩ | ⟨u, rfl⟩ | ⟨c, ls, rfl⟩
        · exact absurd hf' (by simp [tagOf])
        · exact ⟨i, ty, rfl⟩
        · exact absurd hf' (by simp [tagOf])
        · exact absurd hf' (by simp [tagOf])
      xcut (.fvar us bv a i ty)
      · exact ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, hi, hv, rfl, rfl⟩
      · rw [hz] at hm
        simp only [cells]
        xsep hm
      · omega
    ·
      rename_i h4 h4' hb hf
      have e2 : (2#32).toNat = 2 := rfl
      have e4 : (4#32).toNat = 4 := rfl
      have t1 := t_ge h4'
      have t2 := t_ge hb
      have t3 := t_ne hf
      have t4 := t_ne h4
      obtain ⟨u, rfl⟩ : ∃ u, n = .sort u := by
        have h3 : tagOf (.e n) = 3 := by omega
        rcases small_e_of_tag (n := n) (by omega) with ⟨i, rfl⟩ | ⟨i, ty, rfl⟩ | ⟨u, rfl⟩ | ⟨c, ls, rfl⟩
        · exact absurd h3 (by simp [tagOf])
        · exact absurd h3 (by simp [tagOf])
        · exact ⟨u, rfl⟩
        · exact absurd h3 (by simp [tagOf])
      clear t1 t2 t3 t4 e2 e4
      obtain ⟨r1, r2, r3, r4⟩ := read_sort hx hi hlt hv
      have hix : (BitVec.setWidth 64 (((us.set (s.regs.rdi.toBitVec.toNat + 4) 0#32).set (s.regs.rdi.toBitVec.toNat + 4 + 1) 0#32).getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = u := by
        rw [hz, hdi]; exact ix_of r1 r3
      have hb1 : (BitVec.setWidth 64 (((us.set (s.regs.rdi.toBitVec.toNat + 4) 0#32).set (s.regs.rdi.toBitVec.toNat + 4 + 1) 0#32).getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat < us.length := by
        rw [hix]; omega
      xrun hk
      xcut (.put (z45 us a) bv a 6)
      · refine ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, z45_mid hx hi hlt hv rfl (fun _ _ h => by cases h) (hi.tab_to hx hlt hv fun i h => by cases h), (by first | trivial | rfl), ?_⟩
        refine Eq.trans ?_ (byte_sort hx.wf hx.arena hx.marks hv).symm
        rw [hix, hz, sort_val, r4]
      · rw [hz] at hm
        simp only [cells]
        xsep hm
      · omega
  ·
    rename_i h0
    have h0' : (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD s.regs.rdi.toBitVec.toNat 0#32))).toNat = 0 := congrArg BitVec.toNat h0
    rcases htg with ⟨hn, -⟩ | ⟨v, hv, hvt⟩
    · rw [hdi] at hn
      xcut (.next us bv a 1)
      · exact ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, hi.pad hx hlt hn, by first | trivial | rfl, by first | trivial | exact Nat.le_refl 1⟩
      · simp only [cells]
        xsep hm
      · omega
    · have := tag_pos v
      rw [show (0 : BitVec 32) = 0#32 from rfl] at hvt; omega

end ConLecheX86.F2.Again.Unresolve
