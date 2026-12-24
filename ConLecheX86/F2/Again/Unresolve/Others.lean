import ConLecheX86.F2.Again.Unresolve.Node
import ConLecheX86.F2.Flush.Rehash.NatLit2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.F2.Flush.Rehash

namespace ConLecheX86.F2.Again.Unresolve

/-- No node has the tag 29, and neither has a pad. -/
theorem tag_ne29 {x : UrArgs} (hx : Args x) {a : Nat} {us bv : List (BitVec 32)} (hi : Inv x a us bv) (hlt : a < x.P) : (us.getD a 0).toNat % 256 ≠ 29 := by
  rcases at_unit hx hi hlt with ⟨-, h⟩ | ⟨v, -, h⟩
  · omega
  · rw [h]
    rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_|_) <;> simp [tagOf]

section
variable {x : UrArgs} (hx : Args x) {a : Nat} {us bv : List (BitVec 32)} (hi : Inv x a us bv) (hlt : a < x.P)
include hx hi hlt

/-- Behind a node's `u` units the walk's next stop has no tag 29 (the header that is still to be written is not there). -/
theorem Mid.ne29 {u : Nat} {us' bv' : List (BitVec 32)} (hm : Mid x a u us' bv') (hp : a + u < x.P) : (us'.getD (a + u) 0).toNat % 256 ≠ 29 := by
  have hl : a < us'.length := by rw [hm.len]; have := hx.top; have := hx.fits; omega
  have h := hm.put hl (BitVec.ofNat 8 (b1 (x.us0.getD a 0))) (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)))
  have := tag_ne29 hx h hp
  have hpos := hm.pos
  rwa [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD] at this

/-- **A number's literal**, what the text reads: a short one has six units and its value in word 1; a long one has the unit `a + 6` in word 1, 29 there and its size by the length word at `a + 8`. -/
theorem read_nat {n : Nat} (hv : x.st.node? a = some (.e (.natLit n))) :
    (n < 2 ^ 64 ∧ (Node.e (.natLit n)).units = 6 ∧ u64At (z45 us a) (a + 2) = BitVec.ofNat 64 n) ∨
    (2 ^ 64 ≤ n ∧ u64At (z45 us a) (a + 2) = BitVec.ofNat 64 (a + 6) ∧ a + 9 < x.P ∧ (z45 us a).getD (a + 6) 0#32 = 29#32 ∧
      ∃ m, u64At (z45 us a) (a + 8) = BitVec.ofNat 64 m ∧ (Node.e (.natLit n)).units = 10 + 2 * m) := by
  have hsp := (hi.span hx hlt hv).1
  have h6 : 6 ≤ (Node.e (.natLit n)).units := units_ge_six_e rfl
  have ho := fun j h1 h2 h4 h5 => own_z hx hi hlt hv (j := j) h1 h2 h4 h5 (may_e (fun _ _ h => by cases h) h4 h5)
  have hw1 : u64At (z45 us a) (a + 2) = u64At x.us0 (a + 2) :=
    ConLecheX86.F2.Flush.Rehash.u64At_congr (ho _ (by omega) (by omega) (by omega) (by omega)) (ho _ (by omega) (by omega) (by omega) (by omega))
  by_cases hn : n < 2 ^ 64
  · left
    have hF : n < 2 ^ 64 → u64At x.us0 (a + 2) = BitVec.ofNat 64 n := hi.fields hx hv
    exact ⟨hn, by simp [Node.units, Node.small, Node.words, hn], hw1.trans (hF hn)⟩
  · right
    have hn' : 2 ^ 64 ≤ n := Nat.not_lt.mp hn
    obtain ⟨l1, l2⟩ := hx.pay.bigLink2 a n hv hn'
    have hnb : NatBitOK (hdrAt x.us0 a) (.e (.natLit n)) := hx.pay.natBit2 a _ hv
    have hbit : ConLecheX86.Prove.Store.fld (hdrAt x.us0 a) 11 1 = 1 := by
      have : (ConLecheX86.Prove.Store.fld (hdrAt x.us0 a) 11 1 = 1) = (2 ^ 64 ≤ n) := hnb
      rw [this]; exact hn'
    obtain ⟨hvar, -⟩ := ConLecheX86.Prove.Cap16.natlit_var rfl hnb hbit
    obtain ⟨m, hm, hu⟩ := natlit_units2 rfl hnb hbit (hx.pay.key2 a _ hv hvar)
    refine ⟨hn', hw1.trans l1, by omega, ?_, m, ?_, hu⟩
    · rw [ho _ (by omega) (by omega) (by omega) (by omega)]
      have := congrArg (BitVec.setWidth 32) l2
      apply BitVec.eq_of_toNat_eq
      have h2 := congrArg BitVec.toNat l2
      rw [toNat_u64AtU] at h2
      have e29 : (29#64).toNat = 29 := rfl
      have e29' : (29#32).toNat = 29 := rfl
      have := (x.us0.getD (a + 6) 0).isLt
      omega
    · exact (ConLecheX86.F2.Flush.Rehash.u64At_congr (ho _ (by omega) (by omega) (by omega) (by omega)) (ho _ (by omega) (by omega) (by omega) (by omega))).trans hm

/-- A word of a node that is no expression. -/
theorem own_o {v : Node} (hv : x.st.node? a = some v) (hE : ∀ n, v ≠ .e n) {j : Nat} (h1 : a ≤ j) (h2 : j < a + v.units) (h4 : j ≠ a + 4) : us.getD j 0#32 = x.us0.getD j 0 :=
  hi.own hx hlt hv h1 h2 (fun _ => hE) (fun h => by
    cases v with
    | e n => exact hE n rfl
    | l l => exact h4 h
    | n n => exact h4 h
    | ls us => exact h
    | s y => exact h
    | bs y => exact h)

/-- A level or a name: one half is made zero. -/
theorem step_one {v : Node} (hv : x.st.node? a = some v) (h : (∃ l, v = .l l) ∨ ∃ n, v = .n n) : Inv x (a + v.units) (us.set (a + 4) 0#32) bv := by
  have hsp := (hi.span hx hlt hv).1
  have h6 : 6 ≤ v.units := by
    rcases h with ⟨l, rfl⟩ | ⟨n, rfl⟩
    · exact Nat.le_of_eq (units_l l).symm
    · exact units_name n
  have hl : a + 4 < us.length := by rw [hi.len]; have := hx.top; have := hx.fits; omega
  have hf : ∀ j, FoldMay v a j ↔ j = a + 4 := by rcases h with ⟨l, rfl⟩ | ⟨n, rfl⟩ <;> exact fun j => Iff.rfl
  refine hi.other hx hlt hv (by rcases h with ⟨l, rfl⟩ | ⟨n, rfl⟩ <;> exact fun _ h => by cases h) (List.length_set ..) (fun j hj => ?_) (fun j hj => ?_)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (fun h => hj ((hf j).mpr h.symm)), ← List.getD_eq_getElem?_getD]
  · rw [(hf j).mp hj, List.getD_eq_getElem?_getD, List.getElem?_set_self hl, Option.getD_some]; rfl

/-- A level list, a string, a byte string: nothing is written. -/
theorem step_none {v : Node} (hv : x.st.node? a = some v) (h : (∃ l, v = .ls l) ∨ (∃ y, v = .s y) ∨ ∃ y, v = .bs y) : Inv x (a + v.units) us bv := by
  have hf : ∀ j, ¬ FoldMay v a j := by rcases h with ⟨l, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> exact fun j h => h
  exact hi.other hx hlt hv (by rcases h with ⟨l, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> exact fun _ h => by cases h) rfl (fun _ _ => rfl) (fun j hj => absurd hj (hf j))

end

theorem ls_of_tag {v : Node} (h : tagOf v = 21) : ∃ l, v = .ls l := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|l|(_|_|_)|_|_) <;> first | exact ⟨_, rfl⟩ | (simp [tagOf] at h)
theorem str_of_tag {v : Node} (h : tagOf v = 28) : (∃ y, v = .s y) ∨ ∃ y, v = .bs y := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|l|(_|_|_)|_|_) <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩ | (simp [tagOf] at h)
/-- The kinds with one kept half, and their sizes. -/
theorem one_of_tag {v : Node} (hE : ∀ n, v ≠ .e n) (h21 : tagOf v ≠ 21) (h28 : tagOf v ≠ 28) : ((∃ l, v = .l l) ∨ ∃ n, v = .n n) ∧ v.units = if tagOf v = 26 then 8 else 6 := by
  rcases v with (n|(_|_|_|_|_)|l|(_|_|_)|_|_) <;> first | exact absurd rfl (hE _) | exact absurd rfl h21 | exact absurd rfl h28 | exact ⟨Or.inl ⟨_, rfl⟩, rfl⟩ | exact ⟨Or.inr ⟨_, rfl⟩, rfl⟩

theorem lit_of_tag {n : NodeE} (h : 8 ≤ tagOf (.e n)) : (tagOf (.e n) = 8 ∧ ∃ t w b, n = .letE t w b) ∨ (tagOf (.e n) = 9 ∧ ∃ v, n = .natLit v) ∨ (tagOf (.e n) = 10 ∧ ∃ y, n = .strLit y) ∨
    (tagOf (.e n) = 11 ∧ ∃ sn i e, n = .proj sn i e) := by
  cases n <;> first
    | exact Or.inl ⟨rfl, _, _, _, rfl⟩ | exact Or.inr (Or.inl ⟨rfl, _, rfl⟩) | exact Or.inr (Or.inr (Or.inl ⟨rfl, _, rfl⟩)) | exact Or.inr (Or.inr (Or.inr ⟨rfl, _, _, _, rfl⟩)) | (simp [tagOf] at h)

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- A let, a projection and the literals. -/
theorem r_lit {k : Nat} (hk : XInfixAt codeUnresolve k) (x : UrArgs) (R : SepProp) (ra : Int64) (t : MachineData) (us bv : List (BitVec 32)) (a : Nat) (n : NodeE) :
    (cuts x R ra t).Region (capUnresolveC.Outcome 0 x R ra t) (.lit us bv a n) := by
  xenter hk
  obtain ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, hi, hv, ⟨hsi, hax⟩, hcx, ht8⟩ := hpre
  have hzl := z45_len us a
  have hw : WrOK s.regs.r15.toBitVec (4 * (z45 us a).length) := by rw [hzl, hi.len]; exact hacc.1
  have hcx' : (BitVec.setWidth 32 s.regs.rcx.toBitVec).toNat = tagOf (.e n) := by
    rw [BitVec.toNat_setWidth, hcx]; exact Nat.mod_eq_of_lt (by have := ConLecheX86.Prove.F10.B3.rd_tagOf_lt (.e n); omega)
  have hbig := big_of_tag (n := n) (by omega)
  have h6 := units_ge_six_e hbig
  have hsp3 := (hi.span hx hlt hv).1
  have hd2 : s.regs.rdi.toBitVec.toNat + 5 < (z45 us a).length := by rw [hdi, hzl, hi.len]; have := hx.top; have := hx.fits; omega
  have hr6 : s.regs.rdi.toBitVec + 6#64 = BitVec.ofNat 64 (a + 6) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hdi, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hr6n : (s.regs.rdi.toBitVec + 6#64).toNat = a + 6 := by
    rw [hr6, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := hx.top; have := hx.fits; have := hx.small; omega)
  simp only [cells]
  xrun hk
  ·
    rename_i h
    have h' : tagOf (.e n) = 8 := hcx'.symm.trans (congrArg BitVec.toNat h)
    obtain ⟨-, ty, w, b, rfl⟩ | ⟨h9, -⟩ | ⟨h9, -⟩ | ⟨h9, -⟩ := lit_of_tag ht8
    · xcut (.letk us bv a ty w b)
      · exact ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, hi, hv⟩
      · simp only [cells]
        xsep hm
      · omega
    all_goals omega
  ·
    rename_i h
    have h' : tagOf (.e n) = 11 := hcx'.symm.trans (congrArg BitVec.toNat h)
    obtain ⟨h9, -⟩ | ⟨h9, -⟩ | ⟨h9, -⟩ | ⟨-, sn, i, e, rfl⟩ := lit_of_tag ht8
    · omega
    · omega
    · omega
    · xcut (.proj us bv a sn i e)
      · exact ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, hi, hv⟩
      · simp only [cells]
        xsep hm
      · omega
  ·
    rename_i n8 n11 _ n9
    have n8' := t_ne n8
    have n9' := t_ne n9
    have n11' := t_ne n11
    rw [hcx'] at n8' n9' n11'
    obtain ⟨h9, -⟩ | ⟨h9, -⟩ | ⟨-, y, rfl⟩ | ⟨h9, -⟩ := lit_of_tag ht8
    · exact absurd h9 n8'
    · exact absurd h9 n9'
    · xcut (.put (z45 us a) bv a 6)
      · refine ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, z45_mid hx hi hlt hv rfl (fun _ _ h => by cases h) (hi.tab_to hx hlt hv fun i h => by cases h), hsi, ?_⟩
        refine Eq.trans ?_ (byte_str hx.wf hx.arena hx.marks hv).symm
        rw [hax]; rfl
      · simp only [cells]
        xsep hm
      · omega
    · exact absurd h9 n11'
  ·
    rename_i h h1
    have h' : tagOf (.e n) = 9 := hcx'.symm.trans (congrArg BitVec.toNat h)
    obtain ⟨h9, -⟩ | ⟨-, v, rfl⟩ | ⟨h9, -⟩ | ⟨h9, -⟩ := lit_of_tag ht8
    · omega
    · rcases read_nat hx hi hlt hv with ⟨s1, s2, s3⟩ | ⟨-, l2, -⟩
      · xcut (.put (z45 us a) bv a 6)
        · refine ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, s2 ▸ z45_mid hx hi hlt hv rfl (fun _ _ h => by cases h) (hi.tab_to hx hlt hv fun i h => by cases h), hsi, ?_⟩
          refine Eq.trans ?_ (byte_nat hx.wf hx.arena hx.marks hv).symm
          rw [hax, ite_eq_right (Nat.not_le.mpr s1)]; rfl
        · simp only [cells]
          xsep hm
        · omega
      · rw [hr6, hdi, l2] at h1; simp at h1
    · omega
    · omega
  ·
    rename_i h _ h1
    have h' : tagOf (.e n) = 9 := hcx'.symm.trans (congrArg BitVec.toNat h)
    obtain ⟨h9, -⟩ | ⟨-, v, rfl⟩ | ⟨h9, -⟩ | ⟨h9, -⟩ := lit_of_tag ht8
    · omega
    · rcases read_nat hx hi hlt hv with ⟨s1, s2, s3⟩ | ⟨-, -, l3, -⟩
      · xcut (.put (z45 us a) bv a 6)
        · refine ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, s2 ▸ z45_mid hx hi hlt hv rfl (fun _ _ h => by cases h) (hi.tab_to hx hlt hv fun i h => by cases h), hsi, ?_⟩
          refine Eq.trans ?_ (byte_nat hx.wf hx.arena hx.marks hv).symm
          rw [hax, ite_eq_right (Nat.not_le.mpr s1)]; rfl
        · simp only [cells]
          xsep hm
        · omega
      · rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, hr6n, h8] at h1; omega
    · omega
    · omega
  ·
    rename_i h h0 h1
    have h' : tagOf (.e n) = 9 := hcx'.symm.trans (congrArg BitVec.toNat h)
    have h1' : a + 6 < x.P := by rw [BitVec.ult_eq_decide, decide_eq_true_iff, hr6n, h8] at h1; exact h1
    obtain ⟨h9, -⟩ | ⟨-, v, rfl⟩ | ⟨h9, -⟩ | ⟨h9, -⟩ := lit_of_tag ht8
    · omega
    · have hb6 : (s.regs.rdi.toBitVec + 6#64).toNat < (z45 us a).length := by rw [hr6n, hzl, hi.len]; have := hx.top; have := hx.fits; omega
      have hmid := z45_mid hx hi hlt hv rfl (fun _ _ h => by cases h) (hi.tab_to hx hlt hv fun i h => by cases h)
      have hrd := read_nat hx hi hlt hv
      clear h0 h1
      xrun hk
      ·
        rename_i h29
        rcases hrd with ⟨s1, s2, s3⟩ | ⟨-, -, -, l4, -⟩
        · xcut (.put (z45 us a) bv a 6)
          · refine ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, s2 ▸ hmid, hsi, ?_⟩
            refine Eq.trans ?_ (byte_nat hx.wf hx.arena hx.marks hv).symm
            rw [hax, ite_eq_right (Nat.not_le.mpr s1)]; rfl
          · simp only [cells]
            xsep hm
          · omega
        · rw [hr6n, l4] at h29; exact absurd h29 (by decide)
      ·
        rename_i h29 _
        rcases hrd with ⟨s1, s2, s3⟩ | ⟨l1, -, l3, -, m0, l5, l6⟩
        · refine absurd ?_ (Mid.ne29 hx hi hlt hmid (by rw [s2]; exact h1'))
          have := congrArg BitVec.toNat h29
          rw [hr6n, BitVec.toNat_setWidth] at this
          rw [s2]; exact this
        · have hd9 : s.regs.rdi.toBitVec.toNat + 9 < (z45 us a).length := by rw [hdi, hzl, hi.len]; have := hx.top; have := hx.fits; omega
          have hm10 : 10 + 2 * m0 < 2 ^ 64 := by have := hx.top; have := hx.fits; have := hx.small; omega
          xrun hk
          xcut (.put (z45 us a) bv a (Node.e (.natLit v)).units)
          · refine ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, hmid, ?_, ?_⟩
            · rw [hdi, l5, l6]; exact lea10_toNat hm10
            · refine Eq.trans ?_ (byte_nat hx.wf hx.arena hx.marks hv).symm
              rw [hax, ite_eq_left l1]; rfl
          · simp only [cells]
            xsep hm
          · omega
    · omega
    · omega

set_option maxHeartbeats 4000000 in
/-- The nodes that are no expressions. -/
theorem r_other {k : Nat} (hk : XInfixAt codeUnresolve k) (x : UrArgs) (R : SepProp) (ra : Int64) (t : MachineData) (us bv : List (BitVec 32)) (a : Nat) (v : Node) :
    (cuts x R ra t).Region (capUnresolveC.Outcome 0 x R ra t) (.other us bv a v) := by
  xenter hk
  obtain ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, hi, hv, hE, hcx⟩ := hpre
  have hw : WrOK s.regs.r15.toBitVec (4 * us.length) := by rw [hi.len]; exact hacc.1
  have hcx' : (BitVec.setWidth 32 s.regs.rcx.toBitVec).toNat = tagOf v := by
    rw [BitVec.toNat_setWidth, hcx]; exact Nat.mod_eq_of_lt (by have := ConLecheX86.Prove.F10.B3.rd_tagOf_lt v; omega)
  have hsp3 := (hi.span hx hlt hv).1
  simp only [cells]
  xrun hk
  ·
    rename_i h21 h28
    have n21 := t_ne h21
    have n28 := t_ne h28
    rw [hcx'] at n21 n28
    obtain ⟨hk1, hu⟩ := one_of_tag hE n21 n28
    have hu6 : 6 ≤ v.units := by rw [hu]; split <;> omega
    have hd4 : s.regs.rdi.toBitVec.toNat + 4 < us.length := by rw [hdi, hi.len]; have := hx.top; have := hx.fits; omega
    have hst := step_one hx hi hlt hv hk1
    rw [← hdi] at hst
    clear n21 n28
    xrun hk
    ·
      rename_i h26
      have n26 := t_ne h26
      rw [hcx'] at n26
      have hu' : v.units = 6 := hu.trans (ite_eq_right n26)
      xcut (.next (us.set (s.regs.rdi.toBitVec.toNat + 4) 0#32) bv a 6)
      · refine ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, ?_, (by first | trivial | rfl), (by first | trivial | decide)⟩
        rw [hu'] at hst; rw [hdi] at hst ⊢; exact hst
      · simp only [cells]
        xsep hm
      · omega
    ·
      rename_i h26
      have n26 : tagOf v = 26 := hcx'.symm.trans (congrArg BitVec.toNat h26)
      have hu' : v.units = 8 := hu.trans (ite_eq_left n26)
      xcut (.next (us.set (s.regs.rdi.toBitVec.toNat + 4) 0#32) bv a 8)
      · refine ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, ?_, (by first | trivial | rfl), (by first | trivial | decide)⟩
        rw [hu'] at hst; rw [hdi] at hst ⊢; exact hst
      · simp only [cells]
        xsep hm
      · omega
  ·
    rename_i h
    have h' : tagOf v = 21 := hcx'.symm.trans (congrArg BitVec.toNat h)
    obtain ⟨n, w1, hu, -⟩ := llist_facts2 h' (hi.fields hx hv)
    have hst := step_none hx hi hlt hv (Or.inl (ls_of_tag h'))
    have hd3 : s.regs.rdi.toBitVec.toNat + 3 < us.length := by rw [hdi, hi.len]; have := hx.top; have := hx.fits; omega
    have hn : n + 1 < 2 ^ 64 := by have := hx.top; have := hx.fits; have := hx.small; omega
    have hw1 : u64At us (s.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 n := by
      rw [hdi]
      exact (ConLecheX86.F2.Flush.Rehash.u64At_congr (own_o hx hi hlt hv hE (by omega) (by omega) (by omega)) (own_o hx hi hlt hv hE (by omega) (by omega) (by omega))).trans w1
    xrun hk
    xcut (.next us bv a v.units)
    · refine ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, hst, ?_, Node.units_pos v⟩
      rw [hw1, hu]; exact shr1_lea4 hn (by omega)
    · simp only [cells]
      xsep hm
    · have := Node.units_pos v; omega
  ·
    rename_i h
    have h' : tagOf v = 28 := hcx'.symm.trans (congrArg BitVec.toNat h)
    obtain ⟨n, w1, hu, -⟩ := tstr_facts2 h' (hi.fields hx hv)
    have hst := step_none hx hi hlt hv (Or.inr (str_of_tag h'))
    have hd3 : s.regs.rdi.toBitVec.toNat + 3 < us.length := by rw [hdi, hi.len]; have := hx.top; have := hx.fits; omega
    have hn : n + 7 < 2 ^ 64 := by have := hx.top; have := hx.fits; have := hx.small; omega
    have hw1 : u64At us (s.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 n := by
      rw [hdi]
      exact (ConLecheX86.F2.Flush.Rehash.u64At_congr (own_o hx hi hlt hv hE (by omega) (by omega) (by omega)) (own_o hx hi hlt hv hE (by omega) (by omega) (by omega))).trans w1
    xrun hk
    xcut (.next us bv a v.units)
    · refine ⟨hx, ⟨hsp, hsaved, hdf, hkept, hacc, hrS, hdi, h8, hlt⟩, hst, ?_, Node.units_pos v⟩
      rw [hw1, hu]; exact shr3_lea4 hn (by omega)
    · simp only [cells]
      xsep hm
    · have := Node.units_pos v; omega

end ConLecheX86.F2.Again.Unresolve
