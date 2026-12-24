import ConLecheX86.Hand.Lx.PoolInternCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open ConLecheX86.Prove.F5c (u32Of)

namespace ConLecheX86.Hand.Lx.PoolIntern

/-! ## Arithmetic of the addresses -/

theorem ap_off_eq (B x : BitVec 64) : B + x - B = x := by rw [BitVec.add_comm, BitVec.add_sub_cancel]

theorem ap_add_toNat {x y : BitVec 64} {a b : Nat} (hx : x.toNat = a) (hy : y.toNat = b) (h : a + b < 2 ^ 64) :
    (x + y).toNat = a + b := by
  rw [BitVec.toNat_add_of_lt (by rw [hx, hy]; exact h), hx, hy]

theorem ap_mul4_toNat {x : BitVec 64} {a : Nat} (hx : x.toNat = a) (h : a < 2 ^ 60) : (x * 4#64).toNat = 4 * a := by
  rw [BitVec.toNat_mul_of_lt (by rw [hx]; simp only [BitVec.toNat_ofNat]; omega), hx]
  simp only [BitVec.toNat_ofNat]; omega

theorem ap_lit_toNat {c : Nat} (h : c < 2 ^ 64) : (BitVec.ofNat 64 c).toNat = c := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem ap_ult_t {x y : BitVec 64} (h : x.ult y = true) : x.toNat < y.toNat := by
  simpa [BitVec.ult_eq_decide] using h

theorem ap_ult_f {x y : BitVec 64} (h : x.ult y = false) : y.toNat ≤ x.toNat := by
  simp only [BitVec.ult_eq_decide, decide_eq_false_iff_not] at h; omega

/-- Two 4-byte steps cannot both have a zero low half. -/
theorem ap_low_succ {x : BitVec 64} (h : x.setWidth 32 = 0#32) : (x + 4#64).setWidth 32 ≠ 0#32 := by
  intro h'
  have e1 := congrArg BitVec.toNat h
  have e2 := congrArg BitVec.toNat h'
  rw [BitVec.toNat_setWidth] at e1 e2
  rw [BitVec.toNat_add] at e2
  simp only [BitVec.toNat_ofNat] at e1 e2
  have := x.isLt
  omega

theorem ap_sw32 {x : BitVec 64} {c : Nat} (hx : x.toNat = c) :
    BitVec.setWidth 32 x = BitVec.ofNat 32 c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hx]

/-! ## The pool after the stores -/

theorem ap_length_hdr (ws : List (BitVec 64)) (j4 r n : Nat) : (hdr ws j4 r n).length = ws.length := by
  unfold hdr; rw [length_wr32, length_wr32, List.length_set]

theorem ap_length_cpy (ws : List (BitVec 64)) (r : Nat) (ks : List Handle) :
    ∀ i, (cpy ws r ks i).length = ws.length
  | 0 => rfl
  | i + 1 => by rw [cpy, length_wr32, ap_length_cpy ws r ks i]

theorem ap_start0 {pb : BitVec 64} {pws : List (BitVec 64)} (h : PoolOK pb pws) :
    bumpOf pws ≤ start0 pws ∧ 262152 ≤ start0 pws ∧ start0 pws ≤ 16711680 ∧ start0 pws % 4 = 0 := by
  obtain ⟨-, hb, -⟩ := h
  simp only [poolRec0, poolLimit] at hb
  have e0 : poolRec0 = 262152 := rfl
  unfold start0
  by_cases h0 : bumpOf pws = 0
  · rw [if_pos h0]; omega
  · rw [if_neg h0]; omega

/-! ## The record appended -/

theorem gn_ite_t {α : Sort _} {c : Prop} [Decidable c] {x y : α} (h : c) : (if c then x else y) = x := by
  simp only [h, ↓reduceIte]

theorem gn_ite_f {α : Sort _} {c : Prop} [Decidable c] {x y : α} (h : ¬c) : (if c then x else y) = y := by
  simp only [h, ↓reduceIte]

/-- A u32 cell after a 4-byte store at the 4-aligned byte `off`. -/
theorem gn_u32Of_wr32' (ws : List (BitVec 64)) (off c : Nat) (v : BitVec 32) (h4 : off % 4 = 0)
    (hl : off / 8 < ws.length) :
    u32Of (wr32 ws off v) c = if c = off / 4 then v.toNat else u32Of ws c := by
  have h := u32Of_wr32 ws (off / 4) c v (by omega)
  have e : 4 * (off / 4) = off := by omega
  rw [e] at h
  exact h

theorem gn_length_cpy (ws : List (BitVec 64)) (r : Nat) (ks : List Handle) (i : Nat) :
    (cpy ws r ks i).length = ws.length := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [cpy, length_wr32, ih]

theorem gn_length_hdr (ws : List (BitVec 64)) (j4 r n : Nat) : (hdr ws j4 r n).length = ws.length := by
  simp only [hdr, length_wr32, List.length_set]

theorem gn_bumpOf_cpy (ws : List (BitVec 64)) {r : Nat} (ks : List Handle) (i : Nat) (h : 4 ≤ r) :
    bumpOf (cpy ws r ks i) = bumpOf ws := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [cpy]; rw [bumpOf_wr32 _ _ (by omega), ih]

theorem gn_bumpOf_hdr (ws : List (BitVec 64)) {j4 r n : Nat} (h8 : 8 ≤ r) (hl : 0 < ws.length)
    (hb : r + 4 + 4 * n < 2 ^ 64) : bumpOf (hdr ws j4 r n) = r + 4 + 4 * n := by
  simp only [hdr]
  rw [bumpOf_wr32 _ _ (by omega), bumpOf_wr32 _ _ h8, bumpOf_set0 _ _ hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]

/-- The u32 cells after the copy of the first `i` names at byte `r + 4`. -/
theorem gn_u32Of_cpy (ws : List (BitVec 64)) {r : Nat} (ks : List Handle) (c : Nat) (h4 : r % 4 = 0) :
    ∀ i, r + 4 + 4 * i ≤ 8 * ws.length →
      u32Of (cpy ws r ks i) c =
        if r / 4 + 1 ≤ c ∧ c < r / 4 + 1 + i then ks.getD (c - (r / 4 + 1)) 0 % 2 ^ 32 else u32Of ws c := by
  intro i
  induction i with
  | zero =>
    intro _
    simp only [cpy]
    rw [gn_ite_f (by omega)]
  | succ i ih =>
    intro hl
    simp only [cpy]
    rw [gn_u32Of_wr32' _ _ _ _ (by omega) (by rw [gn_length_cpy]; omega), ih (by omega)]
    by_cases hc : c = (r + 4 + 4 * i) / 4
    · have hci : c - (r / 4 + 1) = i := by omega
      rw [gn_ite_t hc,
        gn_ite_t (by omega : r / 4 + 1 ≤ c ∧ c < r / 4 + 1 + (i + 1)), BitVec.toNat_ofNat, hci]
    · rw [gn_ite_f hc]
      by_cases ha : r / 4 + 1 ≤ c ∧ c < r / 4 + 1 + i
      · rw [gn_ite_t ha,
          gn_ite_t (by omega : r / 4 + 1 ≤ c ∧ c < r / 4 + 1 + (i + 1))]
      · rw [gn_ite_f ha,
          gn_ite_f (by omega : ¬(r / 4 + 1 ≤ c ∧ c < r / 4 + 1 + (i + 1)))]

/-- The u32 cells `c ≥ 2` after the header stores. -/
theorem gn_u32Of_hdr (ws : List (BitVec 64)) {j4 r n c : Nat} (hJ : J4 j4) (h4 : r % 4 = 0) (hl : r / 8 < ws.length)
    (hj : (8 + j4) / 8 < ws.length) (hc : 2 ≤ c) (hrn : r < 2 ^ 32) (hn : n < 2 ^ 32) :
    u32Of (hdr ws j4 r n) c = if c = 2 + j4 / 4 then r else if c = r / 4 then n else u32Of ws c := by
  have hj4 := hJ.1
  have e : (8 + j4) / 4 = 2 + j4 / 4 := by omega
  simp only [hdr]
  rw [gn_u32Of_wr32' _ _ _ _ (by omega) (by rw [length_wr32, List.length_set]; exact hj),
    gn_u32Of_wr32' _ _ _ _ h4 (by rw [List.length_set]; exact hl), u32Of_set0 _ _ hc, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrn, Nat.mod_eq_of_lt hn, e]

/-- **The record appended**: after the header stores and the copy of the `n` names at byte `r` (from the start,
4-aligned, fitting, with a nonzero low half of its names' address), the pool grew, is well formed and holds the
names `ks` at the u32 cell `r / 4 + 1`. -/
theorem got_new {pb : BitVec 64} {pws : List (BitVec 64)} {n j4 r : Nat} {ks : List Handle}
    (hpok : PoolOK pb pws) (hJ : J4 j4) (hs0 : start0 pws ≤ r) (h4 : r % 4 = 0)
    (hfit : r + 4 + 4 * n ≤ poolLimit) (hlow : (pb + BitVec.ofNat 64 (r + 4)).setWidth 32 ≠ 0#32)
    (hn32 : n < 2 ^ 32) (hkl : ks.length = n) (hk32 : ∀ i, i < n → ks.getD i 0 < 2 ^ 32) :
    PoolGot pb pws (cpy (hdr pws j4 r n) r ks n) n ks (r / 4 + 1) := by
  obtain ⟨hlen, hb, hidx⟩ := hpok
  have hlen' : pws.length = 2097152 := hlen
  have hfit' : r + 4 + 4 * n ≤ 16711680 := hfit
  have hJ' := hJ
  obtain ⟨hj4, hj4l⟩ := hJ'
  have hr0 : poolRec0 ≤ r ∧ bumpOf pws ≤ r := by
    unfold start0 at hs0
    by_cases h0 : bumpOf pws = 0
    · rw [gn_ite_t h0] at hs0
      exact ⟨hs0, by omega⟩
    · rw [gn_ite_f h0] at hs0
      rcases hb with h | ⟨h1, _, _⟩
      · exact absurd h h0
      · exact ⟨Nat.le_trans h1 hs0, hs0⟩
  have hr0' : 262152 ≤ r := hr0.1
  have hbr : bumpOf pws ≤ r := hr0.2
  have hlenH : (hdr pws j4 r n).length = 2097152 := by rw [gn_length_hdr]; exact hlen'
  have hlenW : (cpy (hdr pws j4 r n) r ks n).length = 2097152 := by rw [gn_length_cpy]; exact hlenH
  have hbW : bumpOf (cpy (hdr pws j4 r n) r ks n) = r + 4 + 4 * n := by
    rw [gn_bumpOf_cpy _ _ _ (by omega), gn_bumpOf_hdr _ (by omega) (by omega) (by omega)]
  have hW : ∀ c, 2 ≤ c → u32Of (cpy (hdr pws j4 r n) r ks n) c =
      if r / 4 + 1 ≤ c ∧ c < r / 4 + 1 + n then ks.getD (c - (r / 4 + 1)) 0 % 2 ^ 32 else
        if c = 2 + j4 / 4 then r else if c = r / 4 then n else u32Of pws c := by
    intro c hc
    rw [gn_u32Of_cpy _ _ _ h4 n (by rw [hlenH]; omega),
      gn_u32Of_hdr _ hJ h4 (by omega) (by omega) hc (by omega) hn32]
  have hold : ∀ c, 2 ≤ c → c < r / 4 → c ≠ 2 + j4 / 4 → u32Of (cpy (hdr pws j4 r n) r ks n) c = u32Of pws c := by
    intro c hc hcr hcj
    rw [hW c hc, gn_ite_f (by omega), gn_ite_f hcj,
      gn_ite_f (by omega)]
  have hidxW : u32Of (cpy (hdr pws j4 r n) r ks n) (2 + j4 / 4) = r := by
    rw [hW _ (by omega), gn_ite_f (by omega), gn_ite_t rfl]
  have hrecW : recN (cpy (hdr pws j4 r n) r ks n) r = n := by
    show u32Of _ (r / 4) = n
    rw [hW _ (by omega), gn_ite_f (by omega), gn_ite_f (by omega),
      gn_ite_t rfl]
  have hnm : ∀ m, m < n → u32Of (cpy (hdr pws j4 r n) r ks n) (r / 4 + 1 + m) = ks.getD m 0 := by
    intro m hm
    have e : r / 4 + 1 + m - (r / 4 + 1) = m := by omega
    rw [hW _ (by omega), gn_ite_t (by omega), e, Nat.mod_eq_of_lt (hk32 m hm)]
  have hrecOK : RecOK pb (cpy (hdr pws j4 r n) r ks n) (bumpOf (cpy (hdr pws j4 r n) r ks n)) r := by
    refine ⟨hr0.1, h4, ?_, hlow⟩
    have := hrecW
    have := hbW
    omega
  have e : 4 * (r / 4 + 1 - 1) = r := by omega
  refine ⟨⟨by rw [hlenW, hlen'], by omega, ?_⟩, ⟨hlenW, Or.inr ⟨?_, ?_, ?_⟩, ?_⟩, by omega, by rw [e]; exact hrecOK,
    by rw [e]; exact hrecW, ?_⟩
  ·
    intro c hc1 hc2
    have hc1' : 262152 ≤ 4 * c := hc1
    exact hold c (by omega) (by omega) (by omega)
  · show 262152 ≤ bumpOf (cpy (hdr pws j4 r n) r ks n)
    omega
  · show bumpOf (cpy (hdr pws j4 r n) r ks n) ≤ 16711680
    omega
  · omega
  ·
    intro i hi
    have hi' : i < 65536 := hi
    by_cases hij : i = j4 / 4
    · right
      show RecOK pb _ _ (u32Of _ (2 + i))
      rw [hij, hidxW]
      exact hrecOK
    · have hci : u32Of (cpy (hdr pws j4 r n) r ks n) (2 + i) = u32Of pws (2 + i) :=
        hold _ (by omega) (by omega) (by omega)
      show u32Of _ (2 + i) = 0 ∨ RecOK pb _ _ (u32Of _ (2 + i))
      rw [hci]
      rcases hidx i hi with h0 | ⟨ho0, ho4, hob, hol⟩
      · left; exact h0
      · right
        have ho0' : 262152 ≤ idxCell pws i := ho0
        have hrn : recN (cpy (hdr pws j4 r n) r ks n) (idxCell pws i) = recN pws (idxCell pws i) := by
          show u32Of _ (idxCell pws i / 4) = u32Of pws (idxCell pws i / 4)
          exact hold _ (by omega) (by omega) (by omega)
        refine ⟨ho0, ho4, ?_, ?_⟩
        · change idxCell pws i + 4 + 4 * recN (cpy (hdr pws j4 r n) r ks n) (idxCell pws i) ≤
            bumpOf (cpy (hdr pws j4 r n) r ks n)
          rw [hrn]; omega
        · exact hol
  ·
    apply List.ext_getElem
    · simp [namesAt, hkl]
    · intro j h1 h2
      simp only [namesAt, List.getElem_map, List.getElem_range]
      have hj : j < n := by simp [namesAt] at h1; exact h1
      rw [hnm j hj]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- A 4-byte store below word `j` leaves word `j`. -/
theorem far_wr32 (ws : List (BitVec 64)) {off j : Nat} (v : BitVec 32) (h : off / 8 < j) :
    (wr32 ws off v).getD j 0#64 = ws.getD j 0#64 := by
  unfold wr32; exact getD_set_ne64 (by omega)

/-- **The words behind the records after an append**: as before. -/
theorem far_new {pws : List (BitVec 64)} {n j4 r : Nat} {ks : List Handle} (hJ : J4 j4)
    (hfit : r + 4 + 4 * n ≤ 16711680) (hr : 8 ≤ r) : FarSame pws (cpy (hdr pws j4 r n) r ks n) := by
  intro j hj
  have hj' : 16711680 ≤ 8 * j := hj
  obtain ⟨-, hj4⟩ := hJ
  have hc : ∀ i, i ≤ n → (cpy (hdr pws j4 r n) r ks i).getD j 0#64 = (hdr pws j4 r n).getD j 0#64 := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih => intro hi; rw [cpy, far_wr32 _ _ (by omega), ih (by omega)]
  rw [hc n (Nat.le_refl _)]
  unfold hdr
  rw [far_wr32 _ _ (by omega), far_wr32 _ _ (by omega), getD_set_ne64 (by omega)]

theorem ap_pool (S lxb : BitVec 64) (W : List (BitVec 64)) (F : SepProp) :
    pm S lxb W F = (poolBase lxb ↦₆₄* W) ∗ (((S + 3632#64) ↦₆₄ lxb) ∗ F) := by
  unfold pm; rw [sepConj_assoc, sepConj_left_comm]

/-! ## The pool's accesses with the memory folded -/

theorem apRdW0 {S lxb ea : BitVec 64} {W : List (BitVec 64)} {F : SepProp} (hea : ea = poolBase lxb)
    (hl : 0 < W.length) : MemRd (Satisfies (pm S lxb W F)) ea .W64 (W.getD 0 0#64) := by
  rw [ap_pool]; exact rdW0 (entails_refl _) hea hl

theorem apWrW0 {S lxb ea : BitVec 64} {W : List (BitVec 64)} {F : SepProp} {v : BitVec 64}
    (hea : ea = poolBase lxb) (hl : 0 < W.length) :
    MemWr (Satisfies (pm S lxb W F)) ea .W64 v (Satisfies (pm S lxb (W.set 0 v) F)) := by
  rw [ap_pool, ap_pool]; exact wrW0 (entails_refl _) hea hl

theorem apWrAt {S lxb ea : BitVec 64} {W : List (BitVec 64)} {F : SepProp} {off : Nat} {v : BitVec 32}
    (hea : (ea - poolBase lxb).toNat = off) (h4 : off % 4 = 0) (hm : off / 8 < W.length) :
    MemWr (Satisfies (pm S lxb W F)) ea .W32 v (Satisfies (pm S lxb (wr32 W off v) F)) := by
  have h := wrCell (P := pm S lxb W F) (F := ((S + 3632#64) ↦₆₄ lxb) ∗ F) (v := v) (m := off / 4)
    (by rw [ap_pool]; exact entails_refl _) (by rw [hea]; omega) (by omega)
  rw [show 4 * (off / 4) = off by omega, ← ap_pool] at h
  exact h

variable [XHost]

section regions

variable {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k) (a : PIA) (hf : Facts a)
  (hdx : a.t.regs.rdx.toBitVec.toNat = a.n)
include hk hf hdx

theorem r_npnew (j4 : Nat) : (cuts a).Region (post a) (.npnew j4) := by
  xenter hk
  obtain ⟨hK, hrbx, hr8, hJ⟩ := hpre
  obtain ⟨hn1, hn32, hkl, hk32, hpok, hrdS, hwrP, hks⟩ := hf
  have hlen : a.pws.length = 2097152 := hpok.1
  have hok0 : RdOK s.regs.rbx.toBitVec 8 :=
    RdOK.within_wr hwrP (by rw [hrbx, BitVec.sub_self]; simp [poolBytes])
  refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro (a := s.regs.rbx.toBitVec) (w := .W64)
    (v := a.pws.getD 0 0#64) (apRdW0 hrbx (by omega)) (fun hrd0 => ?_)
  xrun hk stops ["inst_lparams_x__npnote", "inst_lparams_x__npfull"]
  ·
    rename_i hc
    have hb : bumpOf a.pws ≠ 0 := by
      intro h
      have h0 : a.pws.getD 0 0#64 = 0#64 := BitVec.eq_of_toNat_eq (by unfold bumpOf at h; rw [h]; rfl)
      rw [h0] at hc
      exact absurd hc (by decide)
    xcut (.npb j4 (start0 a.pws) false)
    · exact ⟨hK, hrbx, hr8, hJ, rfl, by unfold start0; rw [if_neg hb]; rfl, fun h => h.elim⟩
    · exact hm
    · decide
  ·
    rename_i hc
    have hb : bumpOf a.pws = 0 := by unfold bumpOf; rw [hc]; rfl
    xcut (.npb j4 (start0 a.pws) false)
    · exact ⟨hK, hrbx, hr8, hJ, rfl, by unfold start0; rw [if_pos hb], fun h => h.elim⟩
    · exact hm
    · decide

theorem r_npb (j4 b0 : Nat) (sk : Bool) : (cuts a).Region (post a) (.npb j4 b0 sk) := by
  xenter hk
  obtain ⟨hK, hrbx, hr8, hJ, hb0, hr9, hsk⟩ := hpre
  obtain ⟨hn1, hn32, hkl, hk32, hpok, hrdS, hwrP, hks⟩ := hf
  have hlen : a.pws.length = 2097152 := hpok.1
  obtain ⟨hs0a, hs0b, hs0c, hs0d⟩ := ap_start0 hpok
  have e14 : s.regs.r14 = a.t.regs.r14 := hK.2.2.2.2.2.2.2.2.1
  have hdxs : s.regs.rdx.toBitVec.toNat = a.n := by rw [hK.2.2.1]; exact hdx
  have hR : b0 ≤ s.regs.r9.toBitVec.toNat ∧ s.regs.r9.toBitVec.toNat ≤ b0 + 4 ∧
      s.regs.r9.toBitVec.toNat % 4 = 0 := by
    rw [hr9]; cases sk <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
  have hax : s.regs.rbx.toBitVec + s.regs.r9.toBitVec + 4#64 =
      poolBase a.lxb + BitVec.ofNat 64 (s.regs.r9.toBitVec.toNat + 4) := by
    rw [hrbx, BitVec.add_assoc]
    congr 1
  xrun hk stops ["inst_lparams_x__npnote", "inst_lparams_x__npfull"]
  ·
    rename_i hz
    rw [hax] at hz
    cases sk
    · have hR0 : s.regs.r9.toBitVec.toNat = b0 := by simpa using hr9
      xcut (.npb j4 b0 true)
      · refine ⟨hK, hrbx, hr8, hJ, hb0, ?_, fun _ => ?_⟩
        · rw [ap_add_toNat rfl (ap_lit_toNat (c := 4) (by omega)) (by omega), hR0]; simp
        · rw [← hR0]; exact hz
      · exact hm
      · decide
    · exfalso
      have hR4 : s.regs.r9.toBitVec.toNat = b0 + 4 := by simpa using hr9
      have h1 := hsk rfl
      have e : poolBase a.lxb + BitVec.ofNat 64 (s.regs.r9.toBitVec.toNat + 4) =
          poolBase a.lxb + BitVec.ofNat 64 (b0 + 4) + 4#64 := by
        rw [BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        rw [ap_add_toNat (ap_lit_toNat (by omega)) (ap_lit_toNat (c := 4) (by omega)) (by omega),
          ap_lit_toNat (by omega), hR4]
      rw [e] at hz
      exact ap_low_succ h1 hz
  ·
    xend
    have hm' : Satisfies (pm a.t.regs.r14.toBitVec a.lxb a.pws a.F) m := by rw [← e14]; exact hm
    exact Or.inr ⟨rfl, hK, hm'⟩
  ·
    rename_i hz hnf
    have hnf' := ap_ult_f hnf
    have hv10 : (s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 4#64 + 4#64).toNat =
        s.regs.r9.toBitVec.toNat + 4 * a.n + 4 := by
      rw [ap_add_toNat (ap_add_toNat rfl (ap_mul4_toNat hdxs (by omega)) (by omega)) (ap_lit_toNat (c := 4)
        (by omega)) (by omega)]
    rw [hv10] at hnf'
    simp only [BitVec.toNat_ofNat] at hnf'
    have hw1 := apWrW0 (S := s.regs.r14.toBitVec) (W := a.pws) (F := a.F)
      (v := s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 4#64 + 4#64) hrbx (by omega)
    have hwk1 : WrOK s.regs.rbx.toBitVec 8 := WrOK.within hwrP (by rw [hrbx, BitVec.sub_self]; simp [poolBytes])
    have hea2 : (s.regs.rbx.toBitVec + s.regs.r9.toBitVec - poolBase a.lxb).toNat = s.regs.r9.toBitVec.toNat := by
      rw [hrbx, ap_off_eq]
    have hw2 := apWrAt (S := s.regs.r14.toBitVec) (F := a.F)
      (W := a.pws.set 0 (s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 4#64 + 4#64))
      (v := BitVec.setWidth 32 s.regs.rdx.toBitVec) hea2 hR.2.2 (by rw [List.length_set]; omega)
    have hwk2 : WrOK (s.regs.rbx.toBitVec + s.regs.r9.toBitVec) 4 :=
      WrOK.within hwrP (by rw [hea2]; simp only [poolBytes]; omega)
    have hea3 : (s.regs.rbx.toBitVec + s.regs.r8.toBitVec + 8#64 - poolBase a.lxb).toNat = 8 + j4 := by
      rw [hrbx, BitVec.add_assoc, ap_off_eq, ap_add_toNat hr8 (ap_lit_toNat (c := 8) (by omega))
        (by have := hJ.2; omega)]
      omega
    have hw3 := apWrAt (S := s.regs.r14.toBitVec) (F := a.F)
      (W := wr32 (a.pws.set 0 (s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 4#64 + 4#64)) s.regs.r9.toBitVec.toNat
        (BitVec.setWidth 32 s.regs.rdx.toBitVec))
      (v := BitVec.setWidth 32 s.regs.r9.toBitVec) hea3 (by have := hJ.1; omega)
      (by rw [length_wr32, List.length_set]; have := hJ.2; omega)
    have hwk3 : WrOK (s.regs.rbx.toBitVec + s.regs.r8.toBitVec + 8#64) 4 :=
      WrOK.within hwrP (by rw [hea3]; simp only [poolBytes]; have := hJ.2; omega)
    have hv10eq : s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 4#64 + 4#64 =
        BitVec.ofNat 64 (s.regs.r9.toBitVec.toNat + 4 + 4 * a.n) := by
      apply BitVec.eq_of_toNat_eq
      rw [hv10, ap_lit_toNat (by omega)]
      omega
    have hedx : BitVec.setWidth 32 s.regs.rdx.toBitVec = BitVec.ofNat 32 a.n := ap_sw32 hdxs
    have her9 : BitVec.setWidth 32 s.regs.r9.toBitVec = BitVec.ofNat 32 s.regs.r9.toBitVec.toNat :=
      ap_sw32 rfl
    have hMW : a.n < MW := Nat.lt_trans hn32 (by decide)
    xrun hk stops ["inst_lparams_x__npnote", "inst_lparams_x__npfull"]
    xcut (.npcp j4 s.regs.r9.toBitVec.toNat 0)
    · refine ⟨hK, hrbx, hr8, hJ, ⟨by omega, by omega, hR.2.2, by simp only [poolLimit]; omega, ?_⟩, hax, ?_⟩
      · rw [← hax]
        intro h
        rw [h] at hz
        exact absurd hz (by decide)
      · exact ⟨trivial, by omega⟩
    · rw [hv10eq, hedx, her9] at hm
      exact hm
    · cases sk <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem r_npcp (j4 r i : Nat) : (cuts a).Region (post a) (.npcp j4 r i) := by
  xenter hk
  obtain ⟨hK, hrbx, hr8, hJ, hnew, hrax, hr9, hi⟩ := hpre
  obtain ⟨hn1, hn32, hkl, hk32, hpok, hrdS, hwrP, hks⟩ := hf
  have hlen : a.pws.length = 2097152 := hpok.1
  obtain ⟨hn0, hn1', hn4, hnfit, hnlow⟩ := id hnew
  obtain ⟨hs0a, hs0b, hs0c, hs0d⟩ := ap_start0 hpok
  have hnfit' : r + 4 + 4 * a.n ≤ 16711680 := hnfit
  have e14 : s.regs.r14 = a.t.regs.r14 := hK.2.2.2.2.2.2.2.2.1
  have hdxs : s.regs.rdx.toBitVec.toNat = a.n := by rw [hK.2.2.1]; exact hdx
  have hokK : RdOK (s.regs.rdi.toBitVec + s.regs.r9.toBitVec * 4#64) 4 := by
    rw [hK.1]; exact (hks emp i _ hi hr9).1
  refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro (a := s.regs.rdi.toBitVec + s.regs.r9.toBitVec * 4#64)
    (w := .W32) (v := BitVec.ofNat 32 (a.ks.getD i 0))
    (by rw [hK.1]; exact (hks (((s.regs.r14.toBitVec + 3632#64) ↦₆₄ a.lxb) ∗
      (poolBase a.lxb ↦₆₄* cpy (hdr a.pws j4 r a.n) r a.ks i)) i _ hi hr9).2) (fun hrdK => ?_)
  have hWl : (cpy (hdr a.pws j4 r a.n) r a.ks i).length = 2097152 := by
    rw [ap_length_cpy, ap_length_hdr, hlen]
  have heaW : (s.regs.rax.toBitVec + s.regs.r9.toBitVec * 4#64 - poolBase a.lxb).toNat = r + 4 + 4 * i := by
    rw [hrax, BitVec.add_assoc, ap_off_eq, ap_add_toNat (ap_lit_toNat (c := r + 4) (by omega))
      (ap_mul4_toNat hr9 (by omega)) (by omega)]
  have hwk : WrOK (s.regs.rax.toBitVec + s.regs.r9.toBitVec * 4#64) 4 :=
    WrOK.within hwrP (by rw [heaW]; simp only [poolBytes]; omega)
  have hw' := apWrAt (S := s.regs.r14.toBitVec) (F := a.F) (W := cpy (hdr a.pws j4 r a.n) r a.ks i)
    (v := BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 (a.ks.getD i 0)))) heaW (by omega)
    (by rw [hWl]; omega)
  xnorm_at hw'
  xrun hk stops ["inst_lparams_x__npnote", "inst_lparams_x__npfull"]
  ·
    rename_i hc
    have hc' := ap_ult_t hc
    rw [ap_add_toNat hr9 (ap_lit_toNat (c := 1) (by omega)) (by omega), hdxs] at hc'
    xcut (.npcp j4 r (i + 1))
    · exact ⟨hK, hrbx, hr8, hJ, hnew, hrax, ap_add_toNat hr9 (ap_lit_toNat (c := 1) (by omega)) (by omega), hc'⟩
    · exact hm
    · omega
  ·
    rename_i hc
    have hc' := ap_ult_f hc
    rw [ap_add_toNat hr9 (ap_lit_toNat (c := 1) (by omega)) (by omega), hdxs] at hc'
    have hin : i + 1 = a.n := by omega
    xend
    have hcp : cpy (hdr a.pws j4 r a.n) r a.ks a.n = cpy (hdr a.pws j4 r a.n) r a.ks (i + 1) := by rw [hin]
    have hm' : Satisfies (pm a.t.regs.r14.toBitVec a.lxb (cpy (hdr a.pws j4 r a.n) r a.ks a.n) a.F) m := by
      rw [← e14, hcp]; exact hm
    refine Or.inl ⟨rfl, hK, _, r / 4 + 1, got_new hpok hJ hn0 hn4 hnfit hnlow hn32 hkl hk32,
      far_new hJ hnfit' (by omega), ?_, hm'⟩
    show s.regs.rax.toBitVec = _
    rw [hrax, show 4 * (r / 4 + 1) = r + 4 by omega]

end regions

end ConLecheX86.Hand.Lx.PoolIntern
