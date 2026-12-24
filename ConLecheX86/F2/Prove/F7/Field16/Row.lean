import ConLecheX86.F2.Prove.F7.Field16.Steps
import ConLecheX86.F2.Prove.F7.ProjFieldMask

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC

namespace ConLecheX86.F2.Prove.F7.ProjField16
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F7.ProjField
open ConLecheX86.F2.Prove.F7.DefeqLazy (kc_split)
open ConLecheX86.F2.Prove.F7.Mask (maskC MaskMeets YBelow)

/-- A small count less one, in a 32-bit register. -/
theorem count32 {r : BitVec 64} {i : Nat} (h : r.toNat = i + 1) (hi : i < 2 ^ 31) : (BitVec.setWidth 64 (BitVec.setWidth 32 r - 1#32)).toNat = i := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_setWidth, h, BitVec.toNat_ofNat]
  omega

/-- A row of at most six numbers below 16 and its stop bit take 25 bits. -/
theorem packR_lt {r : List Nat} (hl : r.length ≤ 6) (hr : ∀ j ∈ r, j < 16) : packR r < 2 ^ 32 := by
  have h : ∀ r : List Nat, (∀ j ∈ r, j < 16) → packR r < 2 * 16 ^ r.length := by
    intro r
    induction r with
    | nil => intro _; decide
    | cons j r ih =>
      intro hr
      have h1 := hr j (by simp)
      have h2 := ih fun j hj => hr j (by simp [hj])
      rw [packR_cons, List.length_cons, Nat.pow_succ]; omega
  have h1 := h r hr
  have h2 : 16 ^ r.length ≤ 16 ^ 6 := Nat.pow_le_pow_right (by decide) hl
  have h3 : (16 : Nat) ^ 6 = 2 ^ 24 := by decide
  omega

/-- **The stop bit over the row's 24 bits**, as the text puts it: `C` is the count, `A` the row's number. -/
theorem stop_bits {A C : BitVec 32} {y c : Nat} (hA : A.toNat = y) (hC : C.toNat = c) (hc : c ≤ 6) (hz : y % 2 ^ 24 < 2 ^ (4 * c)) :
    (BitVec.setWidth 64 (1#32 <<< ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (C <<< 2))).toNat &&& 31) ||| (A &&& 16777215#32))).toNat = y % 2 ^ 24 + 2 ^ (4 * c) := by
  have h1 : (BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (C <<< 2))).toNat = 4 * c := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, hC, Nat.shiftLeft_eq]; omega
  have h2 : 4 * c &&& 31 = 4 * c := by
    rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have h3 : (1#32 <<< (4 * c)).toNat = 2 ^ (4 * c) := by
    have : 2 ^ (4 * c) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.one_mul]
    exact Nat.mod_eq_of_lt (by omega)
  have h4 : (A &&& 16777215#32).toNat = y % 2 ^ 24 := by
    rw [BitVec.toNat_and, hA, show (16777215#32 : BitVec 32).toNat = 2 ^ 24 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have h5 := Nat.two_pow_add_eq_or_of_lt hz 1
  rw [Nat.mul_one] at h5
  rw [ProjField.zx32, h1, h2, BitVec.toNat_or, h3, h4, ← h5, Nat.add_comm]

section Regions

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)
variable {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs V PA) (ha hb : Nat) (as bs : List Handle) (R : SepProp) (ra : Int64) (t : MachineData)
include hk

set_option maxHeartbeats 4000000 in
/-- One step along the two spines. -/
theorem r_bitw (hwf : x.σ.store.WF) (q : Pf) (g : Sf V) (w j i a b : Nat) (r : List Nat) :
    (cutsF V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.bitw q g w j i a b r) := by
  xenter hk
  obtain ⟨hA, h13, hl, hbp, hr6, hrow, hj, hi1, hax, hcx, hdx, hle, hDa, hDb, hM⟩ := hpre
  obtain ⟨hP, hc, hfw, hbx⟩ := hA
  have hP0 := hP
  obtain ⟨hrsp, hdf, hkept, hr14, hr15, h14, h15, h12, hal, hlim, harea, hrr, hww, hlo, hφn, hφt, hφx, hrep, hacc, hG, hX, hpk⟩ := hP0
  have hok := hrep.1
  have hcap : g.xi.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  obtain ⟨f1, a1, hDa', -, hca, hza, -⟩ := hDa.units (m := q.m + j + 1 + i) hwf (by omega) hX hok
  obtain ⟨f2, a2, hDb', -, hcb, hzb, -⟩ := hDb.units (m := q.m + j + 1 + i) hwf (by have := hc.2.1; omega) hX hok
  have hB : RdOK s.regs.r15.toBitVec (4 * g.xi.img.us.length) := by rw [h15]; exact hP.kacc.1.2.1
  have hi1 : s.regs.rcx.toBitVec.toNat + 1 < g.xi.img.us.length := by omega
  have hi2 : s.regs.rdx.toBitVec.toNat + 1 < g.xi.img.us.length := by omega
  rw [← hcx] at hza
  rw [← hdx] at hzb
  have hc4 := hc.2.2.2
  have hax1 := count32 hax (by omega)
  simp only [MemS]
  rw [kc_split, ← h15]
  xrun hk
  ·
    rename_i h1
    have hi0 : 1 ≤ i := by
      rcases Nat.eq_zero_or_pos i with rfl | h
      · rw [show BitVec.setWidth 32 s.regs.rax.toBitVec = 1#32 from BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, hax]; rfl), beq_self_eq_true] at h1
        cases h1
      · exact h
    xcut (.bitw q g w j i f1 f2 r)
    · exact ⟨⟨hP.same, hc, hfw, hbx⟩, h13, hl, hbp, by omega, hrow, hj, hi0, hax1, hza, hzb, by omega, hDa', hDb', hM⟩
    · simp only [MemS]; rw [kc_split, ← h15]; xsep hm
    · exact Nat.lt_succ_self _
  ·
    rename_i h1
    have hi0 : i = 0 := by
      have := congrArg BitVec.toNat h1
      rw [BitVec.toNat_setWidth, hax] at this
      simp only [BitVec.toNat_ofNat] at this
      omega
    subst hi0
    xcut (.bitat q g w j f1 f2 r)
    · exact ⟨⟨hP.same, hc, hfw, hbx⟩, h13, hl, hbp, by omega, hrow, hj, hza, hzb, hDa', hDb', hM⟩
    · simp only [MemS]; rw [kc_split, ← h15]; xsep hm
    · exact Nat.lt_succ_of_le (Nat.le_refl _)

set_option maxHeartbeats 8000000 in
theorem r_bit (q : Pf) (g : Sf V) (w : Nat) (r : List Nat) (hla : LiveE x.σ.store x.a.a) (hlb : LiveE x.σ.store x.a.b)
    (haa : Red.appArgsAccS x.σ.store x.a.a [] = some as) (hab : Red.appArgsAccS x.σ.store x.a.b [] = some bs) (hwf : x.σ.store.WF) :
    (cutsF V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.bit q g w r) := by
  xenter hk
  obtain ⟨hA, h13, hl, hbp, hr6, hrow, hM⟩ := hpre
  obtain ⟨hP, hc, hfw, hbx⟩ := hA
  have hP0 := hP
  obtain ⟨hrsp, hdf, hkept, hr14, hr15, h14, h15, h12, hal, hlim, harea, hrr, hww, hlo, hφn, hφt, hφx, hrep, hacc, hG, hX, hpk⟩ := hP0
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hwf
  have hc2 := hc.2.1
  have hc4 := hc.2.2.2
  have hpl : packR r < 2 ^ 32 := packR_lt hr6 fun j hj => by have := hrow j hj; omega
  simp only [MemS, Fr]
  xstep 3
  ·
    rename_i h1
    have hr0 : r = [] := by
      refine packR_one.mp ?_
      have := congrArg BitVec.toNat h1
      rw [BitVec.toNat_setWidth, hbp, Nat.mod_eq_of_lt hpl] at this
      exact this
    subst hr0
    xcut (.yes q g)
    · exact ⟨hP.same, by rw [hM]; exact bit_nil⟩
    · simp only [MemS, Fr]; xsep hm
    · exact (by decide : 3 < 2 ^ 18 + 64 * 0)
  rename_i h1
  obtain ⟨j, r, rfl⟩ : ∃ j r', r = j :: r' := by
    cases r with
    | nil =>
      rw [show BitVec.setWidth 32 s.regs.rbp.toBitVec = 1#32 from BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, hbp]; rfl), beq_self_eq_true] at h1
      cases h1
    | cons j r' => exact ⟨j, r', rfl⟩
  have hj : j < as.length - q.m := hrow j (by simp)
  have hr6' : r.length + 1 ≤ 6 := hr6
  obtain ⟨hp1, hp2⟩ := packR_step (r := r) (show j < 16 by omega)
  have hTa : Down V x as (q.m + j + 1 + (as.length - q.m - 1 - j)) x.a.a :=
    ⟨hla, by rw [show q.m + j + 1 + (as.length - q.m - 1 - j) = as.length by omega, List.take_length]; exact haa⟩
  have hTb : Down V x bs (q.m + j + 1 + (as.length - q.m - 1 - j)) x.a.b :=
    ⟨hlb, by rw [show q.m + j + 1 + (as.length - q.m - 1 - j) = bs.length by omega, List.take_length]; exact hab⟩
  have hf15 : (BitVec.setWidth 32 s.regs.rbp.toBitVec &&& 15#32).toNat = j := (first_bits hbp hpl).trans hp1
  have hE : (BitVec.setWidth 32 g.fw - 1#32 - (BitVec.setWidth 32 s.regs.rbp.toBitVec &&& 15#32)).toNat = as.length - q.m - 1 - j := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, hf15, hfw.1, BitVec.toNat_ofNat]; omega
  have hE64 : (BitVec.setWidth 64 (BitVec.setWidth 32 g.fw - 1#32 - (BitVec.setWidth 32 s.regs.rbp.toBitVec &&& 15#32))).toNat = as.length - q.m - 1 - j := (ProjField.zx32 _).trans hE
  have hR : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec >>> 4)).toNat = packR r := by
    rw [ProjField.zx32, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, hbp, Nat.mod_eq_of_lt hpl, Nat.shiftRight_eq_div_pow]; exact hp2
  have hcx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = x.a.a := (ProjField.zx32 _).trans (tops_lo hbx ha32)
  have hdx : (s.regs.rbx.toBitVec >>> 32).toNat = x.a.b := tops_hi hbx ha32
  have hrow' : ∀ j ∈ r, j < as.length - q.m := fun i hi => hrow i (by simp [hi])
  clear hf15
  xrun hk
  ·
    rename_i h2
    have h3 : as.length - q.m - 1 - j = 0 := by rw [← hE, h2]; rfl
    rw [h3] at hTa hTb
    xcut (.bitat q g w j x.a.a x.a.b r)
    · exact ⟨⟨hP.same, hc, hfw, hbx⟩, h13, hl, hR, by omega, hrow', hj, hcx, hdx, hTa, hTb, hM⟩
    · simp only [MemS, Fr]; xsep hm
    · show 2 ^ 18 + 64 * r.length + 2 < 2 ^ 18 + 64 * (r.length + 1)
      omega
  ·
    rename_i h2
    have h3 : 1 ≤ as.length - q.m - 1 - j := by
      rcases Nat.eq_zero_or_pos (as.length - q.m - 1 - j) with h | h
      · rw [show BitVec.setWidth 32 g.fw - 1#32 - (BitVec.setWidth 32 s.regs.rbp.toBitVec &&& 15#32) = 0#32 from BitVec.eq_of_toNat_eq (by rw [hE, h]; rfl), beq_self_eq_true] at h2
        cases h2
      · exact h
    xcut (.bitw q g w j (as.length - q.m - 1 - j) x.a.a x.a.b r)
    · exact ⟨⟨hP.same, hc, hfw, hbx⟩, h13, hl, hR, by omega, hrow', hj, h3, hE64, hcx, hdx, by omega, hTa, hTb, hM⟩
    · simp only [MemS, Fr]; xsep hm
    · show 2 ^ 18 + 64 * r.length + 2 + (as.length - q.m - 1 - j) < 2 ^ 18 + 64 * (r.length + 1)
      omega

set_option maxHeartbeats 8000000 in
theorem r_bitat (hdq : (defeqC V K n).Meets 0 (Kraken.Labels.label! "defeq")) (hwf : x.σ.store.WF) (q : Pf) (g : Sf V) (w j a b : Nat) (r : List Nat) :
    (cutsF V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.bitat q g w j a b r) := by
  xenter hk
  obtain ⟨hA, h13, hl, hbp, hr6, hrow, hj, hcx, hdx, hDa, hDb, hM⟩ := hpre
  obtain ⟨hP, hc, hfw, hbx⟩ := hA
  have hP0 := hP
  obtain ⟨hrsp, hdf, hkept, hr14, hr15, h14, h15, h12, hal, hlim, harea, hrr, hww, hlo, hφn, hφt, hφx, hrep, hacc, hG, hX, hpk⟩ := hP0
  have hok := hrep.1
  have hcap : g.xi.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  have hc2 := hc.2.1
  obtain ⟨f1, u, -, hua, hca, -, hz1, hy1, hlu, hu32⟩ := hDa.units (m := q.m + j) hwf (by omega) hX hok
  obtain ⟨f2, v, -, hvb, hcb, -, hz2, hy2, hlv, hv32⟩ := hDb.units (m := q.m + j) hwf (by omega) hX hok
  have hzip := pair_get hua hvb
  have hB : RdOK s.regs.r15.toBitVec (4 * g.xi.img.us.length) := by rw [h15]; exact hP.kacc.1.2.1
  have hi1 : s.regs.rcx.toBitVec.toNat + 2 < g.xi.img.us.length := by omega
  have hi2 : s.regs.rdx.toBitVec.toNat + 2 < g.xi.img.us.length := by omega
  have hw32 : w < 2 ^ 32 := hl.lt32 hok.wf
  rw [← hcx] at hz1 hy1
  rw [← hdx] at hz2 hy2
  simp only [MemS]
  rw [kc_split, ← h15]
  xrun hk
  ·
    rename_i h1
    have huv : u = v := by rw [← hy1, ← hy2, h1]
    subst huv
    xcut (.bit q g w r)
    · exact ⟨⟨hP.same, hc, hfw, hbx⟩, h13, hl, hbp, by omega, hrow, by rw [hM]; exact bit_eq hzip⟩
    · simp only [MemS]; rw [kc_split, ← h15]; xsep hm
    · show 2 ^ 18 + 64 * r.length < 2 ^ 18 + 64 * r.length + 2
      omega
  rename_i h1
  have hne : u ≠ v := by
    rintro rfl
    rw [BitVec.eq_of_toNat_eq (hy1.trans hy2.symm), beq_self_eq_true] at h1
    cases h1
  xcallK hdq with (ConLecheX86.F2.Prove.F7.KArgs.next V x g.xi g.σ g.φ (⟨u, v, x.a.d⟩ : HHD)) (frame := F1)
  case hmem =>
    simp only [KAt]
    rw [kc_split, ← h15]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨hz1, hz2, h12, hlu, hlv⟩
  case hrep => exact hrep
  case hn => exact hφn
  case htop => exact hφt
  case hlo => exact hlo
  case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; have : cStackSlack = 331776 := rfl; omega
  case hacc => exact hP.kacc
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' hr14 hr15 hkept (by xanyL hm')))
  case hret =>
  intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpk1
  have hrx : s1.regs.rax.toBitVec.toNat = v1.toNat := hres1
  have hP1 := hP.step hrep1 hgeo1 hext1 hφ1 hpk1
  simp only [KAt]
  xrun hk
  ·
    rename_i hz
    have hr : v1 = true := by
      cases v1 with
      | true => rfl
      | false =>
        rw [show BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 from BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, hrx]; rfl)] at hz
        exact absurd hz (by decide)
    subst hr
    xcut (.bit q { g with σ := σ1, xi := x1, φ := φ1 } w r)
    · exact ⟨⟨hP1.same, hc, hfw, hbx⟩, h13, hl.ext hext1, hbp, by omega, hrow, by rw [hM]; exact bit_yes hzip hne hm1⟩
    · simp only [MemS]; xsep hm
    · show 2 ^ 18 + 64 * r.length < 2 ^ 18 + 64 * r.length + 2
      omega
  ·
    rename_i hz
    have hr : v1 = false := by
      cases v1 with
      | false => rfl
      | true =>
        have := congrArg BitVec.toNat hz
        rw [BitVec.toNat_setWidth, hrx] at this
        exact absurd this (by decide)
    subst hr
    xcut (.two q { g with σ := σ1, xi := x1, φ := φ1 } w w)
    · exact ⟨⟨hP1.same, hc, hfw, hbx⟩, zx h13 hw32, h13, hl.ext hext1, hl.ext hext1, by rw [hM]; exact bit_no hzip hne hm1⟩
    · simp only [MemS]; xsep hm
    · show 2 ^ 17 < 2 ^ 18 + 64 * r.length + 2
      omega

set_option maxHeartbeats 8000000 in
omit V x in
/-- The mask is asked; its row gets the stop bit. -/
theorem r_mask (W : KView) (x : KArgs (KView.withEnv W) PA) {nk : Nat} (hnk : nk + 56 ≤ cStackSlack) (hmk : MaskMeets (KView.withEnv W) nk) (q : Pf) (g : Sf (KView.withEnv W)) (w : Nat) :
    (cutsF (KView.withEnv W) K n x ha hb as bs R ra t).Region ((fieldC (KView.withEnv W) K n).Outcome 0 x R ra t) (.mask q g w) := by
  xenter hk
  obtain ⟨hA, h13, hbp, hl, hM⟩ := hpre
  obtain ⟨hP, hc, hfw, hbx⟩ := hA
  have hP0 := hP
  obtain ⟨hrsp, hdf, hkept, hr14, hr15, h14, h15, h12, hal, hlim, harea, hrr, hww, hlo, hφn, hφt, hφx, hrep, hacc, hG, hX, hpk⟩ := hP0
  have h32 := hl.lt32 hrep.1.wf
  simp only [Handle] at h32
  have hsl : cStackSlack = 331776 := rfl
  have henv := @id (ConLecheX86.F2.Prove.Env.EnvRep g.σ.store x.fe g.xi.img g.xi.env) hrep.2.2.1.rep
  have hovl : x.fe.ovl.length = g.xi.env.n := henv.ovl_len
  have hWr : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hP.kacc.1.1
  have hc2 := hc.2.1
  have hc3 := hc.2.2.1
  have hc4 := hc.2.2.2
  have hlen : ((as.drop q.m).zip (bs.drop q.m)).length = as.length - q.m := by
    rw [List.length_zip, List.length_drop, List.length_drop, ← hc2, Nat.min_self]
  have hMn : (BitVec.setWidth 64 (BitVec.setWidth 32 g.fw)).toNat = as.length - q.m := (ProjField.zx32 _).trans hfw.1
  have hback : ∀ {m' : DataMem}, (m' ⊨ Fr ra t g.fw s.regs.rsp.toBitVec ∗ ((KCells (KView.withEnv W) x.S x.B g.xi ∗ KnotWords x.S x.lim g.φ x.e ∗
      memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) → (m' ⊨ MemS (KView.withEnv W) x R ra t g s.regs.rsp.toBitVec) := fun h => h
  simp only [MemS, Fr, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
  rw [show (KView.withEnv W).envCells x.S x.B g.xi.env = Env.EnvCells x.S g.xi.env from rfl]
  simp only [Env.EnvCells]
  rw [← h14]
  xrun hk
  ·
    rename_i h0
    have he : x.e = true := by
      cases h : x.e with
      | true => rfl
      | false => rw [h] at h0; exact absurd h0 (by decide)
    xcut (.two q g w w)
    · exact ⟨⟨hP.same, hc, hfw, hbx⟩, hbp, h13, hl, hl, by rw [hM]; exact mask_off (by rw [he]; rfl)⟩
    · simp only [MemS, Fr, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [show (KView.withEnv W).envCells x.S x.B g.xi.env = Env.EnvCells x.S g.xi.env from rfl]
      simp only [Env.EnvCells]
      rw [← h14]
      xsep hm
  ·
    rename_i _ h0
    have hne : x.fe.ovl.isEmpty = false := by
      cases h : x.fe.ovl with
      | cons c l => rfl
      | nil =>
        rw [h] at hovl
        rw [show g.xi.env.n = 0 from hovl.symm] at h0
        exact absurd h0 (by decide)
    xcut (.two q g w w)
    · exact ⟨⟨hP.same, hc, hfw, hbx⟩, hbp, h13, hl, hl, by rw [hM]; exact mask_off (by rw [hne, Bool.not_false, Bool.or_true])⟩
    · simp only [MemS, Fr, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [show (KView.withEnv W).envCells x.S x.B g.xi.env = Env.EnvCells x.S g.xi.env from rfl]
      simp only [Env.EnvCells]
      rw [← h14]
      xsep hm
  rename_i h0 h1
  have he : x.e = false := by
    cases h : x.e with
    | false => rfl
    | true => rw [h] at h0; exact absurd h0 (by decide)
  have hon : (x.e || !x.fe.ovl.isEmpty) = false := by
    have h2 : g.xi.env.n = 0 := by
      have h3 := congrArg BitVec.toNat h1
      have h4 : g.xi.env.n < 2 ^ 64 := Nat.lt_of_le_of_lt henv.n_le (by decide)
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h4] at h3
    rw [he, List.eq_nil_of_length_eq_zero (hovl.trans h2)]; rfl
  clear h0 h1
  xcallK (hmk (as.length - q.m) (by omega) (by omega)) with (ConLecheX86.F2.Prove.F7.KArgs.next (KView.withEnv W) x g.xi g.σ g.φ (w : Handle)) (frame := F1)
  case hmem =>
    simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
    rw [show (KView.withEnv W).envCells x.S x.B g.xi.env = Env.EnvCells x.S g.xi.env from rfl]
    simp only [Env.EnvCells]
    rw [← h14]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx h13 h32, hMn, hl⟩
  case hrep => exact hrep
  case hn => exact hφt
  case htop => exact hφt
  case hlo => exact hlo
  case hneed => show x.lo.toNat + nk + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hP.kacc
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' hr14 hr15 hkept (by xanyL hm')))
  case hret =>
  intro s1 y σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpk1
  obtain ⟨hrx, hy32, hyb⟩ := hres1
  have hP2 := hP.step hrep1 hgeo1 hext1 hφ1 hpk1
  simp only [KAt]
  have hcnt : (BitVec.setWidth 32 s1.regs.rax.toBitVec >>> 24 &&& 7#32).toNat = y / 2 ^ 24 % 8 := count_bits hrx hy32
  xrun hk
  ·
    rename_i h7
    rw [h7] at hcnt
    xcut (.two q { g with σ := σ1, xi := x1, φ := φ1 } w w)
    · exact ⟨⟨hP2.same, hc, hfw, hbx⟩, hbp, h13, hl.ext hext1, hl.ext hext1, by
        rw [hM]; exact mask_none hon (by rw [hlen]; exact hm1) (Mask.rowR_seven.mpr hcnt.symm)⟩
    · simp only [MemS, Fr]; xsep hm
  ·
    have h7 := ‹(BitVec.setWidth 32 s1.regs.rax.toBitVec >>> 24 &&& 7#32 == 7#32) = false›
    obtain ⟨r, hr⟩ : ∃ r, ConLecheX86.Link.rowR y = some r := by
      cases h : ConLecheX86.Link.rowR y with
      | some r => exact ⟨r, rfl⟩
      | none =>
        rw [Mask.rowR_seven.mp h] at hcnt
        rw [show BitVec.setWidth 32 s1.regs.rax.toBitVec >>> 24 &&& 7#32 = 7#32 from BitVec.eq_of_toNat_eq hcnt] at h7
        exact absurd h7 (by decide)
    obtain ⟨hl1, hl6, hlM, -⟩ := hyb.row hr
    obtain ⟨hpk1, hpk2⟩ := pack_row hr (hyb.top hr)
    have hA32 : (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = y := by
      have h : s1.regs.rax.toBitVec.toNat = y := hrx
      rw [BitVec.toNat_setWidth, h]; exact Nat.mod_eq_of_lt hy32
    have hst := stop_bits hA32 (hcnt.trans hl1.symm) hl6 hpk2
    rw [hpk1] at hst
    xcut (.bit q { g with σ := σ1, xi := x1, φ := φ1 } w r)
    · exact ⟨⟨hP2.same, hc, hfw, hbx⟩, h13, hl.ext hext1, hst, hl6, hlM, by rw [hM]; exact mask_some hon (by rw [hlen]; exact hm1) hr⟩
    · simp only [MemS, Fr]; xsep hm
    · show 2 ^ 18 + 64 * r.length < 2 ^ 19
      omega

end Regions

end ConLecheX86.F2.Prove.F7.ProjField16
