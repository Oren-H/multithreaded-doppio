import ConLecheX86.Prove.F10.HoistPXC16
import ConLecheX86.F2.Prove.F10.HoistKEndC16
import ConLecheX86.F2.Prove.F10.HoistCodeC16
import ConLecheX86.F2.Prove.F10.HoistCutsC16
import ConLecheX86.F2.Prove.F10.HoistPFC16
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F10.PartPrepTwinC16
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.F2.Prove.F10.Prep
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.Prove.F1 (GiveUpAt)

namespace ConLecheX86.F2.Prove.F10.HoistC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.HoistC16

open ConLecheX86.F2.Prove.F10.PrepTwinC16 (hoistTC hoistCK hiKeep16)

/-! ## Word arithmetic in the forms the stepper leaves -/

private theorem rac_gsK (l : List (BitVec 64)) (i j : Nat) (v d : BitVec 64) :
    (l.set i v).getD j d = if i = j ∧ j < l.length then v else l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases hl : i < l.length
    · simp [hl]
    · simp [hl]
  · simp [h]

private theorem rac_pow_predK (v : Nat) (h : 1 ≤ v) : 2 ^ v = 2 * 2 ^ (v - 1) := by
  rw [← Nat.pow_succ']; congr 1; omega

private theorem rac_sub1K (P : Nat) (h1 : 1 ≤ P) (h2 : P < 2 ^ 64) :
    BitVec.ofNat 64 P - 1#64 = BitVec.ofNat 64 (P - 1) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

private theorem rac_subK (A P : Nat) (h : P ≤ A) (hA : A < 2 ^ 64) :
    BitVec.ofNat 64 A - BitVec.ofNat 64 P = BitVec.ofNat 64 (A - P) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

private theorem rac_dblK (a : Nat) (h : a + a < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 a = BitVec.ofNat 64 (a + a) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem rac_add2K (a b : Nat) (h : a + 2 * b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b * 2#64 = BitVec.ofNat 64 (a + 2 * b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

private theorem rac_inc32K (a : Nat) (h : a + 1 < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 a) + 1#32) = BitVec.ofNat 64 (a + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem rac_sh64K (v : Nat) (h : v ≤ 31) :
    BitVec.setWidth 64 (64#32 - BitVec.setWidth 32 (BitVec.ofNat 64 v)) = BitVec.ofNat 64 (64 - v) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

private theorem rac_shr1K (v : Nat) (h1 : 1 ≤ v) (h : 2 ^ v ≤ 2 ^ 31) :
    BitVec.ofNat 64 (2 ^ v) >>> 1 = BitVec.ofNat 64 (2 ^ (v - 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have := rac_pow_predK v h1
  omega

private theorem rac_shl3K (P : Nat) (h : P < 2 ^ 60) :
    BitVec.ofNat 64 P <<< 3 = BitVec.ofNat 64 (8 * P) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

/-- A contiguous mask `(2 ^ k - 1) << lo` keeps the field `[lo, lo + k)`. -/
private theorem rac_and_maskK (z lo k : Nat) : z &&& ((2 ^ k - 1) <<< lo) = z / 2 ^ lo % 2 ^ k * 2 ^ lo := by
  rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : lo ≤ i
  · have e : lo + (i - lo) = i := by omega
    simp only [ge_iff_le, h, decide_true, Bool.true_and, e]
    exact Bool.and_comm _ _
  · simp only [ge_iff_le, h, decide_false, Bool.false_and, Bool.and_false]

/-- `andq $-8`. -/
private theorem rac_and_m8K (y : BitVec 64) :
    (y &&& 18446744073709551608#64).toNat = 8 * (y.toNat / 8) := by
  rw [BitVec.toNat_and]
  have hm : (18446744073709551608#64).toNat = (2 ^ 61 - 1) <<< 3 := by decide
  rw [hm, rac_and_maskK]
  have := y.isLt
  omega

/-- `leaq 7(,%rax,4), %r8; andq $-8, %r8` is `r8Of M`. -/
private theorem rac_r8K (M : Nat) (h : M ≤ 2 ^ 28) :
    (BitVec.ofNat 64 M * 4#64 + 7#64 &&& 18446744073709551608#64) = BitVec.ofNat 64 (r8Of M) := by
  apply BitVec.eq_of_toNat_eq
  rw [rac_and_m8K, BitVec.toNat_ofNat]
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, r8Of]
  omega

/-- The measure falls from the `cap` loop into the `vcap` loop. -/
private theorem rac_meas_vcapK (b : Nat) : 2 ^ 710 + 90 < 2 ^ 720 + (100 - b) := by
  have e : (2 : Nat) ^ 720 = 2 ^ 710 * 2 ^ 10 := by rw [← Nat.pow_add]
  have := @Nat.one_le_two_pow 710
  rw [e]; omega

/-- The frame words after the IX size loop (`pr_hoist__cap_done`): IX's mask (48), shift (56), limit (72)
and its count word (64). -/
def rac_fwLK (l : Nat) (fw : List (BitVec 64)) : List (BitVec 64) :=
  (((fw.set 6 (BitVec.ofNat 64 (2 ^ l - 1))).set 7 (BitVec.ofNat 64 (64 - l))).set 9
    (BitVec.ofNat 64 (2 ^ (l - 1)))).set 8 0

variable [XHost]

/-- `needOf` is below `2 ^ 30 + 2` under the entry checks. -/
theorem rac_needK (x : HArgs hoistV) (hmn : x.o.m ≤ x.d.n) (hn28 : x.d.n ≤ 2 ^ 28)
    (ht30 : x.d.top ≤ 2 ^ 30) : needOf x ≤ 2 ^ 30 + 2 := by
  simp only [needOf]; omega

/-- The size loop's counter is at most 31 (its invariant and `needOf`'s bound). -/
theorem rac_l31K {x : HArgs hoistV} {l : Nat} (hl10 : 10 ≤ l) (hlc : l = 10 ∨ 2 ^ (l - 1) < needOf x)
    (hneed : needOf x ≤ 2 ^ 30 + 2) : l ≤ 31 := by
  rcases hlc with rfl | hlt
  · omega
  · rcases Nat.lt_or_ge l 32 with h | h
    · omega
    · have hp : (2 : Nat) ^ 31 ≤ 2 ^ (l - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega

/-- The frame words the carve writes keep `FixA` and give `FixL`. -/
theorem rac_fwL_fixK (x : HArgs hoistV) (l : Nat) (fw : List (BitVec 64)) (hfa : FixA x fw) :
    FixA x (rac_fwLK l fw) ∧ FixL l (rac_fwLK l fw) ∧ (rac_fwLK l fw).getD 8 0 = 0 := by
  have hlen : fw.length = 79 := hfa.1
  obtain ⟨hl, e0, e1, e2, e3, e4, e32⟩ := hfa
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  all_goals try simp only [rac_fwLK, rac_gsK, List.length_set, hlen, Nat.reduceEqDiff, Nat.reduceLT,
    false_and, and_false, true_and, and_true, ↓reduceIte]
  all_goals first | rfl | assumption

/-! ## The region of the IX size loop -/

set_option maxHeartbeats 4000000 in
theorem r_capK {k : Nat} (hk : XInfixAt code k) (x : HArgs hoistV) (R : SepProp) (ra : Int64)
    (t : MachineData) (fw : List (BitVec 64)) :
    (cuts x R ra t).Region (hoistTC.Outcome 664 x R ra t) (.cap fw) := by
  have hx34 : hxOf x ≤ 2 ^ 34 := hx34_of x
  xenter hk
  obtain ⟨hcom, hfa, hrax, hrdx, l, hl10, hlc, hrsi, hrdi⟩ := hpre
  have hcom' := hcom
  obtain ⟨hsp, h14, h15, hdf, hkept, hsr, hsw, hargs, hacc, hm6, hmn, hn28, ht30⟩ := hcom'
  have hS : WrOK s.regs.r14.toBitVec 4096 := hacc.1.1
  have hlen : fw.length = 79 := hfa.1
  have hneed : needOf x ≤ 2 ^ 30 + 2 := rac_needK x hmn hn28 ht30
  have hl31 : l ≤ 31 := rac_l31K hl10 hlc hneed
  have h2l : (2 : Nat) ^ l ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) hl31
  have hr8le : r8Of x.o.m ≤ 2 ^ 30 := by simp only [r8Of]; omega
  have hdiN : s.regs.rdi.toBitVec.toNat = l := by
    rw [hrdi]; simp only [BitVec.toNat_ofNat]; omega
  have e6 : s.regs.rsi.toBitVec - 1#64 = BitVec.ofNat 64 (2 ^ l - 1) := by
    rw [hrsi]; exact rac_sub1K _ Nat.one_le_two_pow (by omega)
  have e7 : BitVec.setWidth 64 (64#32 - BitVec.setWidth 32 s.regs.rdi.toBitVec) =
      BitVec.ofNat 64 (64 - l) := by
    rw [hrdi]; exact rac_sh64K l (by omega)
  have e9 : s.regs.rsi.toBitVec >>> 1 = BitVec.ofNat 64 (2 ^ (l - 1)) := by
    rw [hrsi]; exact rac_shr1K l (by omega) h2l
  have e3 : s.regs.rsi.toBitVec <<< 3 = BitVec.ofNat 64 (8 * 2 ^ l) := by
    rw [hrsi]; exact rac_shl3K _ (by omega)
  have e8 : (s.regs.rax.toBitVec * 4#64 + 7#64 &&& 18446744073709551608#64) =
      BitVec.ofNat 64 (r8Of x.o.m) := by
    rw [hrax]; exact rac_r8K x.o.m (by omega)
  have hr9 : s.regs.rsi.toBitVec <<< 3 +
      (s.regs.rax.toBitVec * 4#64 + 7#64 &&& 18446744073709551608#64) * 2#64 =
      BitVec.ofNat 64 (8 * 2 ^ l + 2 * r8Of x.o.m) := by
    rw [e3, e8]; exact rac_add2K _ _ (by omega)
  simp only [fr, bodyU, HCells]
  xrun hk
  ·
    rename_i hult
    rw [hrsi, hrdx] at hult
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hult
    have hlt : 2 ^ l < needOf x := by omega
    have hl30 : l ≤ 30 := by
      rcases Nat.lt_or_ge l 31 with h | h
      · omega
      · have hp : (2 : Nat) ^ 31 ≤ 2 ^ l := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    have h2l30 : (2 : Nat) ^ l ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hl30
    have hpw : (2 : Nat) ^ (l + 1) = 2 ^ l + 2 ^ l := by rw [Nat.pow_succ]; omega
    have hrsi' : s.regs.rsi.toBitVec + s.regs.rsi.toBitVec = BitVec.ofNat 64 (2 ^ (l + 1)) := by
      rw [hrsi, rac_dblK _ (by omega), hpw]
    have hrdi' : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec + 1#32) =
        BitVec.ofNat 64 (l + 1) := by
      rw [hrdi, rac_inc32K _ (by omega)]
    xcut (.cap fw)
    · refine ⟨hcom, hfa, hrax, hrdx, l + 1, by omega, Or.inr ?_, hrsi', hrdi'⟩
      rw [Nat.add_sub_cancel]; exact hlt
    · simp only [fr, bodyU, HCells]
      xsep hm
    · rw [hrdi', hdiN]
      simp only [BitVec.toNat_ofNat]
      omega
  ·
    xend; exact hoist_endK (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by hgive_mem hm)
  ·
    xend; exact hoist_endK (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by hgive_mem hm)
  ·
    rename_i hjae _ _ _ _ _ hja hjb
    rw [hrsi, hrdx] at hjae
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt] at hjae
    rw [Nat.mod_eq_of_lt (show needOf x < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 2 ^ l < 2 ^ 64 by omega)] at hjae
    have hge : needOf x ≤ 2 ^ l := hjae
    rw [hr9] at hja
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt,
      Nat.reducePow] at hja
    have hxe : (hiOf x).hx = hxOf x := rfl
    have hle34 : 8 * 2 ^ l + 2 * r8Of x.o.m ≤ hxOf x := by omega
    have hr10 : BitVec.ofNat 64 (hxOf x) - BitVec.ofNat 64 (8 * 2 ^ l + 2 * r8Of x.o.m) =
        BitVec.ofNat 64 (r10Of x l) := by
      simp only [r10Of]
      exact rac_subK _ _ hle34 (by omega)
    rw [hr9, hr10] at hjb
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt,
      Nat.reducePow, Nat.reduceMod] at hjb
    have hr10le : r10Of x l ≤ 2 ^ 34 := by simp only [r10Of]; omega
    have h16k : 16384 ≤ r10Of x l := by omega
    obtain ⟨hfaL, hflL, hf8L⟩ := rac_fwL_fixK x l fw hfa
    xcut (.vcap l (rac_fwLK l fw))
    · refine ⟨hcom, hfaL, hflL, hf8L, ⟨hl10, hl31, hge⟩, hrax, e3, e8, hle34, h16k, ?_, 10,
        by omega, by omega, Or.inl rfl, rfl, rfl⟩
      rw [hr9]; exact hr10
    · rw [e6, e7, e9] at hm
      simp only [fr, rac_fwLK, bodyU, HCells]
      xsep hm
    · exact rac_meas_vcapK _

end ConLecheX86.F2.Prove.F10.HoistC16
