import ConLecheX86.Prove.F10.HoistPXC16
import ConLecheX86.F2.Prove.F10.HoistKEndC16
import ConLecheX86.F2.Prove.F10.HoistCodeC16
import ConLecheX86.F2.Prove.F10.HoistCutsC16
import ConLecheX86.F2.Prove.F10.HoistPFC16
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Prove.F10.PartPrepTwinC16
import ConLecheX86.F2.Store.Views2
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

/-! ## The vcap loop and the carve -/

section
variable [XHost]

def rb_fwCK (x : HArgs hoistV) (g : Geo) (fw : List (BitVec 64)) : List (BitVec 64) :=
  ((((((((((((((fw.set 11 (BitVec.ofNat 64 (2 ^ g.vlg - 1))).set 12 (BitVec.ofNat 64 (64 - g.vlg))).set 13
    (BitVec.ofNat 64 (2 ^ (g.vlg - 1)))).set 17 (BitVec.ofNat 64 (R0Of x g))).set 5 (hiOf x).hb).set 14
    (aT x g)).set 15 (aO x g)).set 10 (aV x g)).set 16 (aS x g)).set 78 (aE x g)).set 18 0).set 19 0).set 20
    0).set 21 0).set 22 0

end

private theorem rb_sub1K (P : Nat) (h1 : 1 ≤ P) (h2 : P < 2 ^ 64) :
    BitVec.ofNat 64 P - 1#64 = BitVec.ofNat 64 (P - 1) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia

private theorem rb_sh64K (v : Nat) (h : v ≤ 26) :
    BitVec.setWidth 64 (64#32 - BitVec.setWidth 32 (BitVec.ofNat 64 v)) = BitVec.ofNat 64 (64 - v) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia

private theorem rb_powK (v : Nat) (h : v ≤ 26) : 2 ^ v ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) h

private theorem rb_pow_posK (v : Nat) : 1 ≤ 2 ^ v := Nat.one_le_two_pow

private theorem rb_pow_predK (v : Nat) (h : 1 ≤ v) : 2 ^ v = 2 * 2 ^ (v - 1) := by
  rw [← Nat.pow_succ']; congr 1; lia

private theorem rb_shr1K (v : Nat) (h1 : 1 ≤ v) (h : v ≤ 26) :
    BitVec.ofNat 64 (2 ^ v) >>> 1 = BitVec.ofNat 64 (2 ^ (v - 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have := rb_pow_predK v h1
  have := rb_powK v h
  lia

private theorem rb_shl3K (P : Nat) (h : P < 2 ^ 60) : BitVec.ofNat 64 P <<< 3 = BitVec.ofNat 64 (8 * P) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; lia

private theorem rb_shl5K (P : Nat) (h : P < 2 ^ 58) : BitVec.ofNat 64 P <<< 5 = BitVec.ofNat 64 (32 * P) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; lia

private theorem rb_roomK (A P : Nat) (h : P ≤ A) (hA : A < 2 ^ 64) :
    (BitVec.ofNat 64 A - BitVec.ofNat 64 P) >>> 2 = BitVec.ofNat 64 ((A - P) / 4) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  lia

private theorem rb_a1K (hb : BitVec 64) (a : Nat) : BitVec.ofNat 64 a + hb = hb + BitVec.ofNat 64 a :=
  BitVec.add_comm _ _

private theorem rb_a2K (hb : BitVec 64) (a b : Nat) :
    BitVec.ofNat 64 b + (BitVec.ofNat 64 a + hb) = hb + BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia

private theorem rb_a3K (hb : BitVec 64) (a b : Nat) :
    BitVec.ofNat 64 b + (BitVec.ofNat 64 b + (BitVec.ofNat 64 a + hb)) = hb + BitVec.ofNat 64 (a + 2 * b) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia

private theorem rb_a4K (hb : BitVec 64) (a b c : Nat) :
    BitVec.ofNat 64 c + (BitVec.ofNat 64 b + (BitVec.ofNat 64 b + (BitVec.ofNat 64 a + hb))) =
      hb + BitVec.ofNat 64 (a + 2 * b + c) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia

private theorem rb_a5K (hb : BitVec 64) (a b c d : Nat) :
    BitVec.ofNat 64 c + (BitVec.ofNat 64 b + (BitVec.ofNat 64 b + (BitVec.ofNat 64 a + hb))) +
      BitVec.ofNat 64 d * 4#64 = hb + BitVec.ofNat 64 (a + 2 * b + c + 4 * d) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia

private theorem rb_r8_4K (M : Nat) : r8Of M % 4 = 0 := by unfold r8Of; lia

private theorem rb_gsK (l : List (BitVec 64)) (i j : Nat) (v d : BitVec 64) :
    (l.set i v).getD j d = if i = j ∧ j < l.length then v else l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases hl : i < l.length
    · simp [hl]
    · simp [hl]
  · simp [h]

private theorem rb_measK (b : Nat) : 2 ^ 700 + 16 < 2 ^ 710 + (100 - b) := by
  have e : (2 : Nat) ^ 710 = 2 ^ 700 * 2 ^ 10 := by rw [← Nat.pow_add]
  have := @Nat.one_le_two_pow 700
  rw [e]; lia

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_vcapK {k : Nat} (hk : XInfixAt code k) (x : HArgs hoistV) (R : SepProp) (ra : Int64)
    (t : MachineData) (lg : Nat) (fw : List (BitVec 64)) :
    (cuts x R ra t).Region (hoistTC.Outcome 664 x R ra t) (.vcap lg fw) := by
  have hx34 : hxOf x ≤ 2 ^ 34 := hx34_of x
  xenter hk
  obtain ⟨hcom, hfa, hfl, hf8, hgl, hax, hsi, hr8, hle, h16k, hr10, v, hv10, hv26, hvr, hcx, hdi⟩ := hpre
  have hcom' := hcom
  obtain ⟨hsp, h14, h15, hdf, hkept, hrd, hwr, hargs, hacc, hm6, hmn, hn28, ht30⟩ := hcom'
  have hfa' := hfa
  obtain ⟨hlen, hf0, hf1, hf2, hf3, hf4, hf32⟩ := hfa'
  have hS : WrOK s.regs.r14.toBitVec 4096 := hacc.1.1
  have hpv := rb_powK v hv26
  have hpv1 := rb_pow_posK v
  have hr10le : r10Of x lg ≤ hxOf x := by unfold r10Of; lia
  have h8v : 8 * 2 ^ v ≤ r10Of x lg := by
    rcases hvr with h | h
    · subst h; lia
    · have := rb_pow_predK v (by lia); lia
  simp only [fr, bodyU, StoreCells2, DeclCells, OrderCells, HCells]
  xrun hk
  ·
    rename_i hne _ _ hnja
    have hv26' : v ≠ 26 := by
      rintro rfl; rw [hcx] at hne; exact absurd hne (by decide)
    have h32 : 32 * 2 ^ v ≤ r10Of x lg := by
      rw [hr10, hcx, rb_shl5K _ (by lia)] at hnja
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hnja
      lia
    xcut (.vcap lg fw)
    · refine ⟨hcom, hfa, hfl, hf8, hgl, hax, hsi, hr8, hle, h16k, hr10, v + 1, by lia, by lia, ?_, ?_, ?_⟩
      · right; rw [Nat.add_sub_cancel]; exact h32
      · show s.regs.rcx.toBitVec + s.regs.rcx.toBitVec = BitVec.ofNat 64 (2 ^ (v + 1))
        rw [hcx, BitVec.ofNat_add_ofNat, Nat.pow_succ]; congr 1; lia
      · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec + 1#32) = BitVec.ofNat 64 (v + 1)
        rw [hdi]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    · simp only [fr, bodyU, StoreCells2, DeclCells, OrderCells, HCells]
      xsep hm
    · show 2 ^ 710 + (100 - (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec + 1#32)).toNat) <
        2 ^ 710 + (100 - s.regs.rdi.toBitVec.toNat)
      rw [hdi]
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  all_goals
    have hzero : (hiOf x).area = List.replicate (hxOf x) 0 := hargs.2.2.1.zero
    have hR0 : R0Of x ⟨lg, v⟩ = (r10Of x lg - 8 * 2 ^ v) / 4 := rfl
    have hcarve : 8 * 2 ^ lg + 2 * r8Of x.o.m + 8 * 2 ^ v + 4 * R0Of x ⟨lg, v⟩ ≤ hxOf x := by
      rw [hR0]; unfold r10Of at h8v ⊢; lia
    have e11 : s.regs.rcx.toBitVec - 1#64 = BitVec.ofNat 64 (2 ^ v - 1) := by
      rw [hcx]; exact rb_sub1K _ hpv1 (by lia)
    have e12 : BitVec.setWidth 64 (64#32 - BitVec.setWidth 32 s.regs.rdi.toBitVec) = BitVec.ofNat 64 (64 - v) := by
      rw [hdi]; exact rb_sh64K v hv26
    have e13 : s.regs.rcx.toBitVec >>> 1 = BitVec.ofNat 64 (2 ^ (v - 1)) := by
      rw [hcx]; exact rb_shr1K v (by lia) hv26
    have e3 : s.regs.rcx.toBitVec <<< 3 = BitVec.ofNat 64 (8 * 2 ^ v) := by
      rw [hcx]; exact rb_shl3K _ (by lia)
    have e17 : (s.regs.r10.toBitVec - BitVec.ofNat 64 (8 * 2 ^ v)) >>> 2 = BitVec.ofNat 64 (R0Of x ⟨lg, v⟩) := by
      rw [hr10, rb_roomK _ _ h8v (by lia)]; rfl
    obtain ⟨hf6, hf7, hf9⟩ := hfl
    xcut (.fp0 ⟨lg, v⟩ (rb_fwCK x ⟨lg, v⟩ fw))
    · have hgeo : GeoOK x ⟨lg, v⟩ := ⟨hgl, hv10, hv26, show 8 * 2 ^ lg + 2 * r8Of x.o.m + 8 * 2 ^ v ≤ hxOf x by
        unfold r10Of at h8v; lia⟩
      refine ⟨⟨hcom, ?_, hgeo, by simp [LenC, im0]⟩, ?_, ?_, ?_, by simp, by simp⟩
      · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals simp only [rb_fwCK, im0, rb_gsK, List.length_set, hlen, Nat.reduceEqDiff, Nat.reduceLT, false_and,
          and_false, true_and, and_true, ↓reduceIte]
        all_goals first | rfl | assumption
      · simp only [rb_fwCK, im0, rb_gsK, List.length_set, hlen, Nat.reduceEqDiff, Nat.reduceLT, false_and,
          and_false, true_and, and_true, ↓reduceIte]
        exact hf8
      · refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
        all_goals simp only [rb_fwCK, im0, rb_gsK, List.length_set, hlen, Nat.reduceEqDiff, Nat.reduceLT, false_and,
          and_false, true_and, and_true, ↓reduceIte]
      · simp only [rb_fwCK, im0, rb_gsK, List.length_set, hlen, Nat.reduceEqDiff, Nat.reduceLT, false_and,
          and_false, true_and, and_true, ↓reduceIte]
        rfl
    · rw [e11, e12, e13, e3, e17, hsi, hr8, rb_a5K, rb_a4K, rb_a3K, rb_a2K, rb_a1K, hzero,
        area_split (hiOf x).hb (hxOf x) (2 ^ lg) (r8Of x.o.m) (2 ^ v) (R0Of x ⟨lg, v⟩) (rb_r8_4K _) hcarve] at hm
      simp only [fr, bodyC, areaC, im0, rb_fwCK, aT, aO, aV, aS, aE, tOff, oOff, vOff, sOff, eOff, StoreCells2,
        DeclCells, OrderCells]
      xsep hm
    · exact rb_measK _

/-! ## The return -/

omit [XHost] in
/-- The 664 bytes below the return cell: the 632 bytes of locals, then the four pushed words. -/
private theorem rb_grantK (q : BitVec 64) :
    memRegion q 664 = memRegion q 632 ∗ (memRegion (q + 632#64) 8 ∗ (memRegion (q + 640#64) 8 ∗
      (memRegion (q + 648#64) 8 ∗ memRegion (q + 656#64) 8))) := by
  have h1 := memRegion_split q 632 32 (by lia)
  have h2 := memRegion_split (q + 632#64) 8 24 (by lia)
  have h3 := memRegion_split (q + 640#64) 8 16 (by lia)
  have h4 := memRegion_split (q + 648#64) 8 8 (by lia)
  have e2 : q + 632#64 + BitVec.ofNat 64 8 = q + 640#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : q + 640#64 + BitVec.ofNat 64 8 = q + 648#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : q + 648#64 + BitVec.ofNat 64 8 = q + 656#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : q + BitVec.ofNat 64 632 = q + 632#64 := rfl
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  rw [e1] at h1
  simp only [Nat.reduceAdd] at h1 h2 h3 h4
  rw [h1, h2, h3, h4]

private theorem rb_fw_regionK (q : BitVec 64) (fw : List (BitVec 64)) (h : fw.length = 79) :
    (q ↦₆₄* fw) ⊢ memRegion q 632 := by
  have := words_region q fw
  rw [h] at this
  exact this

/-- The hoist area's bytes at the return: the carved parts joined (`area_join`). -/
def rb_bytesK (x : HArgs hoistV) (g : Geo) (im : FImg) : List (BitVec 8) :=
  unpackL im.ixs ++ u32Bytes im.ts ++ u32Bytes im.os ++ unpackL im.vs ++ u32Bytes im.sk ++
    List.replicate (hxOf x - eOff x g) 0

theorem rb_areaCK (x : HArgs hoistV) (g : Geo) (im : FImg) (hl : LenC x g im) :
    areaC x g im = ((hiOf x).hb ↦ₛ rb_bytesK x g im) := by
  obtain ⟨l1, l2, l3, l4, l5, _⟩ := hl
  have h4 := rb_r8_4K x.o.m
  have n5 : 8 * im.ixs.length + 4 * im.ts.length + 4 * im.os.length + 8 * im.vs.length + 4 * im.sk.length =
      eOff x g := by simp only [eOff]; rw [l1, l2, l3, l4, l5]; lia
  have n4 : 8 * im.ixs.length + 4 * im.ts.length + 4 * im.os.length + 8 * im.vs.length = sOff x.o.m g := by
    simp only [sOff]; rw [l1, l2, l3, l4]; lia
  have n3 : 8 * im.ixs.length + 4 * im.ts.length + 4 * im.os.length = vOff x.o.m g := by
    simp only [vOff]; rw [l1, l2, l3]; lia
  have n2 : 8 * im.ixs.length + 4 * im.ts.length = oOff x.o.m g := by
    simp only [oOff]; rw [l1, l2]; lia
  have n1 : 8 * im.ixs.length = tOff g := by simp only [tOff]; rw [l1]
  unfold areaC rb_bytesK
  rw [← area_join, n5, n4, n3, n2, n1]

theorem rb_bytes_lengthK (x : HArgs hoistV) (g : Geo) (im : FImg) (hl : LenC x g im) (hg : GeoOK x g) :
    (rb_bytesK x g im).length = hxOf x := by
  obtain ⟨l1, l2, l3, l4, l5, _⟩ := hl
  obtain ⟨_, _, _, hg4⟩ := hg
  have h4 := rb_r8_4K x.o.m
  unfold rb_bytesK
  rw [area_join_length, l1, l2, l3, l4, l5, List.length_replicate]
  simp only [eOff, R0Of, r10Of]
  lia

set_option maxHeartbeats 4000000 in
theorem r_retK {k : Nat} (hk : XInfixAt code k) (x : HArgs hoistV) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : Geo) (im : FImg) (ord : List Nat) :
    (cuts x R ra t).Region (hoistTC.Outcome 664 x R ra t) (.ret g im ord) := by
  have hx34 : hxOf x ≤ 2 ^ 34 := hx34_of x
  xenter hk
  obtain ⟨⟨hcom, hfix, hgeo, hlc⟩, hlo, hob, hord, hcs⟩ := hpre
  obtain ⟨hsp, h14, h15, hdf, hkept, hrd, hwr, hargs, hacc, hm6, hmn, hn28, ht30⟩ := hcom
  have hlen : im.fw.length = 79 := hfix.1.1
  have hz : (hiOf x).area = List.replicate (hxOf x) 0 := hargs.2.2.1.zero
  have hwa : WrOK (hiOf x).hb (hxOf x) := by
    have := hacc.2.2.2.1
    rw [hz, List.length_replicate] at this
    exact this
  have hdeps : RdOK depsA 120 := hacc.2.2.2.2
  have hacc' : hoistV.acc t.regs.r14.toBitVec (⟨(hiOf x).hb, (hiOf x).hx, (hiOf x).hx34, rb_bytesK x g im⟩ : HImg) := by
    show WrOK (hiOf x).hb (rb_bytesK x g im).length ∧ RdOK depsA 120
    rw [rb_bytes_lengthK x g im hlc hgeo]
    exact ⟨hwa, hdeps⟩
  have hkeep : hiKeep16 x.hi (⟨(hiOf x).hb, (hiOf x).hx, (hiOf x).hx34, rb_bytesK x g im⟩ : HImg) := by
    unfold hiKeep16
    refine ⟨rfl, ?_, rfl⟩
    show (rb_bytesK x g im).length = (hiOf x).area.length
    rw [rb_bytes_lengthK x g im hlc hgeo, hz, List.length_replicate]
  simp only [fr]
  xrun hk
  refine exit_end (fun m hm => ?_)
  refine Or.inl ⟨rfl, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, h14, h15⟩, ?_⟩, hkept, trivial⟩
  · show s.regs.rsp.toBitVec + 672#64 = t.regs.rsp.toBitVec + 8
    rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · apply sysv_ret_mem (by lia)
    simp only [hoistTC, hoistCK, MachineData.noMem]
    refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (Entails.sepExists_right ord (Entails.sepExists_right (⟨(hiOf x).hb, (hiOf x).hx, (hiOf x).hx34, rb_bytesK x g im⟩ : HImg)
        (SepProp.pure_intro ⟨hlo, hob, hord, hacc', hkeep⟩)))))) ?_
    rw [hsp, show s.regs.rsp.toBitVec + 664#64 - BitVec.ofNat 64 664 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      rb_grantK, ← h14, ← h15]
    refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ ra.toBitVec) (sepConj_mono_left
      (sepConj_mono (rb_fw_regionK _ _ hlen) (sepConj_mono (pointsTo64_memRegion _ t.regs.r13.toBitVec)
        (sepConj_mono (pointsTo64_memRegion _ t.regs.r12.toBitVec)
          (sepConj_mono (pointsTo64_memRegion _ t.regs.rbp.toBitVec)
            (pointsTo64_memRegion _ t.regs.rbx.toBitVec))))))) ?_
    simp only [bodyC, StoreCells2, DeclCells, OrderCells] at hm
    simp only [hoistV, HCells, StoreCells2, DeclCells, OrderCells]
    rw [rb_areaCK x g im hlc, hcs] at hm
    xsep hm

end ConLecheX86.F2.Prove.F10.HoistC16
