import ConLecheX86.F2.Prove.Store.MkLamCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkLam

open ConLecheX86.F2.Prove.Store (binC mkLamC mkLamRC AppKeep AppKeep.refl bin_exhR bin_retR bin_slot_facts)
open ConLecheX86.F2.Prove.Store.MkApp (Args NotApp kid_facts2 slot_ne_of_beq zext_toNat
  sw32_of_toNat sw32_ofNat put_base put_lg put_count put_limit put_slots wrap1_toNat)

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_beh {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (hok : StoreImgOK2 x.st x.img)
    (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) :
    (cuts x R ra t).Region (mkLamRC.Outcome 0 x R ra t) .beh := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hkey⟩, hcx, hne, ⟨h1, h2⟩, hacc, hrS⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc
  obtain ⟨-, hfw, hf32⟩ := kid_facts2 hok hfd
  obtain ⟨-, haw, ha32⟩ := kid_facts2 hok had
  have hrd := Behind.behind_read hok hfd had hne
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hiM : (s.regs.rcx.toBitVec * 4#64 - 12#64).toNat / 4 = max x.f x.a := by
    simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, hcx]; omega
  have hb0 : s.regs.rcx.toBitVec.toNat < x.img.us.length := by omega
  have hb3 : 3 ≤ s.regs.rcx.toBitVec.toNat := by omega
  simp only [StoreCells2]
  xrun hk
  ·
    have hr : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD
      (BitVec.toNat (s.regs.rcx.toBitVec * 4#64 - 12#64) / 4) 0#32)) - 5#32) = true := by assumption
    rw [Behind.tag_range, hiM] at hr
    have hno : ¬ (5 ≤ (x.img.us.getD (max x.f x.a) 0#32).toNat % 256 ∧ (x.img.us.getD (max x.f x.a) 0#32).toNat % 256 ≤ 7) := by
      simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hr
    xcut .tab
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hkey⟩, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS, Behind.behind_miss_of Behind.two_lam hok hfd had (fun h => hno h.1)⟩
    · simp only [StoreCells2]
      xsep hm
  ·
    have hr : (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rcx.toBitVec) 0#32) == 6#8) = false := by assumption
    rw [hcx] at hr
    have hno : ¬ (x.img.us.getD (max x.f x.a + 3) 0).toNat % 256 = 6 := fun h => by
      rw [beq_eq_false_iff_ne] at hr
      exact hr (tag_six.mpr h)
    xcut .tab
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hkey⟩, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS, Behind.behind_miss_of Behind.two_lam hok hfd had (fun h => hno h.2.1)⟩
    · simp only [StoreCells2]
      xsep hm
  ·
    have hr : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD
      (BitVec.toNat (s.regs.rcx.toBitVec * 4#64 - 12#64) / 4) 0#32)) - 5#32) = false := by assumption
    have hr5 : BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rcx.toBitVec) 0#32) = 6#8 := by assumption
    rw [Behind.tag_range, hiM] at hr
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hr
    rw [hcx] at hr5
    have hv := Behind.behind_hit_of Behind.two_lam hok hfd had hne hr (tag_six.mp hr5) h1 h2
    xend
    refine bin_retR x.st x.img (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨?_, hok, Grow2.refl _, AppKeep.refl _⟩ ?_
    · show x.st.intern2 (.e (.lam x.f x.a)) = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat, x.st)
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hcx, Nat.mod_eq_of_lt (by omega : max x.f x.a + 3 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega)]
      exact intern2_hit hok.wf hv
    · show m ⊨ _
      simp only [StoreCells2]
      rw [hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
      xsep hm

end ConLecheX86.F2.Prove.Store.MkLam
