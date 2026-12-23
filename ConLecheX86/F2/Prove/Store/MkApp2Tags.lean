import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Prove.Store.MkApp2Cuts
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Prove.Store.Behind
import ConLecheX86.Prove.Store.Bits
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.HotLemmas2
import X86WP.Loop.Tactic
import X86WP.Heap.FieldBytes
import ConLecheX86.Hand.F2.HdrMask5

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkApp

/-- `subl $6, %eax; cmpl $1, %eax; ja`: not taken exactly for the tags 6 and 7. -/
theorem tag_range6 (u : BitVec 32) : (1#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 u) - 6#32) =
    !decide (6 ≤ u.toNat % 256 ∧ u.toNat % 256 ≤ 7) := by
  have h : (BitVec.setWidth 32 (BitVec.setWidth 8 u)).toNat = u.toNat % 256 := by
    simp only [BitVec.toNat_setWidth]; omega
  have h2 : (BitVec.setWidth 32 (BitVec.setWidth 8 u) - 6#32).toNat = (2 ^ 32 - 6 + u.toNat % 256) % 2 ^ 32 := by
    rw [BitVec.toNat_sub, h]; rfl
  simp only [BitVec.ult, h2, BitVec.toNat_ofNat]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_beh {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (hok : StoreImgOK2 x.st x.img)
    (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) :
    (cuts x R ra t).Region (mkAppRC.Outcome 0 x R ra t) .beh := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hkey⟩, hdi, hsi, hcx, hne, ⟨h1, h2⟩, hacc, hrS⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc
  obtain ⟨-, hfw, hf32⟩ := kid_facts2 hok hfd
  obtain ⟨-, haw, ha32⟩ := kid_facts2 hok had
  have hrd := Behind.behind_read hok hfd had hne
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hiM : (s.regs.rcx.toBitVec * 4#64 - 12#64).toNat / 4 = max x.f x.a := by
    simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, hcx]; omega
  have hb0 : s.regs.rcx.toBitVec.toNat < x.img.us.length := by omega
  have hb3 : 3 ≤ s.regs.rcx.toBitVec.toNat := by omega
  simp only [StoreCells2, HotCellsApp2, HotCells]
  xrun hk
  ·
    have hn5 : (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat (s.regs.rcx.toBitVec * 4#64 - 12#64) / 4) 0#32) == 5#8) = false := by assumption
    have hr6 : (1#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat (s.regs.rcx.toBitVec * 4#64 - 12#64) / 4) 0#32)) - 6#32) = true := by assumption
    rw [hiM] at hn5
    rw [tag_range6, hiM] at hr6
    have hn5' : ¬ (x.img.us.getD (max x.f x.a) 0#32).toNat % 256 = 5 := fun h => by
      rw [beq_eq_false_iff_ne] at hn5
      exact hn5 (Behind.tag_five.mpr h)
    have hn67 : ¬ (6 ≤ (x.img.us.getD (max x.f x.a) 0#32).toNat % 256 ∧ (x.img.us.getD (max x.f x.a) 0#32).toNat % 256 ≤ 7) := by
      simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hr6
    have hno : ¬ (5 ≤ (x.img.us.getD (max x.f x.a) 0#32).toNat % 256 ∧ (x.img.us.getD (max x.f x.a) 0#32).toNat % 256 ≤ 7) := by
      omega
    xcut .tab
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hkey⟩, hdi, hsi, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS, Behind.behind_miss hok hfd had (fun h => hno h.1)⟩
    · simp only [StoreCells2, HotCellsApp2, HotCells]
      xsep hm
  ·
    have hr : (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rcx.toBitVec) 0#32) == 5#8) = false := by assumption
    rw [hcx] at hr
    have hno : ¬ (x.img.us.getD (max x.f x.a + 3) 0).toNat % 256 = 5 := fun h => by
      rw [beq_eq_false_iff_ne] at hr
      exact hr (Behind.tag_five.mpr h)
    xcut .tab
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hkey⟩, hdi, hsi, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS, Behind.behind_miss hok hfd had (fun h => hno h.2.1)⟩
    · simp only [StoreCells2, HotCellsApp2, HotCells]
      xsep hm
  ·
    have hr5 : BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rcx.toBitVec) 0#32) = 5#8 := by assumption
    rw [hcx] at hr5
    have hr6 : (1#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat (s.regs.rcx.toBitVec * 4#64 - 12#64) / 4) 0#32)) - 6#32) = false := by assumption
    rw [tag_range6, hiM] at hr6
    have hr67 : 6 ≤ (x.img.us.getD (max x.f x.a) 0#32).toNat % 256 ∧ (x.img.us.getD (max x.f x.a) 0#32).toNat % 256 ≤ 7 := by
      simpa only [Bool.not_eq_false', decide_eq_true_eq] using hr6
    have hr7 : 5 ≤ (x.img.us.getD (max x.f x.a) 0#32).toNat % 256 ∧ (x.img.us.getD (max x.f x.a) 0#32).toNat % 256 ≤ 7 := by
      omega
    have hmk := Behind.behind_hit hok hfd had hne hr7 (Behind.tag_five.mp hr5) h1 h2
    xend
    refine mk_ret x.st x.img (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨?_, hok, Grow2.refl _, AppStep.refl _⟩ ?_
    · show x.st.mkApp2 x.f x.a = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat, x.st)
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hcx, Nat.mod_eq_of_lt (by omega : max x.f x.a + 3 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega)]
      exact hmk
    · show m ⊨ _
      simp only [StoreCells2, HotCellsApp2, HotCells]
      rw [hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
      xsep hm
  ·
    have hr : (BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rcx.toBitVec) 0#32) == 5#8) = false := by assumption
    rw [hcx] at hr
    have hno : ¬ (x.img.us.getD (max x.f x.a + 3) 0).toNat % 256 = 5 := fun h => by
      rw [beq_eq_false_iff_ne] at hr
      exact hr (Behind.tag_five.mpr h)
    xcut .tab
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hkey⟩, hdi, hsi, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS, Behind.behind_miss hok hfd had (fun h => hno h.2.1)⟩
    · simp only [StoreCells2, HotCellsApp2, HotCells]
      xsep hm
  ·
    have hr : BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat (s.regs.rcx.toBitVec * 4#64 - 12#64) / 4) 0#32) = 5#8 := by assumption
    have hr5 : BitVec.setWidth 8 (x.img.us.getD (BitVec.toNat s.regs.rcx.toBitVec) 0#32) = 5#8 := by assumption
    rw [hiM] at hr
    rw [hcx] at hr5
    have hrt := Behind.tag_five.mp hr
    have hr7 : 5 ≤ (x.img.us.getD (max x.f x.a) 0#32).toNat % 256 ∧ (x.img.us.getD (max x.f x.a) 0#32).toNat % 256 ≤ 7 := by
      omega
    have hmk := Behind.behind_hit hok hfd had hne hr7 (Behind.tag_five.mp hr5) h1 h2
    xend
    refine mk_ret x.st x.img (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨?_, hok, Grow2.refl _, AppStep.refl _⟩ ?_
    · show x.st.mkApp2 x.f x.a = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat, x.st)
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hcx, Nat.mod_eq_of_lt (by omega : max x.f x.a + 3 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega)]
      exact hmk
    · show m ⊨ _
      simp only [StoreCells2, HotCellsApp2, HotCells]
      rw [hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
      xsep hm

end ConLecheX86.F2.Prove.Store.MkApp
