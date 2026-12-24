import ConLecheX86.F2.Prove.Lvl.Equiv
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Lvl.LvlC hiding LsRel lput LGrow LKeep LArgs LCells LPost lvC
open ConLecheX86.Prove.Lvl.EquivN
open ConLecheX86.F2.Prove.Lvl.LvlC ConLecheX86.F2.Prove.Lvl.EquivN ConLecheX86.F2.Prove.Lvl.EquivRun

set_option linter.unusedSimpArgs false

namespace ConLecheX86.F2.Prove.Lvl.Equiv
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Lvl

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- **The search's region.** At `lvl_equiv__split`: `r12d` and `r13d` hold the two simplified levels, which have no form. -/
theorem r_split {k : Nat} (hk : XInfixAt eqvCode k) {V : Tables2}
    (hsplit : (ConLecheX86.F2.Prove.Lvl.LvlC.splitC V).Meets 0 (Kraken.Labels.label! "lvl_leq_split"))
    (x : TArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ₁ σ₂ : RState) (img₂ : StoreImg2) (vi₂ : V.Img) (u' v' : Handle) :
    (ecuts V x R ra t).Region ((equivNC V).Outcome 0 x R ra t) (.split σ₁ σ₂ img₂ vi₂ u' v') := by
  xenter hk
  generalize hO : (equivNC V).Outcome 0 x R ra t = O
  obtain ⟨hsp, h14, h15, hdf, hkept, hbx, hbp, h12, h13, hne, hmiss, hrun1, hrun2, hneq', hnof, ⟨lu, hdu2⟩, ⟨lv, hdv'⟩, hlp2,
    hslack, hsacc2, hsa, hfix⟩ := hpre
  have hfix' := hfix
  obtain ⟨hdok, hrel, hu1, hu32, hv32, hrd4, htw, hneed, hal16, hstk48⟩ := hfix'
  have hwf2 := hlp2.imgOK.wf
  have ⟨hu'1, hu'32⟩ := hdl_lt hwf2 hdu2
  have ⟨hv'1, hv'32⟩ := hdl_lt hwf2 hdv'
  have hTlt := t.regs.rsp.toBitVec.isLt
  have hTs : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 40 := by
    have := hsp; have h1 := congrArg BitVec.toNat hsp
    have h2 : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have h3 := congrArg BitVec.toNat h2
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at h3
    lia
  obtain ⟨hr48, hw48⟩ := hstk48
  rw [hsp, show s.regs.rsp.toBitVec + 40#64 - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    at hr48 hw48
  have hst48 : StackAt 0 (s.regs.rsp.toBitVec - 8#64) :=
    ⟨hr48.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
      hw48.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)⟩
  have hsa48 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have h48 := StackArea.below (n := 48) hsa hneed
    rw [hsp, show s.regs.rsp.toBitVec + 40#64 - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h48
    exact h48
  have hlo48 : x.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec - 8#64).toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have halc : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hz1 : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec) = s.regs.r12.toBitVec := zext_eq (by lia)
  have hz2 : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec) = s.regs.r13.toBitVec := zext_eq (by lia)
  rw [← h14, ← h15]
  xrun hk
  simp only [hz1, hz2]
  xcallHe hsplit with (⟨σ₂, img₂, vi₂, x.lo, x.lim⟩ : ConLecheX86.F2.Prove.Lvl.LvlC.LArgs V) (frame := Fc1)
  case hd => decide
  case hmem =>
    simp only [splitC, lvC, LCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero]
    xent
  case hal => exact halc
  case hdf => first | rfl | exact hdf
  case hargs =>
    simp only [splitC, lvC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hlp2.imgOK, hlp2.tabs, hlp2.ls, hslack, hlo48, ⟨by lia, by rw [h12, hdu2]; rfl⟩, ⟨by lia, by rw [h13, hdv']; rfl⟩⟩
  case hacc =>
    simp only [splitC, lvC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14, h15]
    exact ⟨hsacc2, hlp2.tacc, hsa48⟩
  case hstk => exact hst48
  case hend =>
    intro ra' a' s'' hends hm'
    rw [← hO]
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept, any_of (by xent) hm'⟩))
  case hret =>
    intro s₃ _
    refine wpS_open3 (fun σ₃ img₃ vi₃ hφ => ?_)
    obtain ⟨o₁, hrun3, hrax3, hlp3⟩ := hφ
    simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrun3 hrax3 hlp3
    simp only [LCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero, sepConj_assoc]
    rw [fuel_lit, h12, h13] at hrun3
    rw [h14] at hlp3
    have hlp13 := hlp2.trans hlp3
    xrun hk
    ·
      obtain ⟨ho, hdx⟩ := code_false hrax3 ‹(1#32).ult (BitVec.setWidth 32 s₃.regs.rax.toBitVec) = false›
        ‹(BitVec.setWidth 32 s₃.regs.rax.toBitVec == 1#32) = false›
      subst ho
      xcut (ECut.put σ₃ img₃ vi₃ false)
      · exact ⟨hsp, h14, h15, rfl, hkept, hbx, hbp, hdx,
          (eqv_miss_one hne hmiss hrun1 hrun2 hneq' hnof hrun3 (by simp)).trans rfl, hlp13, hfix⟩
      · simp only [LCells]
        rw [← h14, ← h15]
        xsep hm
    ·
      have ho := code_true hrax3 ‹BitVec.setWidth 32 s₃.regs.rax.toBitVec = 1#32›
      subst ho
      simp only [hz1, hz2]
      have hsacc3 : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img₃ :=
        StoreAcc2.of_geom hsacc2 hlp3.grow.len hlp3.grow.tabs hlp3.grow.keep
      have hdu3 : σ₃.store.decodeL u' = some lu := decodeL_ext hlp3.ext hdu2
      have hdv3 : σ₃.store.decodeL v' = some lv := decodeL_ext hlp3.ext hdv'
      xcallHe hsplit with (⟨σ₃, img₃, vi₃, x.lo, x.lim⟩ : ConLecheX86.F2.Prove.Lvl.LvlC.LArgs V) (frame := Fc2)
      case hd => decide
      case hmem =>
        simp only [splitC, lvC, LCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [memRegion_zero]
        xent
      case hal => exact halc
      case hdf => rfl
      case hargs =>
        simp only [splitC, lvC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hlp3.imgOK, hlp3.tabs, hlp3.ls, hslack, hlo48, ⟨by lia, by rw [h13, hdv3]; rfl⟩, ⟨by lia, by rw [h12, hdu3]; rfl⟩⟩
      case hacc =>
        simp only [splitC, lvC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hsacc3, hlp3.tacc, hsa48⟩
      case hstk => exact hst48
      case hend =>
        intro ra' a' s'' hends hm'
        rw [← hO]
        exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept, any_of (by xent) hm'⟩))
      case hret =>
        intro s₄ _
        refine wpS_open3 (fun σ₄ img₄ vi₄ hφ => ?_)
        obtain ⟨o₂, hrun4, hrax4, hlp4⟩ := hφ
        simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrun4 hrax4 hlp4
        simp only [LCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero, sepConj_assoc]
        rw [fuel_lit, h12, h13] at hrun4
        rw [h14] at hlp4
        have hlp14 := hlp13.trans hlp4
        xrun hk
        ·
          obtain ⟨b, hob, hdx⟩ := code_le1 hrax4 ‹(1#32).ult (BitVec.setWidth 32 s₄.regs.rax.toBitVec) = false›
          subst hob
          xcut (ECut.put σ₄ img₄ vi₄ b)
          · exact ⟨hsp, h14, h15, rfl, hkept, hbx, hbp, hdx,
              (eqv_miss_two hne hmiss hrun1 hrun2 hneq' hnof hrun3 hrun4).trans rfl, hlp14, hfix⟩
          · simp only [LCells]
            rw [← h14, ← h15]
            xsep hm
        ·
          have ho := code_none hrax4 ‹(1#32).ult (BitVec.setWidth 32 s₄.regs.rax.toBitVec) = true›
          subst ho
          xend
          rw [← hO]
          refine eqv_out (o := none) (σ' := σ₄) (img' := img₄) (vi' := vi₄) (tab' := x.tab) ?_ ?_ ?_ ?_
            ?_ ?_ (LPostT.of_lpost hlp14 hrel hdok) ?_
          · show s.regs.rsp.toBitVec + 48#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          · rfl
          · exact ⟨rfl, rfl, rfl, rfl, h14, h15⟩
          · exact hkept
          · exact (eqv_miss_two hne hmiss hrun1 hrun2 hneq' hnof hrun3 hrun4).trans rfl
          · exact hrax4
          · show m ⊨ _
            simp only [LCells]
            rw [← h14, ← h15, hsp, split48 (lo := x.lo) (T := s.regs.rsp.toBitVec + 40#64) (by rw [← hsp]; lia),
              show s.regs.rsp.toBitVec + 40#64 - 8#64 = s.regs.rsp.toBitVec + 32#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
              show s.regs.rsp.toBitVec + 40#64 - 16#64 = s.regs.rsp.toBitVec + 24#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
              show s.regs.rsp.toBitVec + 40#64 - 24#64 = s.regs.rsp.toBitVec + 16#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
              show s.regs.rsp.toBitVec + 40#64 - 32#64 = s.regs.rsp.toBitVec + 8#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
              show s.regs.rsp.toBitVec + 40#64 - 40#64 = s.regs.rsp.toBitVec from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
              show s.regs.rsp.toBitVec + 40#64 - 48#64 = s.regs.rsp.toBitVec - 8#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
            xsep hm
    ·
      have ho := code_none hrax3 ‹(1#32).ult (BitVec.setWidth 32 s₃.regs.rax.toBitVec) = true›
      subst ho
      xend
      rw [← hO]
      refine eqv_out (o := none) (σ' := σ₃) (img' := img₃) (vi' := vi₃) (tab' := x.tab) ?_ ?_ ?_ ?_ ?_ ?_
        (LPostT.of_lpost hlp13 hrel hdok) ?_
      · show s.regs.rsp.toBitVec + 48#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · rfl
      · exact ⟨rfl, rfl, rfl, rfl, h14, h15⟩
      · exact hkept
      · exact (eqv_miss_one hne hmiss hrun1 hrun2 hneq' hnof hrun3 (by simp)).trans rfl
      · exact hrax3
      · show m ⊨ _
        simp only [LCells]
        rw [← h14, ← h15, hsp, split48 (lo := x.lo) (T := s.regs.rsp.toBitVec + 40#64) (by rw [← hsp]; lia),
          show s.regs.rsp.toBitVec + 40#64 - 8#64 = s.regs.rsp.toBitVec + 32#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show s.regs.rsp.toBitVec + 40#64 - 16#64 = s.regs.rsp.toBitVec + 24#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show s.regs.rsp.toBitVec + 40#64 - 24#64 = s.regs.rsp.toBitVec + 16#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show s.regs.rsp.toBitVec + 40#64 - 32#64 = s.regs.rsp.toBitVec + 8#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show s.regs.rsp.toBitVec + 40#64 - 40#64 = s.regs.rsp.toBitVec from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show s.regs.rsp.toBitVec + 40#64 - 48#64 = s.regs.rsp.toBitVec - 8#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        xsep hm

end ConLecheX86.F2.Prove.Lvl.Equiv
