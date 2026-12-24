import ConLecheX86.F2.Prove.Lvl.SimpWalk
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Lvl.LvlC (IsL lo32 hi32 dec32 cSlack LArg ocode isL_of_decodeL memo_put_self memo_put_ne)
open ConLecheX86.F2.Prove.Lvl.SimpM ConLecheX86.F2.Prove.Lvl.Simp
open_if_ns ConLecheX86.F2.Prove.Lvl.LvlC
open ConLecheX86.F2.Prove.Lvl.SimpW

namespace ConLecheX86.F2.Prove.Lvl.SimpWrap
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Lvl

variable [XHost]

theorem r_wrapq {k : Nat} (hk : XInfixAt code k) (V : Tables2) (n : Nat)
    (x : LArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ₁ : RState) (img₁ : StoreImg2) (vi₁ : V.Img) :
    (SimpW.scuts V (n + 1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) (.wrapq σ₁ img₁ vi₁) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hargs, hacc, hgsp, hun, hbx, hnone⟩,
    kk, xh, r, lx, ⟨h12, h13, hch, hkx, hdx⟩, hax, hr32, hw, hdr, hP⟩ := hpre
  have hargs' := hargs
  have hacc' := hacc
  obtain ⟨hok, hvok, hls, hlim, -, hu⟩ := hargs
  obtain ⟨hsa, hva, hst⟩ := hacc
  simp only [simpC, lvC, MachineData.noMem] at hst hu hsa hva
  have hu32 : t.regs.rdi.toBitVec.toNat < 2 ^ 32 := hu.1
  have hxh32 : xh < 2 ^ 32 := by lia
  obtain ⟨l, hdl⟩ := Option.isSome_iff_exists.1 hu.2
  obtain ⟨lx₀, hdx₀, hl⟩ := SChain.decode hch hdl
  obtain rfl : lx = lx₀ := Option.some.inj (hdx.symm.trans hdx₀)
  simp only [SMem]
  xrun hk
  ·
    rename_i hz
    have hk0 : kk = 0 := by rw [← h12, hz]; rfl
    subst hk0
    have eu : t.regs.rdi.toBitVec.toNat = xh := hch
    have hl0 : l = lx := hl
    subst hl0
    xcut (.put σ₁ img₁ vi₁)
    · exact ⟨⟨hsp, hal, h14, h15, hdf, hkept, hargs', hacc', hgsp, hun, hbx, hnone⟩,
        l, r, hdl, hax, hr32, by rw [eu]; exact hw, hdr, hP⟩
    · simp only [SMem]; xsep hm
  ·
    rename_i hnz _
    have hk1 : 1 ≤ kk := by
      rcases Nat.eq_zero_or_pos kk with h0 | h0
      · subst h0
        have e : s.regs.r12.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [h12]; rfl)
        rw [e] at hnz; exact absurd hnz (by decide)
      · exact h0
    xcut (.wrap σ₁ img₁ vi₁)
    · exact ⟨⟨hsp, hal, h14, h15, hdf, hkept, hargs', hacc', hgsp, hun, hbx, hnone⟩,
        l, kk, r, Level.simplify lx, hdl, h12, hk1, by lia, hax, hr32, hdr,
        by rw [hl, simplify_lsuccN], hP, fun h σ₂ hs => by rw [hl]; exact walk_chain hch hw hs⟩
    · simp only [SMem]; xsep hm
    · rw [h12]; lia
  ·
    rename_i hnz heq
    have hrx : r = xh := by
      have e := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_setWidth] at e
      rw [hax, h13] at e
      lia
    subst hrx
    have hchσ : SChain σ₁.store kk t.regs.rdi.toBitVec.toNat r := SChain.ext hP.ext hch
    have hsuc : sucN kk r σ₁ = .ok (t.regs.rdi.toBitVec.toNat, σ₁) := sucN_chain hP.imgOK.wf hchσ
    have hfix : Level.simplify lx = lx :=
      Option.some.inj (hdr.symm.trans (decodeL_ext hP.ext hdx))
    have hdu : σ₁.store.decodeL t.regs.rdi.toBitVec.toNat = some l := decodeL_ext hP.ext hdl
    have hlfix : Level.simplify l = l := by rw [hl, simplify_lsuccN, hfix]
    xcut (.put σ₁ img₁ vi₁)
    · exact ⟨⟨hsp, hal, h14, h15, hdf, hkept, hargs', hacc', hgsp, hun, hbx, hnone⟩,
        l, t.regs.rdi.toBitVec.toNat, hdl, zext32 hbx hu32, hu32,
        by rw [hl]; exact walk_chain hch hw hsuc, by rw [hlfix]; exact hdu, hP⟩
    · simp only [SMem]; xsep hm

set_option maxHeartbeats 4000000 in
theorem r_wrap {k : Nat} (hk : XInfixAt code k) (V : Tables2) (n : Nat)
    (hsucc : (ConLecheX86.F2.Prove.Store.mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (x : LArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (σw : RState) (imgw : StoreImg2) (viw : V.Img) :
    (SimpW.scuts V (n + 1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) (.wrap σw imgw viw) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hargs, hacc, hgsp, hun, hbx, hnone⟩,
    l, j, c, lc, hdl, h12, hj1, hju, hax, hc32, hdc, hlev, hP, hmod⟩ := hpre
  have hargs' := hargs
  have hacc' := hacc
  obtain ⟨hok, hvok, hls, hlim, -, hu⟩ := hargs
  obtain ⟨hsa, hva, hst⟩ := hacc
  simp only [simpC, lvC, MachineData.noMem] at hst hu hsa hva
  have hlim' : x.lo.toNat + 331776 ≤ x.lim.toNat := hlim
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by lia⟩
  have hsN : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h1 := hst.2.1
    have h3 : x.lo.toNat + 331776 ≤ t.regs.rsp.toBitVec.toNat := Nat.le_trans hlim' hgsp
    rw [hsp] at h1 h3 ⊢
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1 h3 ⊢; lia
  have ⟨hr48, hw48⟩ := StackArea.guard (slack := 48) hst (by lia)
  simp only [SMem, LCells]
  rw [Zeroness.split8 (r := s.regs.rsp.toBitVec) (by lia)]
  xrun hk
  xcallHe hsucc with (⟨σw.store, imgw, viw⟩ : MkArgs2 V) (frame := F)
  case hd => decide
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkLSuccVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, h14, h15]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    simp only [ConLecheX86.F2.Prove.Store.mkLSuccVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hP.imgOK, hP.tabs, ?_⟩
    rw [zext32 hax hc32, hdc]; rfl
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Store.mkLSuccVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14, h15]
    exact ⟨StoreAcc2.of_geom hsa hP.grow.len hP.grow.tabs hP.grow.keep, hP.tacc, trivial⟩
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    have e : s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 0 - (t.regs.rsp.toBitVec - 48#64) = 0#64 := by
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    refine ⟨hr48.within ?_, hw48.within ?_⟩ <;> rw [e] <;> simp
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (lv_exh (hends.1 ▸ ConLecheX86.Prove.Exit.GiveUp.exhausted)
      (hends.2.2.1.trans h14) (hends.2.2.2.1.trans h15) hends.2.2.2.2.1
      (ConLecheX86.Prove.Exit.kept_trans hkept hends.2.2.2.2.2) (Zeroness.any_of (by xent) hm')))
  case hret =>
    intro s' _
    refine wpS_open3 (fun st' img' vi' hφ => ?_)
    obtain ⟨hmk, hok', hvok', hva', hgr, hfresh, -⟩ := hφ
    simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hmk
    rw [zext32 hax hc32] at hmk
    obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkLSucc2_spec_WF2 hP.imgOK.wf2 hdc hmk
    have hi : σw.store.intern2 (.l (.succ c)) = some (s'.regs.rax.toBitVec.toNat, st') := hmk
    have hc32' := lt32L hok' hdec
    have hva2 : V.acc t.regs.r14.toBitVec vi' := by rw [← h14]; exact hva'
    have hP2 : LPost V t.regs.r14.toBitVec σw { σw with store := st' } imgw img' vi' :=
      LPost.intern hP.ls hP.imgOK (by simp only [KidsOK, hdc, Option.isSome_some]) hi hok' hvok' hva2 hgr
        (hfresh 2 (by simp))
    xrun hk
    ·
      rename_i hne
      have hj1' : 1 ≤ j' := by
        rcases Nat.eq_zero_or_pos j' with h0 | h0
        · subst h0
          have e : s.regs.r12.toBitVec = 1#64 := BitVec.eq_of_toNat_eq (by rw [h12]; rfl)
          rw [e] at hne; exact absurd hne (by decide)
        · exact h0
      xcut (.wrap { σw with store := st' } img' vi')
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hargs', hacc', hgsp, hun, hbx, hnone⟩,
          l, j', s'.regs.rax.toBitVec.toNat, .succ lc, hdl, ?_, hj1', by lia, rfl, hc32', hdec,
          by rw [hlev, lsuccN_succ], hP.trans hP2,
          fun h σ₂ hs => hmod h σ₂ (sucN_head (ConLecheX86.F2.Prove.Lvl.LvlC.internLH_ok hi) hs)⟩
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h12]; lia
      · simp only [SMem, LCells] at hm ⊢
        rw [Zeroness.split8 (r := s.regs.rsp.toBitVec) (by lia)]
        rw [h14, h15] at hm
        xsep hm
      · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h12]; lia
    ·
      rename_i he1
      have hj0 : j' = 0 := by
        have e : s.regs.r12.toBitVec.toNat = 1 := by rw [he1]; rfl
        lia
      subst hj0
      xcut (.put { σw with store := st' } img' vi')
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hargs', hacc', hgsp, hun, hbx, hnone⟩,
          l, s'.regs.rax.toBitVec.toNat, hdl, rfl, hc32', ?_, ?_, hP.trans hP2⟩
        · exact hmod _ _ (sucN_tail (sucN_zero c σw) (ConLecheX86.F2.Prove.Lvl.LvlC.internLH_ok hi))
        · rw [hlev]; exact hdec
      · simp only [SMem, LCells] at hm ⊢
        rw [Zeroness.split8 (r := s.regs.rsp.toBitVec) (by lia)]
        rw [h14, h15] at hm
        xsep hm
      · lia

theorem r_put {k : Nat} (hk : XInfixAt code k) (V : Tables2) (n : Nat) (hkeep : LKeep V)
    (x : LArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (σp : RState) (imgp : StoreImg2) (vip : V.Img) :
    (SimpW.scuts V (n + 1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) (.put σp imgp vip) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hargs, hacc, hgsp, hun, hbx, hnone⟩,
    l, hh, hdl, hax, hh32, hw, hdh, hP⟩ := hpre
  have hargs' := hargs
  have hacc' := hacc
  obtain ⟨hok, hvok, hls, hlim, -, hu⟩ := hargs
  obtain ⟨hsa, hva, hst⟩ := hacc
  simp only [simpC, lvC, MachineData.noMem] at hst hu hsa hva
  have hu32 : t.regs.rdi.toBitVec.toNat < 2 ^ 32 := hu.1
  have hlim' : x.lo.toNat + 331776 ≤ x.lim.toNat := hlim
  have hsN : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h1 := hst.2.1
    have h3 : x.lo.toNat + 331776 ≤ t.regs.rsp.toBitVec.toNat := Nat.le_trans hlim' hgsp
    rw [hsp] at h1 h3 ⊢
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1 h3 ⊢; lia
  have hdlp : σp.store.decodeL t.regs.rdi.toBitVec.toNat = some l := decodeL_ext hP.ext hdl
  have hiu : IsL σp.store t.regs.rdi.toBitVec.toNat := isL_of_decodeL hdlp
  have hh0 : hh ≠ 0 := by
    have := IsL.span2 hP.imgOK.wf2 (isL_of_decodeL hdh); lia
  have hlenu : t.regs.rdi.toBitVec.toNat + 4 < imgp.us.length := by
    have := IsL.span2 hP.imgOK.wf2 hiu
    have := hP.imgOK.wf2.top_le
    rw [hP.imgOK.arena.len]; lia
  have hsap : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec imgp :=
    StoreAcc2.of_geom hsa hP.grow.len hP.grow.tabs hP.grow.keep
  have ev : BitVec.setWidth 32 s.regs.rax.toBitVec = BitVec.ofNat 32 hh := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hax]
  have ew : (s.regs.rbx.toBitVec * 4#64 + 16#64).toNat / 4 = t.regs.rdi.toBitVec.toNat + 4 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hbx]; lia
  simp only [SMem, LCells, StoreCells2]
  rw [← h14, ← h15]
  rw [← h14, ← h15] at hsap
  obtain ⟨vu, hvu⟩ := hiu
  have hWL := (hsap.nodes hP.imgOK).lvl (ConLecheX86.Prove.F9.Lp.node_of_viewL hvu) hbx
  obtain ⟨hwS, hwB, hwA, hwL, hwT⟩ := hsap
  have hrB : RdOK s.regs.r15.toBitVec (4 * imgp.us.length) := hwB
  have ⟨hr40, hw40⟩ := StackArea.guard (slack := 40) hst (by lia)
  xrun hk
  xend
  rw [hbx, ev] at hm
  refine lv_ret { σp with lsimp := σp.lsimp.put t.regs.rdi.toBitVec.toNat hh }
    { imgp with us := lput imgp.us t.regs.rdi.toBitVec.toNat hh } vip ?_ hdf
    ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
    ⟨hh, by rw [simplifyLH_eq hdl]; exact call_miss hnone hw, ⟨hax, l, hdl, hdh⟩,
      hP.trans (LPost.put hkeep hP.imgOK hP.tabs hP.tacc hP.ls hdlp hdh hh0 hh32)⟩ ?_
  · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
    rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · rw [split40 (T := t.regs.rsp.toBitVec) (by lia),
      show t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 32#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 24#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec + 16#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec + 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hsp]
    simp only [LCells, StoreCells2, lput]
    rw [← h14, ← h15]
    xsep hm

end ConLecheX86.F2.Prove.Lvl.SimpWrap
