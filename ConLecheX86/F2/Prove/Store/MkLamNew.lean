import ConLecheX86.F2.Prove.Store.MkLamCuts
import ConLecheX86.F2.Prove.Store.HotRun2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkLam

open ConLecheX86.F2.Prove.Store (binC mkLamC mkLamRC AppKeep AppKeep.refl bin_exhR bin_retR bin_slot_facts)
open ConLecheX86.F2.Prove.Store.MkApp (Args NotApp kid_facts2 slot_ne_of_beq zext_toNat sw32_ofNat put_base put_lg put_count put_limit put_slots)

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_new {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (hok : StoreImgOK2 x.st x.img)
    (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) :
    (cuts x R ra t).Region (mkLamRC.Outcome 0 x R ra t) .new := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, htop, hacc, hrS⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc
  obtain ⟨hf2, hfw, hf32⟩ := kid_facts2 hok hfd
  obtain ⟨ha2, haw, ha32⟩ := kid_facts2 hok had
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
  have hpow : x.img.tlam.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tlam.lg_le
  xstep 3
  generalize hA : s.regs.rsi.toBitVec >>> 32 = A
  have hA' : A.toNat = x.a := hA ▸ shr32_toNat hsi
  clear hA
  xstep 19
  ·
    xend; exact bin_exhR hsp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm
  ·
    have hroom : (BitVec.ofNat 64 (x.img.limit - 3)).ult (BitVec.ofNat 64 x.img.top) = false := by
      assumption
    have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
    have htop3 : x.img.top + 3 ≤ x.img.us.length := by
      have hl := hok.wf2.top_le
      have hc := hok.wf2.cap_le
      have h2 := hok.wf2.top_two
      have ht := hok.top
      have hli := hok.limit
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hroom
      omega
    have htopN : (BitVec.ofNat 64 x.img.top).toNat = x.img.top := by
      rw [BitVec.toNat_ofNat]; omega
    have hTW : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 x.img.top * 4#64) (4 * (x.img.us.length - x.img.top)) := by
      first
        | exact hwP.2.unit (by rw [BitVec.toNat_ofNat]; omega) hok.floor (by omega) hws
        | (rw [hsaved.2.2.2.2.2]; exact hwP.2.unit (by rw [BitVec.toNat_ofNat]; omega) hok.floor (by omega) hws)
    refine HotRun.wpS_hotNew (us := x.img.us) (F := ?FF) (by xent) (by show WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 x.img.top * 4#64) (4 * (x.img.us.length - (BitVec.ofNat 64 x.img.top).toNat)); rw [htopN]; exact hTW) hwS hws
      (by show (BitVec.ofNat 64 x.img.top).toNat + 3 ≤ _; rw [htopN]; exact htop3) ?_
    intro st
    xrun hk
    xend
    rw [lea_sub32, rng3_eq] at hm
    rw [hdx, pack_loU, pack_hiU hf32, hdi, hA', htopN, hdrL3_fold 6 (by decide),
      ofNat_add_ofNat, hsp,
      hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, show x.img.tlam.n = 2 ^ x.img.tlam.lg from rfl] at hm
    have hroom' : x.st.top + 3 ≤ x.st.cap := by rw [← hok.top, ← hok.limit]; omega
    obtain ⟨st', hmk, hok'⟩ := StoreImgOK2.new_bin .lam (by decide) hok hfd had htop hroom' (ConLecheX86.Hand.F2.HdrBin5.hdrLam5_ok hok.arena hfd had)
      (ConLecheX86.Hand.F2.HdrBin5.hdrLam5_fvr _ _ _)
    refine bin_retR st' _ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨?_, hok', Grow2.newBin _ _ _ _ _, rfl, rfl⟩ ?_
    · show x.st.intern2 (.e (.lam x.f x.a)) = some ((BitVec.ofNat 64 x.img.top).toNat, st')
      rw [htopN, hok.top]
      exact hmk
    · show m ⊨ _
      simp only [HotImg.n] at hm
      simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells, newImgBin2, Bin.setTbl2, Bin.tbl2, HotImg.n, BitVec.ofNat_eq_ofNat]
      xsep hm

end ConLecheX86.F2.Prove.Store.MkLam
