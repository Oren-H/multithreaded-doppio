import ConLecheX86.Hand.Memo.RangeBound

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.RangeMF3
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Range
open ConLecheX86.Prove.Walk (memo_bump memo_wrap clearStamps length_clearStamps StampsLe aWords)
open ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_go {V : Tables2} {G : TblImg} {en : BitVec 32} {dm dd : Nat} {lows : Gh} {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Kept.RangeCodeF3.code_inst_rev_range_c k) (x : Args (imT0E V G en)) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (cutsF V G dm dd lows x R ra t).Region ((rangeN (imT0E V G en) dm dd lows).Outcome dd x R ra t) .go := by
  xenter hk
  have hflat := hpre
  obtain ⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hcut, hcx'⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd16, hrsp16, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hacc' := hacc
  rw [← h14, ← h15] at hacc'
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := (hacc' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf.cap_le
  have hdec' := hdec
  rw [← hdi] at hdec'
  obtain ⟨-, hdiw, -⟩ := MkApp.kid_facts2 hok (by rw [hdec']; rfl)
  have hrdi' : s.regs.rdi.toBitVec.toNat < x.img.us.length := by lia
  simp only [MemF, Cells, StoreCells2, HotCellsApp2, HotCells]
  xrun hk
  ·
    xcut .low
    · exact ⟨hflat, by have h := markOf_low (us := x.img.us) (h := s.regs.rdi.toBitVec.toNat) (by assumption) (by decide); rwa [hdi] at h⟩
    · simp only [MemF, Cells, StoreCells2, HotCellsApp2, HotCells]
      xsep hm
  · xcut .kept
    · exact hflat
    · simp only [MemF, Cells, StoreCells2, HotCellsApp2, HotCells]
      xsep hm

set_option maxHeartbeats 4000000 in
theorem MB.r_low {V : Tables2} {G : TblImg} {en : BitVec 32} {dm dd : Nat} {lows : Gh}
    (hgo : (ConLecheX86.F2.Prove.Walk.GoP.goPC V dm (dd - 16)).Meets (dd - 16) (Kraken.Labels.label! "inst_rev_go_p")) {kl : Nat}
    (hl : XInfixAt ConLecheX86.F2.Prove.Kept.LowCode.code_inst_low kl) (x : Args (imT0E V G en))
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsF V G dm dd lows x R ra t).Region ((rangeN (imT0E V G en) dm dd lows).Outcome dd x R ra t) .low := by
  xenter hl
  obtain ⟨hflat, hmk⟩ := hpre
  obtain ⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept, hF, hcut, hcx'⟩ := id hflat
  obtain ⟨hdft, ⟨hok, hvok, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd32, hrsp32, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hvok1, htok, hsame⟩ := id hvok
  obtain ⟨hvacc1, htacc⟩ := id hvacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hacc' := hacc
  rw [← h14, ← h15] at hacc'
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := (hacc' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf.cap_le
  have hdec' := hdec
  rw [← hdi] at hdec'
  obtain ⟨-, hdiw, -⟩ := MkApp.kid_facts2 hok (by rw [hdec']; rfl)
  have hrdi' : s.regs.rdi.toBitVec.toNat < x.img.us.length := by lia
  have hdxv : s.regs.rdx.toBitVec = BitVec.ofNat 64 x.vs.length := by rw [hdx]; exact rdx_eq hrdx
  have hpw : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by
    rw [hsp]; exact hstk.wr hdd (j := 8) (by lia) (by lia)
  have hdxS : s.regs.rdx.toBitVec.toNat = x.vs.length := by rw [hdx]; exact hrdx
  have hlookOf : (s.regs.rsp.toBitVec + 4096#64).ult x.lim = false → x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat + 4096 := fun h => by
    simp only [BitVec.ult, decide_eq_false_iff_not, hsp, BitVec.toNat_add, BitVec.toNat_ofNat] at h; lia
  have e16 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := sub8_8 _
  have hr' : (s.regs.rsp.toBitVec - 8#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 16 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [MemF]
  rw [grant3 _ (by lia) hdd]
  simp only [Cells, StoreCells2, HotCellsApp2, HotCells]
  xrun hl
  ·
    xcut .kept
    · exact hflat
    · simp only [MemF, Cells, StoreCells2, HotCellsApp2, HotCells, MB.cells_vi]
      rw [grant3 _ (by lia) hdd, sub8_8]
      xsep hm
  ·
    xend
    exact rng_exhN h14 h15 hdf hkept (SepProp.Satisfies.mono (by repeat (first | exact ConLecheX86.F2.Prove.Kept.RangeMF3.af_base | refine ConLecheX86.F2.Prove.Kept.RangeMF3.af_cons ?_)) hm)
  ·
    have hlook := hlookOf (by with_reducible assumption)
    have hroom := hlimr hlook
    have hroot : RootIn x t := rootIn_low (dx := s.regs.rdx.toBitVec) (cx := s.regs.rcx.toBitVec) hok hdec hcx' hcut hdxS (by have h1 := x.size_args; lia) (by rw [hcx]) (by rw [← hdi]; with_reducible assumption)
    have hk0 : x.vs.length ≠ 0 := by have h1 := lbr_above hcx' hcut; have h2 := hroot.2; lia
    xcallHe hgo with (gArgsP x t) (frame := Fp)
    case Fp =>
      exact (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((s.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        (tblCellsE s.regs.r14.toBitVec x.vi.2 en ∗ R))
    case hd => lia
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Walk.GoP.goPC, goMC, gArgsP, gArgsI, ConLecheX86.F2.Prove.Walk.GoP.PlainCells, Cells, StoreCells2, HotCellsApp2, HotCells,
        callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [← h12, ← hsi, ← hbp, e16]
      xent
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      simp only [ConLecheX86.F2.Prove.Walk.GoP.goPC, goMC, gArgsP, gArgsI, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hok, hvok1, hargs, Nat.le_refl _, nofun, nofun, htop, by rw [hdi]; exact hrdi, by rw [hdi]; exact hdec,
        by rw [hcx]; exact hcx', by rw [hdi, hcx]; exact hcut, hlen, hwb, nofun, nofun, hsl.1, by show 48 + dm ≤ x.lim.toNat; lia, ?_, nofun,
        ConLecheX86.F2.Prove.Walk.RestOK.none _ _ _ _⟩, ⟨_, hroot.2, by rw [hcx]; exact (hroot.bound hF).1, (hroot.bound hF).2.2⟩,
        ConLecheX86.F2.Prove.Walk.ClassRoom.of_entry (cls_of_mark (by rw [hdi]; exact hmk)) (by unfold ConLecheX86.F2.Prove.Walk.classRoom; lia)
          (by unfold ConLecheX86.F2.Prove.Walk.classRoom; rw [hr']; lia), by rw [← hsi]⟩
      intro hl
      rw [hr'] at hl ⊢
      have := hlimr (by lia)
      lia
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Walk.GoP.goPC, goMC, gArgsP, gArgsI, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h14, h15]
      exact ⟨hacc, hvacc1, hwacc, hracc⟩
    case hstk =>
      show StackAt (dd - 16) (s.regs.rsp.toBitVec - 8#64 - 8)
      rw [hsp]; exact stk_call hstk (by lia) hdd (Nat.le_refl _)
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨rfl, h14', h15', hdf', hk'⟩ := hends
      exact Runs.done (Or.inl (rng_exhN (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk')
        (any_absorb (any_absorb (any_absorb hm')))))
    case hret =>
      intro s' _
      simp only [ConLecheX86.F2.Prove.Walk.GoP.goPC, goMC]
      refine wpS_openE fun st' => wpS_openE fun img' => wpS_openE fun vi' => wpS_openE fun gen' =>
        wpS_openE fun ws' => wpS_openE fun c' => wpS_pure fun hφ => ?_
      obtain ⟨hrun, hok', hvok', hvacc', hgr, hlen', -, hsl', -, -, hstill⟩ := hφ
      have hrR : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hrS
      have hrP : RdOK (s.regs.rsp.toBitVec - 8#64) 8 := by rw [hsp]; exact hstk.rd hdd (j := 8) (by lia) (by lia)
      simp only [gArgsP, gArgsI, ConLecheX86.F2.Prove.Walk.GoP.PlainCells, callEntry, Reg64s.get64, Reg64s.set64]
      xrun hl
      xend
      simp only [gArgsP, gArgsI, callEntry, Reg64s.get64, Reg64s.set64, afterCall] at hrun hvacc' hgr
      rw [hdi, hcx] at hrun
      have hq := range_go x.size_args hk0 hcut hcx' hrun
      have hx : Ext x.st st' := range_ext hok.wf hdec hargs hq
      refine rng_retN st' img' ((vi', x.vi.2) : V.Img × TblImg) t.regs.r12.toBitVec x.k0
        gen' ws' c' hdd ?_ rfl ⟨hbx, rfl, rfl, h13, h14, h15⟩ hkept
        ⟨hq, hok', ⟨hvok', htok.ext hok.wf hx, hsame⟩, ⟨by rw [← h14]; exact hvacc', htacc⟩, hgr, hlen', fun _ => hsl'⟩ ?_
      · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
        rw [hsp]
      · rw [← hsp, grant3 _ (by lia) hdd, ← h14, ← h15, imT0_cells]
        simp only [Cells, StoreCells2, HotCellsApp2, HotCells]
        simp only [gArgsP, gArgsI, ConLecheX86.F2.Prove.Walk.GoP.PlainCells, StoreCells2, HotCellsApp2, HotCells] at hm
        rw [sub8_8]
        xsep hm

theorem r_low : r_low_stmt := fun hgo hl x R ra t => MB.r_low hgo hl x R ra t

end ConLecheX86.F2.Prove.Kept.RangeMF3
