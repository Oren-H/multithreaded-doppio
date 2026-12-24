import ConLecheX86.Hand.Prove.F5c.ILPXTop2Entry

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2)
open ConLecheX86.Prove.F5c (LPLists ULoc u32Of StackCells StackFit WalkCells kILP)
open ConLecheX86.F2.Prove.F5c (LPArgs LPMem LPPre LPAcc ilpC ilpGoC)
open ConLecheX86.F2.Prove.F5c.ILPTop (IdPair lpMem_eq zext32 ilpPC)
open ConLecheX86.Hand.Lx (LXArgs ilpXC ilpGXC LxOK LxCells LxPairs LxAcc oOvlN oLxBase keyW lxWordsN poolBase
  tblWs poolWs PoolCells TblCells)

namespace ConLecheX86.Hand.Prove.F5c.ILPXTop2

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_npfull {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (hilp : (ilpPC V p).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (x : LXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V x R ra t).Region ((ilpXPC V p).Outcome 0 x R ra t) .npfull := by
  xenter hk
  obtain ⟨hrsp, hrdi, hrsi, hrdx, hrcx, hr12, hr13, hr14, hr15, hdfs, hF, hl, hov0, hne⟩ := hpre
  obtain ⟨hdf, ⟨⟨hok, hvok, hLok, hlen, hwb, hsl⟩, ⟨hks, hvs, hn⟩, hcx, ⟨E, hE⟩, ⟨hlim, hfit⟩, hlx, hlxb, hov, hna⟩,
    ⟨⟨hacc, hvacc, hLacc, hwacc, harea⟩, hlxacc, hovacc⟩, hal⟩ := id hF
  have hd : (x.st.decodeE t.regs.rcx.toBitVec.toNat).isSome := by rw [hE]; rfl
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 48) hfit
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e24 : s.regs.rsp.toBitVec + 24#64 - 24#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e16 : s.regs.rsp.toBitVec + 24#64 - 16#64 = s.regs.rsp.toBitVec + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : s.regs.rsp.toBitVec + 24#64 - 8#64 = s.regs.rsp.toBitVec + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e32 : s.regs.rsp.toBitVec + 24#64 - 32#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [NpMem, ConLecheX86.Hand.Lx.PoolIntern.pm, NpFrame]
  rw [ht, e24, e16, e8, e32, ← hr14, ← hr15]
  have hr0 : RdOK (s.regs.rsp.toBitVec) 8 := hsr.within (by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hr8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := hsr.within (by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hr16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := hsr.within (by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  xrun hk
  xcallRe hilp with x.toLPArgs
  case room => exact 8
  case frame =>
    exact ((s.regs.r14.toBitVec + 536#64) ↦₆₄ᵣ x.ovl) ∗
      ((((s.regs.r14.toBitVec + 3632#64) ↦₆₄ x.lxb) ∗ (poolBase x.lxb ↦₆₄* poolWs x.lxws)) ∗
        TblCells x.lxb (tblWs x.lxws)) ∗
      memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ R
  case hroom => lia
  case hD => decide
  case hal => show (s.regs.rsp.toBitVec + 16#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdfs
  case hargs =>
    simp only [callEntry, Reg64s.get64, Reg64s.set64, hrdi, hrsi, hrdx, hrcx, hr15]
    refine ⟨⟨hok, hvok, hLok, hlen, hwb, hsl⟩, ⟨hks, hvs, hn⟩, hcx, ⟨E, hE⟩, hlim, ?_⟩
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hacc =>
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    rw [hr14, hr15]
    exact ⟨hacc, hvacc, hLacc, hwacc, area_eq (harea.below (n := 16) (by lia)) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
  case hstk =>
    simp only [Reg64s.get64]
    refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨hg, h14', h15', hdf', hk'⟩ := hends
    replace hm' := ConLecheX86.Prove.F5c.ILPGo.any_absorb (ConLecheX86.Prove.F5c.ILPGo.any_absorb
      (ConLecheX86.Prove.F5c.ILPGo.any_absorb (ConLecheX86.Prove.F5c.ILPGo.any_absorb hm')))
    exact Runs.done (Or.inl (top_exhX hg (h14'.trans hr14) (h15'.trans hr15) hdf' Kept.intro hm'))
  case hret =>
    intro s' _
    simp only [ilpPC]
    refine ConLecheX86.Prove.F5c.ILPTop.wpS_open1 fun st' => ConLecheX86.Prove.F5c.ILPTop.wpS_open1 fun img' =>
      ConLecheX86.Prove.F5c.ILPTop.wpS_open1 fun vi' => ConLecheX86.Prove.F5c.ILPTop.wpS_open1 fun gen' =>
      ConLecheX86.Prove.F5c.ILPTop.wpS_open1 fun ws' => ConLecheX86.Prove.F5c.ILPTop.wpS_pure1 fun hφ => ?_
    obtain ⟨hrun, hok', hvok', hvacc', hstep, hlen', hsl', hlv'⟩ := hφ
    simp only [callEntry, Reg64s.get64, Reg64s.set64, hrcx] at hrun
    have hr24 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := hsr.within (by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    have hgr : ConLecheX86.Hand.Lx.Grown x.st st' :=
      ⟨hok.wf2, hok'.wf2, (ConLecheX86.F2.Prove.F5c.instLPWTF2_grows hok.wf2
        (ConLecheX86.F2.Prove.F5c.ILPGo.lvOK_of_OK hLok) hd hrun).2.1⟩
    xrun hk
    xend
    refine top_retX st' img' vi' gen' ws' x.lxws ?_ (by first | rfl | exact hdfs)
      ⟨rfl, rfl, rfl, hr13, hr14, hr15⟩ Kept.intro
      ⟨hrun, hok', hvok', by rw [← hr14]; exact hvacc', hstep, hlen', hsl', hlx.grow hgr, hna, hlv'⟩ ?_
    · rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · have hst2 : x.lo.toNat + 16 ≤ (s.regs.rsp.toBitVec + 24#64).toNat := by rw [← ht]; lia
      rw [ht, ← hr14, ← hr15, lpMem_eq, lxCells_eq, ConLecheX86.Hand.Lx.lxCells_split _ hlx.1, stack2 hst2, e16, e8]
      simp only [lpMem_eq, StoreCells2] at hm
      simp only [StoreCells2, ConLecheX86.Hand.Lx.PoolCells, oOvlN, oLxBase]
      xsep hm
  case hmem =>
    rw [ilpC_pre', lpMem_eq]
    simp only [callEntry, Reg64s.get64, Reg64s.set64, StoreCells2]
    have hstc : x.lo.toNat + 16 ≤ (s.regs.rsp.toBitVec + 8#64).toNat := by
      have : (s.regs.rsp.toBitVec + 8#64).toNat = t.regs.rsp.toBitVec.toNat - 16 := by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      lia
    rw [show s.regs.rsp.toBitVec + 16#64 - (8 : BitVec 64) = s.regs.rsp.toBitVec + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec + 16#64 - 8#64 = s.regs.rsp.toBitVec + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), stack2 hstc,
      show s.regs.rsp.toBitVec + 8#64 - 16#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec + 8#64 - 8#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xent

end ConLecheX86.Hand.Prove.F5c.ILPXTop2
