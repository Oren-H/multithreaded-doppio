import ConLecheX86.Hand.Prove.F5c.ILPXTop2Cuts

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
open ConLecheX86.Hand.Lx (LXArgs ilpXC ilpGXC LxOK LxCells LxPairs LxAcc oOvlN oLxBase keyW lxWordsN)

namespace ConLecheX86.Hand.Prove.F5c.ILPXTop2

variable [XHost]

theorem ilpC_pre' (V : Tables2) (p : Prop) (x : LPArgs V) (t : MachineData) :
    (ilpPC V p).pre x t = LPMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.img x.vi
      x.gen x.ws := rfl

theorem area_eq {lo a b : BitVec 64} (h : StackArea lo a) (e : a = b) : StackArea lo b := e ▸ h

set_option maxHeartbeats 4000000 in
theorem r_entry {V : Tables2} {p : Prop} {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (hilp : (ilpPC V p).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (x : LXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V x R ra t).Region ((ilpXPC V p).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hst, hF⟩ := hpre
  subst hst
  obtain ⟨hdf, ⟨⟨hok, hvok, hLok, hlen, hwb, hsl⟩, ⟨hks, hvs, hn⟩, hcx, ⟨E, hE⟩, ⟨hlim, hfit⟩, hlx, hlxb, hov, hna⟩,
    ⟨⟨hacc, hvacc, hLacc, hwacc, harea⟩, hlxacc, hovacc⟩, hal⟩ := id hF
  have hd : (x.st.decodeE s.regs.rcx.toBitVec.toNat).isSome := by rw [hE]; rfl
  obtain ⟨-, hcw, -⟩ := kid_facts2 hok hd
  have hB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hacc.2.1
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 48) hfit
  have hlp := ConLecheX86.F2.Prove.F5c.ILPTop.lp_bit hok hd
  have hovr : RdOK (s.regs.r14.toBitVec + 536#64) 8 := hovacc
  rw [ilpXC_pre, lpMem_eq]
  simp only [StoreCells2, oOvlN]
  xstep 2
  xstep 1
  ·
    have h16 : x.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat := by lia
    rw [stack2 h16]
    xrun hk
    xcallRe hilp with x.toLPArgs
    case room => exact 8
    case frame =>
      exact ((s.regs.r14.toBitVec + 536#64) ↦₆₄ᵣ x.ovl) ∗ LxCells s.regs.r14.toBitVec x.lxb x.lxws ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R
    case hroom => lia
    case hD => decide
    case hmem =>
      rw [ilpC_pre', lpMem_eq]
      simp only [callEntry, Reg64s.get64, Reg64s.set64, StoreCells2]
      rw [show s.regs.rsp.toBitVec - 8#64 - (8 : BitVec 64) = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 8#64 - 8#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xent
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      simp only [callEntry, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hok, hvok, hLok, hlen, hwb, hsl⟩, ⟨hks, hvs, hn⟩, hcx, ⟨E, hE⟩, hlim, ?_⟩
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hacc =>
      simp only [callEntry, Reg64s.get64, Reg64s.set64]
      exact ⟨hacc, hvacc, hLacc, hwacc, area_eq (harea.below (n := 16) (by lia)) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
    case hstk =>
      simp only [Reg64s.get64]
      refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨hg, h14', h15', hdf', hk'⟩ := hends
      replace hm' := ConLecheX86.Prove.F5c.ILPGo.any_absorb (ConLecheX86.Prove.F5c.ILPGo.any_absorb
        (ConLecheX86.Prove.F5c.ILPGo.any_absorb (ConLecheX86.Prove.F5c.ILPGo.any_absorb hm')))
      exact Runs.done (Or.inl (top_exhX hg h14' h15' hdf'
        (ConLecheX86.Prove.F5c.ILPTop.kept_trans ⟨rfl, rfl, rfl, rfl⟩ hk') hm'))
    case hret =>
      intro s' _
      simp only [ilpPC]
      refine ConLecheX86.Prove.F5c.ILPTop.wpS_open1 fun st' => ConLecheX86.Prove.F5c.ILPTop.wpS_open1 fun img' =>
        ConLecheX86.Prove.F5c.ILPTop.wpS_open1 fun vi' => ConLecheX86.Prove.F5c.ILPTop.wpS_open1 fun gen' =>
        ConLecheX86.Prove.F5c.ILPTop.wpS_open1 fun ws' => ConLecheX86.Prove.F5c.ILPTop.wpS_pure1 fun hφ => ?_
      obtain ⟨hrun, hok', hvok', hvacc', hstep, hlen', hsl', hlv'⟩ := hφ
      have hr0 : RdOK s.regs.rsp.toBitVec 8 := hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      have hgr : ConLecheX86.Hand.Lx.Grown x.st st' :=
        ⟨hok.wf2, hok'.wf2, (ConLecheX86.F2.Prove.F5c.instLPWTF2_grows hok.wf2
          (ConLecheX86.F2.Prove.F5c.ILPGo.lvOK_of_OK hLok) hd hrun).2.1⟩
      xrun hk
      xend
      refine top_retX st' img' vi' gen' ws' x.lxws ?_ (by first | rfl | exact hdf)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
        ⟨hrun, hok', hvok', hvacc', hstep, hlen', hsl', hlx.grow hgr, hna, hlv'⟩ ?_
      · ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · rw [lpMem_eq, stack2 h16]
        simp only [lpMem_eq, StoreCells2] at hm
        simp only [StoreCells2]
        xsep hm
  ·
    have hov0 : x.ovl = 0#64 := by assumption
    xrun hk
    ·
      have h1 : (x.img.us.getD s.regs.rcx.toBitVec.toNat 0#32 &&& 512#32 == 0#32) = false := by assumption
      have hl : x.st.hasLP s.regs.rcx.toBitVec.toNat = true := by
        rw [hlp] at h1; simpa using h1
      xcut (.idl 0)
      · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hF, rfl, hl, hov0, rfl⟩,
          by first | rfl | trivial, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      · rw [ilpXC_pre, lpMem_eq]
        simp only [StoreCells2, oOvlN]
        xsep hm
      · lia
    ·
      have h1 : x.img.us.getD s.regs.rcx.toBitVec.toNat 0#32 &&& 512#32 = 0#32 := by assumption
      have hl : x.st.hasLP s.regs.rcx.toBitVec.toNat = false := by
        have h2 := hlp; rw [h1] at h2; simpa using h2
      xend
      refine top_retX x.st x.img x.vi x.gen x.ws x.lxws rfl hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
        ⟨?_, hok, hvok, hvacc, ConLecheX86.F2.Prove.F5c.ILPGo.StoreStep.refl _ _, hlen, hsl, hlx, hna,
          fun _ => LiveFrom.refl _ _ _⟩ ?_
      · rw [ConLecheX86.F2.Prove.F5c.ILPTop.wt_cut hl]
        show some (s.regs.rcx.toBitVec.toNat, x.st) =
          some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat, x.st)
        rw [zext32 hcx]
      · rw [lpMem_eq]
        simp only [StoreCells2, oOvlN]
        xsep hm

end ConLecheX86.Hand.Prove.F5c.ILPXTop2
