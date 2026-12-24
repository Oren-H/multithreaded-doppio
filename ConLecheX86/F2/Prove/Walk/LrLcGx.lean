import ConLecheX86.F2.Prove.Walk.LrLcFacts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.Prove.F5c (LvOK ULoc u32Of StackCells StackFit WalkCells)
open ConLecheX86.Hand.Lx
open ConLecheX86.Hand.Prove.F5c.ILPXTop2 (gxOwn gxQ gxQ' gxQ'_noRO lend_in6 lend_out6 wpS_openO wpS_pureO own_ext own_arena pool_rd)

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable [XHost] {V : Tables2} {p : PinP}

/-- `inst_lparams_gx` with its lists owned by the caller and lent read-only. -/
def gxOwnG (V : Tables2) : Contract (GXArgs V) := lendC (ilpGXC V) (fun x _ => gxOwn x) gxQ gxQ'

theorem gxOwnG_meets {d : Nat} {e : Int64} (h : (ilpGXC V).Meets d e) : (gxOwnG V).Meets d e := by
  unfold gxOwnG
  refine meets_lend h _ (fun x _ => x.L.cells) gxQ gxQ' (fun x _ => ConLecheX86.Prove.F5c.LPLend.lends_lists x.L)
    (fun x t => ?_) (fun x t s => ?_) gxQ'_noRO
  · show _ ⊢ LxTCells _ _ _ ∗ ConLecheX86.F2.Prove.F5c.LPMem _ _ _ _ _ _ _ _
    rw [ConLecheX86.F2.Prove.F5c.CtAt.Facts.lpMem_eq]; exact lend_in6
  · simp only [ilpGXC, ilpAskC, gxQ', ConLecheX86.F2.Prove.F5c.LPMem, sepExists_sepConj]
    refine sepExists_elim fun a => entails_trans ?_ (sepExists_intro a)
    refine sepExists_elim fun a => entails_trans ?_ (sepExists_intro a)
    refine sepExists_elim fun a => entails_trans ?_ (sepExists_intro a)
    refine sepExists_elim fun a => entails_trans ?_ (sepExists_intro a)
    rw [sepConj_assoc]
    exact sepConj_mono_right lend_out6

theorem gxOwnG_pre (x : GXArgs V) (t : MachineData) : (gxOwnG V).pre x t = (gxOwn x ∗ gxQ x t) := rfl

theorem gxOwnG_post (x : GXArgs V) (t s : MachineData) : (gxOwnG V).post x t s = (gxOwn x ∗ gxQ' x t s) := rfl

set_option maxHeartbeats 4000000 in
theorem r_lc_gx {dm dd k : Nat} (hk : XInfixAt LrCode.code_inst_lr_lc k) (hgx : (ilpGXC V).Meets 0 (Kraken.Labels.label! "inst_lparams_gx"))
    {x : LrArgs V (lvSide p)} (R : SepProp) (ra : Int64) (t : MachineData)
    (G : LcG dm dd x t) {pb : BitVec 64} {tws pws : List (BitVec 64)} (hpb : poolBase p.lxb = pb) (htws : tblWs (LSt.init x).lxw = tws)
    (hpws : poolWs (LSt.init x).lxw = pws) :
    (lcCuts dm dd x R ra t pb tws pws).Region (PostLc V p dm dd x R ra t) .gx := by
  xenter hk
  obtain ⟨⟨hrsp, hrdi, hrbx, hrbp, hr12, hr13, hr14, hr15, hdf⟩, hp, hdx, hcx, hmiss⟩ := hpre
  have hside := G.side
  obtain ⟨hP, hh32, hE, hlp, -, -, -⟩ := id G.args
  obtain ⟨hsa, hva, hwa, -, -, hlxa, hpin, henv⟩ := id G.acc
  obtain ⟨hL, hpairs, hsh, hent, hkey, hpl, hpool, hfit⟩ := gxA_ok G hp hpb htws hpws
  obtain ⟨-, hlo1, hlo2, -⟩ := G.low
  have harea := G.area
  have hal := G.al
  have h12 : s.regs.r12.toBitVec = p.pin := by rw [hr12]; exact hP.r12
  have hp0 : RdOK s.regs.r12.toBitVec 8 := by rw [h12]; exact hpin.within (by simp)
  have hp8 : RdOK (s.regs.r12.toBitVec + 8#64) 8 := by rw [h12]; exact hpin.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hp16 : RdOK (s.regs.r12.toBitVec + 16#64) 8 := by rw [h12]; exact hpin.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have h32 : (lowB dm x).toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 48) (by lia)
  rw [← hrsp] at hsr hsw
  have hw : p.w0 = pb + BitVec.ofNat 64 (4 * p.pa) := by unfold PinP.w0; rw [ite_eq_left hp, hpb]
  have hrdp : RdOK pb (8 * pws.length) := by rw [← hpb]; exact pool_rd hlxa.1 hpl
  simp only [lcAt, lcMem]
  rw [ConLecheX86.Prove.F5c.ILPTop.stack4 h32, ← hr14, ← hr15, ← h12, ← hrsp]
  xrun hk
  have hrsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := congrArg _ hrsp
  have hd : (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome := Option.isSome_of_eq_some hE
  have e32 : s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e32' : s.regs.rsp.toBitVec - 24#64 - (8 : BitVec 64) = s.regs.rsp.toBitVec - 32#64 := e32
  xcallRe (gxOwnG_meets hgx) with (gxA x dm pb tws pws)
  case room => exact 8
  case frame =>
    exact ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗ (((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
      (((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (underB dm dd x t ∗
        (((s.regs.r12.toBitVec ↦₆₄ p.w0) ∗ (((s.regs.r12.toBitVec + 8#64) ↦₆₄ (s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (p.usn + 4)))) ∗
          (((s.regs.r12.toBitVec + 16#64) ↦₆₄ keyW p.usn p.ks.length) ∗ ((s.regs.r12.toBitVec + 24#64) ↦₆₄ BitVec.ofNat 64 p.L)))) ∗
          (ConLecheX86.Prove.Env.EnvCells s.regs.r14.toBitVec p.e ∗ (restMem x s.regs.r14.toBitVec x.ws ∗ R)))))))
  case hroom => lia
  case hD => decide
  case hdf => exact hdf
  case hmem =>
    rw [gxOwnG_pre]
    simp only [gxOwn, gxQ, gxA, LxTCells, TblCells, LimitCell, ConLecheX86.Prove.F5c.WalkCells, own_ext, own_arena, sepConj_emp, oLxBase, callEntry, Reg64s.get64, Reg64s.set64, e32, e32']
    xent
  case hal =>
    show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
    rw [hrsp']; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hargs =>
    refine ⟨⟨hL, hpairs, hsh, LxAll.dec hP.ok.wf2 hent, hside.fix.lxb, hw, rfl, rfl, ?_, ?_, ?_, hlo1, ?_⟩, hdx, hcx, hmiss⟩
    · show s.regs.rdi.toBitVec.toNat < 2 ^ 32
      rw [hrdi]; exact hh32
    · show ∃ E, x.st.decodeE s.regs.rdi.toBitVec.toNat = some E
      rw [hrdi]; exact ⟨_, hE⟩
    · show x.st.hasLP s.regs.rdi.toBitVec.toNat = true
      rw [hrdi]; exact hlp
    · show (lowB dm x).toNat + 0 ≤ (s.regs.rsp.toBitVec - 24#64 - 8#64).toNat
      rw [e32, hrsp']; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hacc =>
    refine ⟨⟨?_, ?_, ⟨hrdp, trivial, trivial⟩, hwa, ?_⟩, ?_⟩
    · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img
      rw [hr14, hr15]; exact hsa
    · show V.acc s.regs.r14.toBitVec x.vi
      rw [hr14]; exact hva
    · show StackArea (lowB dm x) (s.regs.rsp.toBitVec - 24#64 - 8#64)
      rw [e32, hrsp']; exact harea.below (n := 32) (by lia)
    · show LxAcc s.regs.r14.toBitVec p.lxb
      rw [hr14]; exact hlxa
  case hstk =>
    simp only [Reg64s.get64]
    refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨hg, h14', h15', hdf', -⟩ := hends
    refine Runs.done (Or.inl (lc_exh hg (h14'.trans hr14) (h15'.trans hr15) hdf' (Satisfies.mono ?_ hm')))
    refine SepProp.entails_trans (Entails.of_eq ?_) (sepConj_mono_left (entails_anyHeap (anyHeap ∗ (((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
      (((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗ (((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (underB dm dd x t ∗
        (((s.regs.r12.toBitVec ↦₆₄ p.w0) ∗ (((s.regs.r12.toBitVec + 8#64) ↦₆₄ (s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (p.usn + 4)))) ∗
          (((s.regs.r12.toBitVec + 16#64) ↦₆₄ keyW p.usn p.ks.length) ∗ ((s.regs.r12.toBitVec + 24#64) ↦₆₄ BitVec.ofNat 64 p.L)))) ∗
          (ConLecheX86.Prove.Env.EnvCells s.regs.r14.toBitVec p.e ∗ restMem x s.regs.r14.toBitVec x.ws))))))))))
    ac_rfl
  case hret =>
    intro s' _
    rw [gxOwnG_post]
    simp only [gxQ']
    refine wpS_openO fun st' => wpS_openO fun img' => wpS_openO fun vi' => wpS_openO fun tws' => wpS_pureO fun hφ => ?_
    obtain ⟨hgo, hok', hvok', hvacc', hstep, hsh', -⟩ := hφ
    have hvacc : V.acc t.regs.r14.toBitVec vi' := by rw [← hr14]; exact hvacc'
    have hgo1 : gxGo (slOf (keyAt pws p.usn p.ks.length p.pa)) (keyAt pws p.usn p.ks.length p.pa) p.ks p.us t.regs.rdi.toBitVec.toNat
        { st := x.st, lx := lxImg pb tws pws } = some (s'.regs.rax.toBitVec.toNat, { st := st', lx := lxImg pb tws' pws }) := by
      rw [← hrdi]; exact hgo
    obtain ⟨hrun, hfix, hent', hgr⟩ := lp_of_gx (s := { st := x.st, lx := lxImg pb tws pws }) (s' := { st := st', lx := lxImg pb tws' pws }) hP.ok.wf2
      hside.lv hd hlp hkey hent hgo1
    have htl : tws'.length = lxTblWordsN := hsh'.1
    have hlx' : LxOK st' p.lxb (tws' ++ pws) := by
      subst hpb; exact LxOK.ofParts hpl hsh' hpool hent'
    have hok1 : LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec { LSt.init x with st := st', img := img', vi := vi' } :=
      G.init.step hok' hvok' hvacc hstep.1 hgr.2.2
    have hok2 := hok1.lx (ws' := tws' ++ pws) hlx' (by rw [poolWs_append htl]; exact hpws.symm)
    have hq0 : RdOK s.regs.rsp.toBitVec 8 := hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    have hq8 : RdOK (s.regs.rsp.toBitVec - 8#64) 8 := hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    have hq16 : RdOK (s.regs.rsp.toBitVec - 16#64) 8 := hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    have hq24 : RdOK (s.regs.rsp.toBitVec - 24#64) 8 := hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    simp only [gxOwn, gxA, LxTCells, TblCells, LimitCell, ConLecheX86.Prove.F5c.WalkCells, own_ext, own_arena, sepConj_emp, oLxBase, callEntry, Reg64s.get64, Reg64s.set64, e32, e32']
    xrun hk
    xend
    refine lc_ret G { LSt.init x with st := st', img := img', vi := vi', li := tws' ++ pws } hpb (tblWs_append htl) (poolWs_append htl) ?_
      (by first | rfl | exact hdf) ⟨hrbx, hrbp, hr12, hr13, hr14, hr15⟩ hrun hfix (lpGo_dec hP.ok.wf2 hside.lv hd hrun) hok2 ?_
    · show s.regs.rsp.toBitVec + 8#64 = _
      rw [hrsp]
    · simp only [lcAt, lcMem, LSt.init]
      refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (ConLecheX86.Prove.F5c.ILPTop.stack_close h32 s.regs.r12.toBitVec s.regs.rbp.toBitVec s.regs.rbx.toBitVec))) ?_
      rw [← hr14, ← hr15, ← h12, ← hrsp]
      xsep hm

end ConLecheX86.F2.Prove.Walk.Lr
