import ConLecheX86.Hand.Prove.F5c.ILPXConst2
import ConLecheX86.Hand.Lx.Image
import ConLecheX86.Hand.Lx.ModelG

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2 cacheWords2)
open ConLecheX86.F2.Prove.Store (mkConstVC mkLListVC)
open ConLecheX86.Prove.F5c (LPLists ULoc WalkCells StackCells StackFit LvOK u32Of)
open ConLecheX86.Prove.F5c.ILPGo (Frame7 bufAt stackCells_room stackCells_split stackCells_below)
open ConLecheX86.Prove.F5c.ILPGo.Const (fr_addr limitCell_eq name_lt32 const_kids ofNat_toNat_of_lt region_w32
  exitS_carve drop_of ls_elem_dec isSomeL_ext take_set_succ w32_region buf_split buf_merge ce_rdi' wpS_rd_intro)
open ConLecheX86.Hand.Prove.F5c.ILPX.Sort (SRest storeCells_eq lvlSubstC_pre_eq lvlSubstC_post_eq ofArgs_eq ce_r15'
  ce_r14' ce_rsp' get_rsp wpS_open3 drop_to area_at lvl_lt32)
open ConLecheX86.Hand.Prove.F5c.ILPX.Put2 (rdTag2 rdKS2 rdR2 recN_cell ks_ne_of_rec pa_lt_of_rec)

namespace ConLecheX86.Hand.Prove.F5c.ILPX.GxC

open ConLecheX86.Hand.Lx

/-- A u32 word, zero-extended. -/
theorem ofNat_toNat32 (r : BitVec 32) : BitVec.ofNat 64 r.toNat = BitVec.setWidth 64 r := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]

end ConLecheX86.Hand.Prove.F5c.ILPX.GxC

namespace ConLecheX86.Hand.Prove.F5c.ILPX

open ConLecheX86.Hand.Lx ConLecheX86.Hand.Prove.F5c.GxFacts
open ConLecheX86.F2.Prove.F5c ILPX.Const

variable [XHost]

set_option linter.unusedVariables false in
set_option maxHeartbeats 4000000 in
theorem r_const {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (H : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (n vs : Nat)
    (w0 w1 w2 w3 : BitVec 64) :
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.const n vs w0 w1 w2 w3) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlimt⟩, h13, hmiss⟩, hv⟩ := hpre
  obtain ⟨hdft, ⟨⟨hpp, hpairs, hsh, htab, hlxb, hrbx, hrbp, hr12, hrdi, ⟨E, hdecE⟩, hlp, hfit⟩, hbnd⟩, hacc, hal⟩ := id hF
  obtain ⟨hok, hvok, hLok, hwl, hwb, hsl⟩ := id hpp
  obtain ⟨hxb, hksq, hvsq, hvlu, hpool, hpa1, hrec, hrecN, hus0, hus, hxn1, hxn32⟩ := id hpairs
  obtain ⟨⟨hsa, hva, hla, hwa, harea⟩, hlxacc⟩ := id hacc
  have hcs : cStackSlack = 331776 := rfl
  have hfit1 := hfit.1
  obtain ⟨-, hfl, hwd, hh32⟩ := ConLecheX86.F2.Prove.Walk.LiftGo.node_words hok hv
  have hfl' : u64At x.img.us (s.regs.r13.toBitVec.toNat + 2) = pack n vs := by rw [h13]; exact hfl
  have hu8 : (Node.e (.const n vs)).units = 8 := by simp [Node.units, Node.small, Node.words]
  have hwd2 : t.regs.rdi.toBitVec.toNat + 8 ≤ x.img.us.length := by rw [hu8] at hwd; exact hwd
  have hwd' : s.regs.r13.toBitVec.toNat + 3 < x.img.us.length := by rw [h13]; lia
  have hB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hsa.arena
  obtain ⟨hdn, hdls⟩ := const_kids hok.wf hv
  have hn32 := name_lt32 hok.wf hdn
  obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hdls
  obtain ⟨hs, hvl, -, -⟩ := ConLecheX86.Link.decodeLs_inv hL
  obtain ⟨-, ⟨hfl1, hfli⟩, hlw, hvs32, hlen32⟩ := ls_words hok hvl
  obtain ⟨eN0, eV0⟩ := const_units hfl' hn32
  have eT : BitVec.setWidth 64 (x.img.us.getD (s.regs.r13.toBitVec.toNat + 3) 0#32) = BitVec.ofNat 64 vs := by
    rw [eV0]; exact setWidth_ofNat32 hvs32
  have eL : BitVec.setWidth 64 (x.img.us.getD (s.regs.r13.toBitVec.toNat + 2) 0#32) = BitVec.ofNat 64 n := by
    rw [eN0]; exact setWidth_ofNat32 hn32
  have hT : (BitVec.setWidth 64 (x.img.us.getD (s.regs.r13.toBitVec.toNat + 3) 0#32)).toNat = vs := by
    rw [eT]; exact ofNat_toNat_of_lt hvs32
  have haw : (BitVec.setWidth 64 (x.img.us.getD (s.regs.r13.toBitVec.toNat + 3) 0#32)).toNat < x.img.us.length := by
    rw [hT]; lia
  have hsp' : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 56 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hfr : StackAt 56 t.regs.rsp.toBitVec := harea.guard (by lia)
  have hfw : WrOK s.regs.rsp.toBitVec 64 := by rw [hsp]; exact hfr.2
  have hfr' : RdOK s.regs.rsp.toBitVec 64 := by rw [hsp]; exact hfr.1
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  have hOK0 : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x) := LS.OK.ofArgs hpp hsh htab hva
  rw [mem7_fr hsp, ← h15, ← h14, ofArgs_eq, limitCell_eq]
  xrunH hk
  ·
    rename_i _ hz
    rw [hT] at hz
    have hc : x.st.hasLP vs = false := (lp_iff_ls hok hvl).1 hz
    xcut (.constMk n vs vs (LS.ofArgs x) w2 w3)
    · exact ⟨⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlimt⟩, hmiss, hv,
        lsx_cut (s := LS.msX x (LS.ofArgs x)) hc, hvs32, hdls, hOK0⟩
    · rw [mem7_fr hsp, ← h15, ← h14, ofArgs_eq, limitCell_eq]
      rw [eT, eL] at hm
      xsep hm
  ·
    rename_i _ hz _ _ _ _ _ _ _ _
    rw [hT] at hz
    have hne0 : ¬ (x.img.us.getD vs 0#32 &&& 512#32 = 0#32) := by
      intro h; rw [h] at hz; exact absurd hz (by decide)
    have hlpv : x.st.hasLP vs = true := by
      cases hb : x.st.hasLP vs
      · exact absurd ((lp_iff_ls hok hvl).2 hb) hne0
      · rfl
    have hk12 : s.regs.r12.toBitVec = keyW x.us x.n := by rw [h12]; exact hr12
    have hrax : (BitVec.ofNat 64 vs).toNat = vs := ofNat_toNat_of_lt hvs32
    have hksv : s.regs.rbx.toBitVec = x.L.xb + BitVec.ofNat 64 (4 * x.pa) := by
      rw [hbx, hrbx, hksq]; rfl
    have hpa4 : 4 * x.pa < 2 ^ 32 := pa_lt_of_rec hpool hrec
    have hoff : BitVec.setWidth 64 (BitVec.setWidth 32 (((keyW x.us x.n ^^^ BitVec.ofNat 64 vs) * LHK) >>> 20) &&& 16777200#32) =
        BitVec.ofNat 64 (16 * slOf (keyAt x.L.xws x.us x.n x.pa) vs) :=
      ConLecheX86.Hand.Prove.F5c.GxFacts.lx_off _
    rw [eT, hk12, hoff]
    simp only [LxTCells, TblCells, oLxBase]
    have hlxl : x.tws.length = 2097152 := hsh.1
    have hj20 : slOf (keyAt x.L.xws x.us x.n x.pa) vs < 2 ^ 20 := lxSlot_lt _
    have hlx : x.lxb = s.regs.r14.toBitVec + oLxTab := by rw [h14]; exact hlxacc.2.2
    obtain ⟨j, hj⟩ : ∃ j, slOf (keyAt x.L.xws x.us x.n x.pa) vs = j := ⟨_, rfl⟩
    rw [hj] at hj20 ⊢
    have hea0 : (s.regs.r14.toBitVec + BitVec.ofNat 64 (16 * j) + 301989888#64 - x.lxb).toNat = 16 * j := lx_ea0 hlx hj20
    have hea8 : (s.regs.r14.toBitVec + BitVec.ofNat 64 (16 * j) + 301989896#64 - x.lxb).toNat = 16 * j + 8 := lx_ea8 hlx hj20
    have hea12 : (s.regs.r14.toBitVec + BitVec.ofNat 64 (16 * j) + 301989900#64 - x.lxb).toNat = 16 * j + 12 := lx_ea12 hlx hj20
    obtain ⟨o, ho⟩ : ∃ o, BitVec.ofNat 64 (16 * j) = o := ⟨_, rfl⟩
    rw [ho] at hea0 hea8 hea12 ⊢
    have hlxw : x.lxb.toNat + 8 * 4194304 ≤ 2 ^ 64 := hlxb
    have hok0 : RdOK (s.regs.r14.toBitVec + o + 301989888#64) 8 := RdOK.within_wr hlxacc.1 (by rw [hea0]; simp only [lxWordsN]; lia)
    refine wpS_rd_intro (a := s.regs.r14.toBitVec + o + 301989888#64) (w := .W64) (v := lxTag x.tws j)
      (rdTag2 (F := ?_) (by xent) hea0 (by lia)) (fun hrdT => ?_)
    xstep 2
    all_goals clear hrdT hok0 hea0
    ·
      rename_i hb
      have hne : lxTag x.tws j ≠ keyW x.us x.n ^^^ BitVec.ofNat 64 vs := beq_eq_false_iff_ne.mp hb
      have hlm : lxHit (slOf x.key) x.key (lxImg x.L.xb x.tws x.L.xws) vs = none :=
        lxHit_none_of_ne (k := x.key) hj hvs32 hus hxn32 hsh hj20 (Or.inl hne)
      xcut (.lmiss n vs w2 w3)
      · exact ⟨⟨⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlimt⟩, h13, hmiss⟩, hv, hlpv, hrax, hlm⟩
      · rw [mem7_fr hsp, ← h15, ← h14, ofArgs_eq, limitCell_eq]
        simp only [LxTCells, TblCells, oLxBase]
        rw [eL] at hm
        xsep hm
    · have hok8 : RdOK (s.regs.r14.toBitVec + o + 301989896#64) 4 := RdOK.within_wr hlxacc.1 (by rw [hea8]; simp only [lxWordsN]; lia)
      refine wpS_rd_intro (a := s.regs.r14.toBitVec + o + 301989896#64) (w := .W32) (v := lxKS x.tws j)
        (rdKS2 (F := ?_) (by xent) hea8 (by lia)) (fun hrdK => ?_)
      xstep 2
      all_goals clear hrdK hok8 hea8
      ·
        rename_i hT' hKS
        have hne : lxKS x.tws j ≠ (x.L.xb + BitVec.ofNat 64 (4 * x.pa)).setWidth 32 := by
          rw [← hksv]; exact beq_eq_false_iff_ne.mp hKS
        have hlm : lxHit (slOf x.key) x.key (lxImg x.L.xb x.tws x.L.xws) vs = none :=
          lxHit_none_of_ne (k := x.key) hj hvs32 hus hxn32 hsh hj20 (Or.inr hne)
        xcut (.lmiss n vs w2 w3)
        · exact ⟨⟨⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlimt⟩, h13, hmiss⟩, hv, hlpv, hrax, hlm⟩
        · rw [mem7_fr hsp, ← h15, ← h14, ofArgs_eq, limitCell_eq]
          simp only [LxTCells, TblCells, oLxBase]
          rw [eL] at hm
          xsep hm
      · have hok12 : RdOK (s.regs.r14.toBitVec + o + 301989900#64) 4 := RdOK.within_wr hlxacc.1 (by rw [hea12]; simp only [lxWordsN]; lia)
        refine wpS_rd_intro (a := s.regs.r14.toBitVec + o + 301989900#64) (w := .W32) (v := lxR x.tws j)
          (rdR2 (F := ?_) (by xent) hea12 (by lia)) (fun hrdR => ?_)
        xstep 1
        clear hrdR hok12 hea12
        xrunH hk
        rename_i hT' hKS
        have hks' : lxKS x.tws j = (x.L.xb + BitVec.ofNat 64 (4 * x.pa)).setWidth 32 := by
          rw [← hksv]; exact hKS
        have hN : u32Of x.L.xws (x.pa - 1) = x.n := by rw [← recN_cell]; exact hrecN
        have hh : lxHit (slOf x.key) x.key (lxImg x.L.xb x.tws x.L.xws) vs = some (lxR x.tws j).toNat :=
          lxHit_of_match (k := x.key) hj hvs32 hus hxn32 hpa4 rfl hN hT' hks'
            (by rw [hks']; exact ks_ne_of_rec hpa1 hrec)
        have hdlr := ConLecheX86.Hand.Lx.lxHit_decLs htab hh hdls
        xcut (.constMk n vs (lxR x.tws j).toNat (LS.ofArgs x) w2 w3)
        · exact ⟨⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlimt⟩, hmiss, hv,
            lsx_hit (s := LS.msX x (LS.ofArgs x)) hlpv hh, (lxR x.tws j).isLt, hdlr, hOK0⟩
        · rw [mem7_fr hsp, ← h15, ← h14, ofArgs_eq, limitCell_eq,
            ConLecheX86.Hand.Prove.F5c.ILPX.GxC.ofNat_toNat32 (lxR x.tws j)]
          simp only [LxTCells, TblCells, oLxBase]
          rw [eL] at hm
          xsep hm

end ConLecheX86.Hand.Prove.F5c.ILPX
