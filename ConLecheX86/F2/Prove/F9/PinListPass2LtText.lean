import ConLecheX86.F2.Prove.F9.PinListPass2Lt
import ConLecheX86.Prove.F9.PinLinkOkText
import ConLecheX86.Prove.F9.PinListSpecText
import ConLecheX86.Prove.F9.BlkMemberText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open_if_ns ConLecheX86.Model.Builtin
open ConLecheX86.Link
open ConLecheX86.Prove.Store ConLecheX86.Prove.F9.Pin
open_if_ns ConLecheX86.Prove.F9.PinsB
open ConLecheX86.Prove.F1.Decl
open_if_ns ConLecheX86.F2.Prove.F9.PinsB

namespace ConLecheX86.F2.Prove.F9.PinList

open_if_ns ConLecheX86.Prove.F9.PinList
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinList
variable [XHost]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem r_lt {k : Nat} (hk : XInfixAt ConLecheX86.Text.F9A2.fn.pin_list_ok k)
    (hL : LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq"))
    (hE : (Exh.exh ConLecheX86.F2.Prove.F9.PinEq.eqeC).Meets 0 (Kraken.Labels.label! "pin_eqe"))
    (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) :
    (cuts2 x R ra t).Region (pinListX.Outcome 0 x R ra t) (.lt j) := by
  have hBM := BlkMember.blk_member_meets hk
  have hPL := PinLinkOk.pin_link_ok_meets hk
  rw [code_in_text] at hk
  replace hk := hk.append_left
  xenter hk
  obtain ⟨lp0, ⟨hF, hlp0, hbx, h12, hbpn, hdone⟩, hbplt, hbpge, hjlt, hrules, hdi, hsi, hcxle, hqs⟩ := hpre
  clear hmem
  refine ConLecheX86.Prove.F9.PinList.lt_wpS_openTop (fun tt => ?_)
  have hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120#64 := hF.rsp
  obtain ⟨hrdS, hwrS⟩ := hF.area.guard hF.stk
  have hea : t.regs.rsp.toBitVec - BitVec.ofNat 64 128 = s.regs.rsp.toBitVec - 8#64 := by
    rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [hea] at hrdS hwrS
  have haccH := hF.accH
  have haccBlk := hF.accBlk
  have haccBB := hF.accBB
  have h14 := hF.r14
  simp only [M2, Frame, LCells]
  have hr14 : s.regs.r14 = t.regs.r14 := UInt64.toBitVec_inj.mp (by rw [hF.r14, hF.t14])
  have hr15 : s.regs.r15 = t.regs.r15 := UInt64.toBitVec_inj.mp (by rw [hF.r15, hF.t15])
  have hn64 : x.n < 2 ^ 64 := by have := hF.n16; lia
  xstep 4
  rotate_left
  ·
    have hne : (s.regs.rcx.toBitVec == BitVec.ofNat 64 x.n) = false := by assumption
    simp only [beq_eq_false_iff_ne, ne_eq] at hne
    have hq : s.regs.rcx.toBitVec.toNat < x.n := by
      have := BlkMember.ne_ofNat hn64 hne; lia
    have hmul : s.regs.rcx.toBitVec * 128#64 =
        BitVec.ofNat 64 (128 * s.regs.rcx.toBitVec.toNat) :=
      ConLecheX86.Prove.F9.PinList.lt_mul128 _ (by have := hF.n16; lia)
    obtain ⟨-, -, hhb⟩ := lt_pin_view hF hq
    have rP : X86WP.MemRd
        (SepProp.Satisfies (M2 x R ra t s.regs.rsp.toBitVec (BitVec.ofNat 64 j)
          (x.d.bb + BitVec.ofNat 64 (8 * Lv x 0)) tt))
        (s.regs.rsi.toBitVec + s.regs.rcx.toBitVec * 128#64 + 4#64) .W32
        (x.hs.getD (recBase (x.r0 + s.regs.rcx.toBitVec.toNat) + 1) 0#32) :=
      BasisHitAt.rd_slot (a := x.S + 8192#64) (vs := x.hs)
        (by simp only [M2, Frame, LCells, HCells]; xent)
        (by rw [hsi, hmul]; exact lt_addr_name x _) (by lia)
    have aP : X86WP.RdOK (s.regs.rsi.toBitVec + s.regs.rcx.toBitVec * 128#64 + 4#64) 4 := by
      rw [hsi, hmul, lt_addr_name]
      exact haccH.sub _ 4 (by lia)
    xrun hk
    ·
      have hnm0 : (BitVec.setWidth 32 s.regs.rdi.toBitVec ==
          x.hs.getD (recBase (x.r0 + s.regs.rcx.toBitVec.toNat) + 1) 0#32) = false := by assumption
      rw [hdi, ConLecheX86.Prove.F9.PinList.lt_name_cmp _ _ (sl_lt _ _)] at hnm0
      have hcx1 : (s.regs.rcx.toBitVec + 1#64).toNat = s.regs.rcx.toBitVec.toNat + 1 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        lia
      xcut (.lt j)
      · refine ⟨lp0, ⟨lt_facts_at hF rfl rfl rfl rfl hF.kept, hlp0, hbx, h12, hbpn, hdone⟩,
          hbplt, hbpge, hjlt, hrules, hdi, hsi, ?_, ?_⟩
        · show (s.regs.rcx.toBitVec + 1#64).toNat ≤ x.n
          lia
        · show ∀ q, q < (s.regs.rcx.toBitVec + 1#64).toNat → _
          rw [hcx1]
          intro q hqq
          rcases Nat.lt_or_ge q s.regs.rcx.toBitVec.toNat with h | h
          · exact hqs q h
          · have hqe : q = s.regs.rcx.toBitVec.toNat := by lia
            rw [hqe]
            exact hnm0
      · refine m2_intro1 (tt := tt) ?_
        simp only [M2, Frame, LCells]
        xsep hm
      · show meas2 x (.lt j) _ < meas2 x (.lt j) s
        simp only [meas2]
        show _ + (x.n - (s.regs.rcx.toBitVec + 1#64).toNat) < _ + (x.n - s.regs.rcx.toBitVec.toNat)
        rw [hcx1]
        lia
    ·
      have hhit0 : BitVec.setWidth 32 s.regs.rdi.toBitVec =
          x.hs.getD (recBase (x.r0 + s.regs.rcx.toBitVec.toNat) + 1) 0#32 := by assumption
      have hhit : (sl x.hs (recBase (x.r0 + s.regs.rcx.toBitVec.toNat) + 1) ==
          sl x.hs (recBase (x.r0 + s.regs.rbp.toBitVec.toNat) + 10 + 8 * j)) = true := by
        have hb : (BitVec.setWidth 32 s.regs.rdi.toBitVec ==
            x.hs.getD (recBase (x.r0 + s.regs.rcx.toBitVec.toNat) + 1) 0#32) = true :=
          beq_iff_eq.mpr hhit0
        rw [hdi, ConLecheX86.Prove.F9.PinList.lt_name_cmp _ _ (sl_lt _ _)] at hb
        exact hb
      have hfs : findT x.hs x.r0 x.n
          (sl x.hs (recBase (x.r0 + s.regs.rbp.toBitVec.toNat) + 10 + 8 * j)) =
            some s.regs.rcx.toBitVec.toNat := ConLecheX86.Prove.F9.PinList.lt_findT_some hq hhit hqs
      have hlo8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by
        have h1 := hF.stk
        rw [hsp]
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have hw8 : X86WP.WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hwrS.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      rw [stack_split x.lo s.regs.rsp.toBitVec 8 hlo8]
      xcallHe hBM with (⟨x.d.bb, x.d.bw, x.o, s.regs.rcx.toBitVec.toNat⟩ : BlkMember.Args)
        (frame := FB)
      case hd => decide
      case hmem =>
        simp only [BlkMember.blkMemberC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
          DeclCells, HCells]
        rw [memRegion_zero]
        xnormt
        xent
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        exact facts2_align hF
      case hdf => exact hF.df
      case hargs =>
        simp only [BlkMember.blkMemberC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨rfl, ConLecheX86.Prove.F9.PinList.lt_ofNat_toNat _, lt_o_lt hF, fun i hi => ?_, by have := hF.blen; lia⟩
        rw [lt_memW_bridge]
        exact (lt_mem_view hF (by lia)).2.2
      case hacc =>
        simp only [BlkMember.blkMemberC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact haccBlk
      case hstk =>
        show X86WP.Mech.StackAt 0 (s.regs.rsp.toBitVec - 8#64)
        refine ⟨?_, ?_⟩ <;> simp only [BitVec.sub_zero, Nat.zero_add]
        · exact X86WP.RdOK.of_wr hw8
        · exact hw8
      case hend => intro _ _ _ h _; exact h.elim
      case hret =>
        intro s1 hres1
        simp only [BlkMember.blkMemberC, callEntry, afterCall, MachineData.noMem, Reg64s.get64,
          Reg64s.set64] at hres1 ⊢
        obtain ⟨hax, -⟩ := hres1
        rw [lt_memW_bridge] at hax
        rw [memRegion_zero, emp_sepConj]
        have hmbq := (lt_mem_view hF hq).2.2
        have hmbp := (lt_mem_view hF hbplt).2.2
        have hblen := hF.blen
        have aQ : X86WP.RdOK (s1.regs.rax.toBitVec + 12#64) 4 := by
          rw [hax, ConLecheX86.Prove.F9.PinList.lt_rd12]
          exact haccBlk.sub _ 4 (by lia)
        have aB : X86WP.RdOK (s.regs.rbx.toBitVec + 12#64) 4 := by
          rw [hbx, ConLecheX86.Prove.F9.PinList.lt_rd12]
          exact haccBlk.sub _ 4 (by lia)
        refine ConLecheX86.Prove.F9.PinList.lt_with_hi (a := x.d.bb) (ws := x.d.bw)
          (j := memb x s.regs.rcx.toBitVec.toNat + 1) (ea := s1.regs.rax.toBitVec + 12#64)
          (F := ?FQ) ?hQ (by rw [hax]; exact ConLecheX86.Prove.F9.PinList.lt_addr_lv _ _) (by lia) (fun rQ => ?_)
        case hQ => xent
        refine ConLecheX86.Prove.F9.PinList.lt_with_hi (a := x.d.bb) (ws := x.d.bw)
          (j := memb x s.regs.rbp.toBitVec.toNat + 1) (ea := s.regs.rbx.toBitVec + 12#64)
          (F := ?FB2) ?hB (by rw [hbx]; exact ConLecheX86.Prove.F9.PinList.lt_addr_lv _ _) (by lia) (fun rB => ?_)
        case hB => xent
        have aBB : X86WP.RdOK (s.regs.r14.toBitVec + 1112#64) 8 := by rw [h14]; exact haccBB
        refine ConLecheX86.Prove.F9.PinList.lt_with_cell (a := x.S + 1112#64) (v := x.d.bb)
          (ea := s.regs.r14.toBitVec + 1112#64) (F := ?FS) ?hS (by rw [h14]) (fun rS => ?_)
        case hS => xent
        refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp rQ aQ)) WrM.reg32 ?_
        refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp rS aBB)) WrM.reg64 ?_
        xstep 1
        refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp rB aB)) WrM.reg32 ?_
        xrun hk
        have hLq := lt_mem_view hF hq
        have hLp := lt_mem_view hF hbplt
        have hPq := lt_pin_view hF hq
        have hPp := lt_pin_view hF hbplt
        xcallHe hPL with (⟨x.d.bb, x.d.bw, Lv x s.regs.rcx.toBitVec.toNat,
            Lv x s.regs.rbp.toBitVec.toNat, x.S, x.hs,
            recBase (x.r0 + s.regs.rbp.toBitVec.toNat), recBase (x.r0 + s.regs.rcx.toBitVec.toNat),
            lpsL x.d.bw (Lv x s.regs.rcx.toBitVec.toNat),
            lpsL x.d.bw (Lv x s.regs.rbp.toBitVec.toNat),
            pinLps x.hs (recBase (x.r0 + s.regs.rbp.toBitVec.toNat)),
            pinLps x.hs (recBase (x.r0 + s.regs.rcx.toBitVec.toNat))⟩ : PinLinkOk.Args)
          (frame := FP)
        case hd => decide
        case hmem =>
          simp only [PinLinkOk.pinLinkOkC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [memRegion_zero]
          xnormt
          xent
        case hal =>
          show s.regs.rsp.toBitVec.toNat % 16 = 0
          exact facts2_align hF
        case hdf => rfl
        case hargs =>
          simp only [PinLinkOk.pinLinkOkC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨?_, ?_, ?_, ?_, hLq.1, hLp.1, hPp.1, hPq.1⟩
          ·
            simp only [Lv]
            rw [ConLecheX86.Prove.F9.PinList.lt_sw_hi, ConLecheX86.Prove.F9.PinList.lt_scale8]
          ·
            simp only [Lv]
            rw [ConLecheX86.Prove.F9.PinList.lt_sw_hi, ConLecheX86.Prove.F9.PinList.lt_scale8]
          ·
            rw [h12]
            exact lt_addr_rec' x _
          ·
            rw [hmul]
            exact lt_addr_rec' x _
        case hacc =>
          simp only [PinLinkOk.pinLinkOkC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          exact ⟨haccBlk, haccH⟩
        case hstk =>
          show X86WP.Mech.StackAt 0 (s.regs.rsp.toBitVec - 8#64)
          refine ⟨?_, ?_⟩ <;> simp only [BitVec.sub_zero, Nat.zero_add]
          · exact X86WP.RdOK.of_wr hw8
          · exact hw8
        case hend => intro _ _ _ h _; exact h.elim
        case hret =>
          intro s2 hres2
          simp only [PinLinkOk.pinLinkOkC, callEntry, afterCall, MachineData.noMem, Reg64s.get64,
            Reg64s.set64] at hres2 ⊢
          obtain ⟨hax2, -⟩ := hres2
          rw [memRegion_zero, emp_sepConj]
          have hlink : ruleLinkM x j s.regs.rbp.toBitVec.toNat =
              PinLinkOk.linkM (lpsL x.d.bw (Lv x s.regs.rcx.toBitVec.toNat))
                (lpsL x.d.bw (Lv x s.regs.rbp.toBitVec.toNat))
                (pinLps x.hs (recBase (x.r0 + s.regs.rbp.toBitVec.toNat)))
                (pinLps x.hs (recBase (x.r0 + s.regs.rcx.toBitVec.toNat))) :=
            lt_ruleLink_eq_linkM hF hbplt hq hfs
          rw [← hlink] at hax2
          xstep 4
          rotate_left
          ·
            have hnz : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
            have hrt : ruleLinkM x j s.regs.rbp.toBitVec.toNat = true := by
              cases hr : ruleLinkM x j s.regs.rbp.toBitVec.toNat with
              | true => rfl
              | false =>
                rw [hr] at hax2
                rw [hax2] at hnz
                simp at hnz
            xrun hk
            xcut (.lr (j + 1))
            · refine ⟨x.d.bb + BitVec.ofNat 64 (8 * Lv x 0),
                ⟨lt_facts_at hF rfl rfl rfl (by first | rfl | exact hF.df.symm) hF.kept, rfl, hbx,
                  h12, hbpn, hdone⟩,
                hbplt, hbpge, (by lia), fun q hqq => ?_⟩
              rcases Nat.lt_or_ge q j with h | h
              · exact hrules q h
              · rw [show q = j by lia]; exact hrt
            · refine m2_intro1 (tt := s.regs.rcx.toBitVec) ?_
              simp only [M2, Frame, LCells, DeclCells, HCells]
              rw [← ConLecheX86.Prove.F9.PinList.lt_j1 j, stack_split x.lo s.regs.rsp.toBitVec 8 hlo8]
              xsep hm
            · simp only [meas2]
              lia
          ·
            have hz : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
            have hrf : ruleLinkM x j s.regs.rbp.toBitVec.toNat = false := by
              cases hr : ruleLinkM x j s.regs.rbp.toBitVec.toNat with
              | false => rfl
              | true =>
                rw [hr] at hax2
                rw [hax2] at hz
                simp at hz
            have hp2 : pass2M x.st x.d.bw x.o x.hs x.r0 x.n = false :=
              pass2_false hbplt (lt_linkOk_of_rule_false hbpge hjlt hrf)
            refine lt_no hk (fun _ h => Or.inl h) (j := BitVec.ofNat 64 j) (lp0 := x.d.bb + BitVec.ofNat 64 (8 * Lv x 0))
              (tt := s.regs.rcx.toBitVec) ?_ hsp (by have := hF.stk; lia)
              (by show RdOK (s.regs.rsp.toBitVec + 88#64) 40; exact hrdS.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (by first | rfl | exact hF.df)
              hr14 hr15 hF.kept (by rw [pass2_answer hF, hp2])
            show _ ⊢ M2 x R ra t s.regs.rsp.toBitVec _ _ _
            simp only [M2, Frame, LCells, DeclCells, HCells]
            rw [stack_split x.lo s.regs.rsp.toBitVec 8 hlo8]
            xent
  ·
    have heq : s.regs.rcx.toBitVec = BitVec.ofNat 64 x.n := by assumption
    have hcn : s.regs.rcx.toBitVec.toNat = x.n := BlkMember.eq_ofNat hn64 heq
    have hfn : findT x.hs x.r0 x.n
        (sl x.hs (recBase (x.r0 + s.regs.rbp.toBitVec.toNat) + 10 + 8 * j)) = none :=
      ConLecheX86.Prove.F9.PinList.lt_findT_none (fun q hq => hqs q (by lia))
    have hp2 : pass2M x.st x.d.bw x.o x.hs x.r0 x.n = false :=
      pass2_false hbplt (lt_linkOk_of_rule_false hbpge hjlt (lt_ruleLink_of_none hfn))
    refine lt_no hk (fun _ h => Or.inl h) (j := BitVec.ofNat 64 j) (lp0 := x.d.bb + BitVec.ofNat 64 (8 * Lv x 0))
      (tt := tt) ?_ hsp (by have := hF.stk; lia)
      (by show RdOK (s.regs.rsp.toBitVec + 88#64) 40; exact hrdS.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) hF.df
      hr14 hr15 hF.kept (by rw [pass2_answer hF, hp2])
    show _ ⊢ M2 x R ra t s.regs.rsp.toBitVec _ _ _
    simp only [M2, Frame, LCells]
    xent

end ConLecheX86.F2.Prove.F9.PinList
