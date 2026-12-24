import ConLecheX86.F2.Prove.F9.PinListOk
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.PinEqSpec2
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Prove.F9.PinListSpec
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.PinListRl

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open_if_ns ConLecheX86.Model.Builtin
open ConLecheX86.Model.Parse ConLecheX86.Link
open ConLecheX86.Prove.Store (StoreImg2 StoreImgOK2 HotCells ArenaOK2 StoreCells2)
open ConLecheX86.Prove.F9.Pin
open_if_ns ConLecheX86.Prove.F9.PinsB
open ConLecheX86.Prove.F1.Decl
open_if_ns ConLecheX86.F2.Prove.F9.PinsB
open ConLecheX86.Prove.F9.PinLinkOk (LAt HAt DispForm)
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F9.Exh (exh)

namespace ConLecheX86.F2.Prove.F9.PinList
open_if_ns ConLecheX86.Prove.F9.PinList
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinList

theorem w48_pb_succ (x : LArgs) (i : Nat) : pb x (i + 1) = pb x i + 32 := by
  have e1 : pb x (i + 1) = 128 + 32 * (x.r0 + (i + 1)) := rfl
  have e2 : pb x i = 128 + 32 * (x.r0 + i) := rfl
  lia

/-- A REC member's words: the next member starts after its rules. -/
theorem w48_memb_succ {x : LArgs} {i : Nat} (h3 : clsOf (nTv x) (ntcv x) i = 3) :
    memb x (i + 1) = memb x i + 4 + 2 * nRm x i := by
  have hn : ¬ i < ntcv x := by
    intro h
    by_cases h1 : i < nTv x
    · simp [clsOf, h1] at h3
    · simp [clsOf, h1, h] at h3
  simp only [memb, memW, hn, ↓reduceIte]
  rfl

theorem w48_fields3 (x : LArgs) (i : Nat) :
    fieldsOkM x.st x.d.bw x.hs 3 (memb x i) (pb x i) (lpH x i) (lrH x i) =
      (recHd x i && (List.range (nRm x i)).all (ruleOkM x.st x.d.bw x.hs (memb x i) (pb x i) (lpH x i) (lrH x i))) :=
  rfl

variable [XHost]

/-- All rules of member `i` agree: member `i` is done. -/
theorem w48_done_succ {x : LArgs} {i : Nat} (hdone : Done1 x i) (hh : headM x i = true)
    (h3 : sl x.hs (pb x i) = 3) (hrh : recHd x i = true)
    (hall : ∀ q, q < nRm x i → ruleOkM x.st x.d.bw x.hs (memb x i) (pb x i) (lpH x i) (lrH x i) q = true) :
    Done1 x (i + 1) := by
  intro e he
  rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | he
  · exact hdone e he
  · rw [he, memberOkM_eq', hh, h3, Bool.true_and, w48_fields3, hrh, Bool.true_and, List.all_eq_true]
    intro q hq
    exact hall q (List.mem_range.mp hq)

/-- A rule that fails: member `i` fails. -/
theorem w48_rule_no {x : LArgs} {i j : Nat} (h3 : sl x.hs (pb x i) = 3) (hj : j < nRm x i)
    (hr : ruleOkM x.st x.d.bw x.hs (memb x i) (pb x i) (lpH x i) (lrH x i) j = false) :
    memberOkM x.st x.d.bw x.hs (clsOf (nTv x) (ntcv x) i) (memb x i) (pb x i) = false := by
  have hall : (List.range (nRm x i)).all
      (ruleOkM x.st x.d.bw x.hs (memb x i) (pb x i) (lpH x i) (lrH x i)) = false := by
    rw [Bool.eq_false_iff]; intro h; rw [List.all_eq_true] at h
    have := h j (List.mem_range.mpr hj); rw [hr] at this; cases this
  rw [memberOkM_eq', h3, w48_fields3, hall]; simp

/-- The member rule `j` of a REC member: its rhs handle decodes. -/
theorem w48_mrhs {x : LArgs} {t : MachineData} (hA : pinListC.args x t) (hcnt : ntcv x + cntR (hw x) = x.n)
    {i : Nat} (hi : i < x.n) (h3 : clsOf (nTv x) (ntcv x) i = 3) {j : Nat} (hj : j < nRm x i) :
    ∃ e, x.st.decodeE (lo32 x.d.bw (memb x i + 4 + 2 * j + 1)) = some e := by
  obtain ⟨-, -, -, -, -, himg, hpins, hB, hD, hR, htop, h58, hn16, -, -⟩ := hA
  obtain ⟨nT, nC, nR, h1, h2, h3', hlen, hw', hk, htopB, hms⟩ := hB
  have eR : cntR (hw x) = nR := by simp only [cntR, hw, hdrW]; rw [hw']; lia
  have eT : nTv x = nT := by simp only [nTv, cntT, hw, hdrW]; rw [hw']; lia
  have eTC : ntcv x = nT + nC := by simp only [ntcv, cntT, cntC, hw, hdrW]; rw [hw']; lia
  have hli : i < x.block.length := by lia
  have hmw := memW_eq (by lia) hms hk i (by lia)
  have hmb : memb x i = x.o + 1 + membersWords (x.block.take i) := by simp only [memb]; rw [eTC]; exact hmw
  have hmA := MembersAt.get hms i hli
  rw [← hmb] at hmA
  have hkind : ciKind x.block[i] = clsOf (nTv x) (ntcv x) i := by
    rw [hk i hli, eT, eTC]; rfl
  obtain ⟨hbi, hdc⟩ := mapM_get hD hli
  have hk3 : ciKind x.block[i] = 3 := by rw [hkind, h3]
  have hnR : nRm x i = (x.d.bw.getD (memb x i + 2) 0#64).toNat / 2 ^ 32 := by simp only [nRm]; rw [hi32_eq]
  rw [hnR] at hj
  generalize x.block[i] = c at hmA hdc hk3
  cases c with
  | recInfo cvF2 major pre isK rulesF2 =>
    obtain ⟨-, -, h2', -, -, hrs⟩ := hmA
    rw [h2'] at hj
    cases hm : rulesF2.mapM x.st.decRule with
    | none => simp [Store.decCI, hm] at hdc
    | some rs' =>
      obtain ⟨hjr, hdr⟩ := mapM_get hm hj
      cases hd : x.st.decodeE rulesF2[j].rhs with
      | none => simp [Store.decRule, hd] at hdr
      | some e =>
        refine ⟨e, ?_⟩
        have hw := ConLecheX86.Prove.F9.PinList.w48_rulesAt_get hrs hj
        have hlt := decodeE_lt himg.wf hd
        have e1 : lo32 x.d.bw (memb x i + 4 + 2 * j + 1) = rulesF2[j].rhs := by
          simp only [lo32, u32At_def, Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero, Nat.pow_zero,
            Nat.div_one]
          rw [hw]; exact Nat.mod_eq_of_lt hlt
        rw [e1]; exact hd
  | _ => simp [ciKind] at hk3

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem r_rl {k : Nat} (hk : XInfixAt code k)
    (hE : (exh ConLecheX86.F2.Prove.F9.PinEq.eqeC).Meets 0 (Kraken.Labels.label! "pin_eqe"))
    (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) : RlRuns x R ra t := by
  intro hA hC hal i j
  xenter hk
  obtain ⟨⟨hsp, hr14, hr15, hdf, hkept, hcnt⟩, ⟨hbx, h12, hbp, hin⟩, hdone, hin2, hhead, hk3, hrec, hj, hrules⟩ :=
    hpre
  have hF := memF hA hcnt hin2
  have hA' := hA
  obtain ⟨h14, h15, -, -, -, himg, hpins, hB, hD, hR, htop, h58, hn16, hneed, hslack⟩ := hA'
  obtain ⟨haB, ha1112, haBB, haH, haL, hsa⟩ := hC
  have hst : StackAt 128 t.regs.rsp.toBitVec := hsa.guard (by lia)
  obtain ⟨hrd, hwr⟩ := hst
  have hqn := ConLecheX86.Prove.F9.PinList.rsp_q hsp (by lia)
  have hq8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hsaq : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have e : t.regs.rsp.toBitVec - 120#64 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 128 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [hsp, e]; exact hsa.below (by lia)
  have h14s : s.regs.r14.toBitVec = x.S := by rw [hr14]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [hr15]; exact h15
  have hwq : WrOK s.regs.rsp.toBitVec 120 := by rw [hsp]; exact hwr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hrq : RdOK s.regs.rsp.toBitVec 120 := by rw [hsp]; exact hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by rw [hsp]; exact hwr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hr64 : RdOK (s.regs.rsp.toBitVec + 64#64) 8 := by rw [hsp]; exact hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw64 : WrOK (s.regs.rsp.toBitVec + 64#64) 8 := by rw [hsp]; exact hwr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hHr : RdOK s.regs.r12.toBitVec 128 := by
    rw [h12.eq, h14s]; exact haH.sub _ _ (by rw [hF.hsl]; have := hF.slots; simp only [pb] at this ⊢; lia)
  have hBr : RdOK s.regs.rbx.toBitVec 32 := by
    rw [hbx.eq]; exact haBB.sub _ _ (by have := hF.wl; have := hF.top; lia)
  have hhs : x.hs.length = 4096 := hF.hsl
  have hsl32 := hF.slots
  have hwl := hF.wl
  have htp := hF.top
  have hstk0 : StackAt 0 (s.regs.rsp.toBitVec - 8#64) := by
    rw [hsp]; exact ⟨hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hwr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
  have hh' := hhead
  simp only [headM, Bool.and_eq_true, beq_iff_eq] at hh'
  obtain ⟨⟨⟨⟨hcl, hnm⟩, hcv⟩, hnd⟩, hpe0⟩ := hh'
  have hrh' := hrec
  simp only [recHd, Bool.and_eq_true, beq_iff_eq] at hrh'
  obtain ⟨⟨⟨hr6, hr7⟩, hr8⟩, hr9⟩ := hrh'
  have h3c : clsOf (nTv x) (ntcv x) i = 3 := hcl.trans hk3
  have hnR9 : nRm x i = sl x.hs (pb x i + 9) := hr9
  have hnR2 : nRm x i ≤ 2 := by rw [hnR9]; exact hF.prec hk3
  have hnR5 : nRm x i = u32At x.d.bw (memb x i) 5 := rfl
  have hrw := hF.recw h3c
  have hpl := recsG_length hR
  have hP := pinAt_get hpins hR i (by lia)
  have hlc := ConLecheX86.Prove.F9.PinList.w48_lat_rule (j := j) hbx (by lia)
  have hhd := ConLecheX86.Prove.F9.PinList.w48_hat_rule (j := j) h12 (by lia)
  have hal' : t.regs.rsp.toBitVec.toNat % 16 = 8 := hal
  rw [mb_open _ _ _ _ _ _ _ hq8]
  simp only [FrameB, ConLecheX86.Prove.F9.PinList.Jj, MapC, Main]
  rw [← h14s, ← h15s]
  xstep 2
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (rd_lat 20 hbx (by xent) rfl (by lia))
    (hBr.sub 20 4 (by decide)))) WrM.reg32 ?_
  xstep 2
  ·
    rename_i heq
    refine X86WP.Loop.exit_goto_at (code_rlend hk) (X86WP.Loop.label_head (code_rlend hk) rfl) rfl ?_
    xstep 1
    refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (rd_lat 20 hbx (by xent) rfl (by lia))
      (hBr.sub 20 4 (by decide)))) WrM.reg32 ?_
    xrun hk
    have hjn : j = nRm x i := by
      have := congrArg BitVec.toNat heq
      rw [ConLecheX86.Prove.F9.PinList.sw_ofNat32_toNat (u32At_lt _ _ _), BitVec.toNat_ofNat, ← hnR5] at this; lia
    xcut (.m (i + 1))
    · refine ⟨⟨hsp, hr14, hr15, hdf, hkept, hcnt⟩, ⟨?_, ?_, ?_, by lia⟩, ?_⟩
      · show LAt (BitVec.setWidth 64 (BitVec.ofNat 32 (u32At x.d.bw (memb x i) 5)) <<< 4 + s.regs.rbx.toBitVec +
          32#64) x.d.bb (memb x (i + 1))
        rw [w48_memb_succ h3c, hnR5]; exact ConLecheX86.Prove.F9.PinList.w48_lat_next hbx (u32At_lt _ _ _)
      · show HAt (s.regs.r12.toBitVec + 128#64) (s.regs.r14.toBitVec + 8192#64) (pb x (i + 1))
        rw [w48_pb_succ]; exact ConLecheX86.Prove.F9.PinList.w48_hat_next h12
      · show s.regs.rbp.toBitVec + 1#64 = BitVec.ofNat 64 (i + 1)
        rw [hbp, ConLecheX86.Prove.F9.PinList.w48_succ64]
      · exact w48_done_succ hdone hhead hk3 hrec (fun q hq => hrules q (by lia))
    · rw [mb_open _ _ _ _ _ _ _ hq8, ConLecheX86.Prove.F9.PinList.region24]; simp only [FrameB, ConLecheX86.Prove.F9.PinList.J0, Main]; rw [← h14s, ← h15s]; xsep hm
    all_goals (try simp only [cuts]); all_goals lia
  ·
    rename_i hne
    have hjn : j < nRm x i := by
      have hne' := beq_eq_false_iff_ne.mp hne
      have : j ≠ nRm x i := by
        intro he; apply hne'; apply BitVec.eq_of_toNat_eq
        rw [ConLecheX86.Prove.F9.PinList.sw_ofNat32_toNat (u32At_lt _ _ _), BitVec.toNat_ofNat, ← hnR5]; lia
      lia
    have hRc : RdOK (s.regs.rbx.toBitVec + BitVec.ofNat 64 j <<< 4 + 32#64) 16 := by
      rw [hlc.eq]; exact haBB.sub _ _ (by lia)
    have hRd : RdOK (s.regs.r12.toBitVec + BitVec.ofNat 64 j * 32#64 + 40#64) 24 := by
      rw [hhd.eq, h14s]; exact haH.sub _ _ (by rw [hF.hsl]; lia)
    obtain ⟨er, her⟩ := w48_mrhs hA hcnt hin2 h3c hjn
    obtain ⟨ep, hep⟩ := ConLecheX86.Prove.F9.PinList.w48_prhs hP hk3 (Nat.lt_of_lt_of_eq hjn hnR9)
    have hlc0 := ConLecheX86.Prove.F9.PinList.w48_lat_sh (j := j) hbx (by lia)
    have hhd0 := ConLecheX86.Prove.F9.PinList.w48_hat_mul (j := j) h12 (by lia)
    have hC0' : memb x i + 2 * j + 4 < x.d.bw.length := by lia
    have hC1' : memb x i + 2 * j + 5 < x.d.bw.length := by lia
    have hsk : ∀ c, c ≤ 15 → pb x i + 8 * j + c < x.hs.length := by
      have hs : pb x i + 8 * j + 15 < x.hs.length := by lia
      intro c hc; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hc _) hs
    have a1 : ∀ c d : BitVec 64, s.regs.rbx.toBitVec + BitVec.ofNat 64 j <<< 4 + c + d =
      s.regs.rbx.toBitVec + BitVec.ofNat 64 j <<< 4 + (c + d) := fun c d => BitVec.add_assoc _ c d
    have a2 : ∀ c d : BitVec 64, s.regs.r12.toBitVec + BitVec.ofNat 64 j * 32#64 + c + d =
      s.regs.r12.toBitVec + BitVec.ofNat 64 j * 32#64 + (c + d) := fun c d => BitVec.add_assoc _ c d
    xstep 5
    refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp (rd_lat 0 hlc (by xent) rfl (by lia))
      (hRc.sub 0 4 (by decide)))) WrM.reg32 ?_
    refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp
      ((a2 40#64 0#64).symm ▸ rd_hat 40 hhd0 (by xent) rfl (hsk 10 (by decide))) (hRd.sub 0 4 (by decide)))) ?_
    xstep 1
    ·
      xrun hk
      have hne1 : (BitVec.ofNat 32 (u32At x.d.bw (memb x i + 4 + 2 * j) 0) == x.hs.getD (pb x i + 8 * j + 10) 0#32) =
          false := by assumption
      have hb1 : (lo32 x.d.bw (memb x i + 4 + 2 * j) == sl x.hs (pb x i + 10 + 8 * j)) = false := by
        rw [ConLecheX86.Prove.F9.PinList.beq32 (u32At_lt _ _ _)] at hne1; rw [show pb x i + 10 + 8 * j = pb x i + 8 * j + 10 by lia]; exact hne1
      pl_no (w48_rule_no hk3 hjn (by simp only [ruleOkM]; rw [hb1]; simp))
    refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
      ((a1 32#64 4#64).symm ▸ rd_lat 36 hlc0 (by xent) rfl hC0') (hRc.sub 4 4 (by decide)))) WrM.reg32 ?_
    refine wpS_cmp RdM.reg32 (OpRdM.of_rm (RdM.mem AddrEq.base_disp
      ((a2 40#64 4#64).symm ▸ rd_hat 44 hhd0 (by xent) rfl (hsk 11 (by decide))) (hRd.sub 4 4 (by decide)))) ?_
    xstep 1
    ·
      xrun hk
      have hne2 : (BitVec.ofNat 32 (u32At x.d.bw (memb x i + 2 * j) 9) == x.hs.getD (pb x i + 8 * j + 11) 0#32) =
          false := by assumption
      have hb2 : (hi32 x.d.bw (memb x i + 4 + 2 * j) == sl x.hs (pb x i + 10 + 8 * j + 1)) = false := by
        rw [ConLecheX86.Prove.F9.PinList.beq32 (u32At_lt _ _ _)] at hne2
        rw [ConLecheX86.Prove.F9.PinList.w48_hi_rule, show pb x i + 10 + 8 * j + 1 = pb x i + 8 * j + 11 by lia]; exact hne2
      pl_no (w48_rule_no hk3 hjn (by simp only [ruleOkM]; rw [hb2]; simp))
    refine wpS_cmp (RdM.mem AddrEq.base_disp
      ((a2 40#64 8#64).symm ▸ rd_hat 48 hhd0 (by xent) rfl (hsk 12 (by decide))) (hRd.sub 8 4 (by decide))) OpRdM.imm ?_
    xstep 1
    ·
      xrun hk
      have hne3 : (x.hs.getD (pb x i + 8 * j + 12) 0#32 == 0#32) = false := by assumption
      have hb3 : (sl x.hs (pb x i + 10 + 8 * j + 2) == 0) = false := by
        rw [show pb x i + 10 + 8 * j + 2 = pb x i + 8 * j + 12 by lia]
        rw [Bool.eq_false_iff] at hne3 ⊢; intro h; apply hne3; rw [beq_iff_eq] at h ⊢
        simp only [sl] at h; exact BitVec.eq_of_toNat_eq h
      pl_no (w48_rule_no hk3 hjn (by simp only [ruleOkM]; rw [hb3]; simp))
    refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
      ((a1 32#64 8#64).symm ▸ rd_lat 40 hlc0 (by xent) rfl hC1') (hRc.sub 8 4 (by decide)))) WrM.reg32 ?_
    refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
      ((a2 40#64 20#64).symm ▸ rd_hat 60 hhd0 (by xent) rfl (hsk 15 (by decide))) (hRd.sub 20 4 (by decide)))) WrM.reg32 ?_
    xstep 1
    have c12 : BitVec.ofNat 32 (u32At x.d.bw (memb x i + 4 + 2 * j) 0) = x.hs.getD (pb x i + 8 * j + 10) 0#32 := by
      assumption
    have c22 : BitVec.ofNat 32 (u32At x.d.bw (memb x i + 2 * j) 9) = x.hs.getD (pb x i + 8 * j + 11) 0#32 := by
      assumption
    have c23 : x.hs.getD (pb x i + 8 * j + 12) 0#32 = 0#32 := by assumption
    have hc1' : lo32 x.d.bw (memb x i + 4 + 2 * j) = sl x.hs (pb x i + 10 + 8 * j) := by
      have := ConLecheX86.Prove.F9.PinList.eq32 (u32At_lt _ _ _) c12
      simp only [lo32, sl]; rw [show pb x i + 10 + 8 * j = pb x i + 8 * j + 10 by lia]; exact this
    have hc2' : hi32 x.d.bw (memb x i + 4 + 2 * j) = sl x.hs (pb x i + 10 + 8 * j + 1) := by
      have := ConLecheX86.Prove.F9.PinList.eq32 (u32At_lt _ _ _) c22
      rw [ConLecheX86.Prove.F9.PinList.w48_hi_rule]; simp only [sl]; rw [show pb x i + 10 + 8 * j + 1 = pb x i + 8 * j + 11 by lia]
      exact this
    have hc3' : sl x.hs (pb x i + 10 + 8 * j + 2) = 0 := by
      simp only [sl]; rw [show pb x i + 10 + 8 * j + 2 = pb x i + 8 * j + 12 by lia, c23]; rfl
    obtain ⟨np, hnp⟩ := hF.np
    obtain ⟨nr, hnr⟩ := hF.nr
    have hlpl : (lpH x i).length = cvF2 x i := by simp [lpH]
    have hcvl : cvF2 x i < 2 ^ 32 := u32At_lt _ _ _
    have hlrl : (lrH x i).length = cvF2 x i := by simp [lrH, lpsL, cvF2]
    have hlp : lpH x i = pinLps x.hs (pb x i) := by simp only [lpH, pinLps]; rw [hcv]
    have hnp' : x.st.decNs (lpH x i) = some np := by rw [hlp]; exact hnp
    have hep' : x.st.decodeE (sl x.hs (pb x i + 10 + 8 * j + 5)) = some ep := hep
    have hpe : pinEqeM x.st (lo32 x.d.bw (memb x i + 4 + 2 * j + 1)) (sl x.hs (pb x i + 10 + 8 * j + 5))
        (lpH x i) (lrH x i) = x.st.pinEqE (lo32 x.d.bw (memb x i + 4 + 2 * j + 1)) (ConLecheX86.F2.Prove.F9.PinEq.subE np nr ep) := by
      simp only [pinEqeM, hep', hnp', hnr]
    xcallHe hE with ({ S := s.regs.r14.toBitVec, B := s.regs.r15.toBitVec, st := x.st, us := x.img.us,
                       hs := x.hs, lb := x.d.bb, lw := x.d.bw, M := s.regs.rsp.toBitVec, aP := pb x i + 4,
                       oR := Lv x i, lp := lpH x i, lr := lrH x i, np := np, nr := nr, lo := x.lo,
                       lim := x.lim, r := lo32 x.d.bw (memb x i + 4 + 2 * j + 1),
                       p := sl x.hs (pb x i + 10 + 8 * j + 5), er := er, ep := ep } : ConLecheX86.F2.Prove.F9.PinEq.PArgs Expr)
      (frame := F2)
    case hd => lia
    case hmem =>
      rw [eqx_pre, ConLecheX86.F2.Prove.F9.PinEq.pcells_def]
      simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hlpl]
      xnormt
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => first | exact hdf | rfl
    case hargs =>
      refine ⟨rfl, rfl, rfl, ?_, ?_, himg.wf2, himg.arena,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hnr⟩, her, hep', hslack⟩
      · show (BitVec.setWidth 64 (BitVec.ofNat 32 (u32At x.d.bw (memb x i + 2 * j) 10))).toNat =
          lo32 x.d.bw (memb x i + 4 + 2 * j + 1)
        rw [ConLecheX86.Prove.F9.PinList.sw_ofNat32_toNat (u32At_lt _ _ _)]; exact ConLecheX86.Prove.F9.PinList.w48_u32_idx (by lia) (by lia)
      · show (BitVec.setWidth 64 (x.hs.getD (pb x i + 8 * j + 15) 0#32)).toNat =
          sl x.hs (pb x i + 10 + 8 * j + 5)
        rw [ConLecheX86.Prove.F9.PinList.sw_toNat32]; simp only [sl]; rw [show pb x i + 8 * j + 15 = pb x i + 10 + 8 * j + 5 by lia]
      · intro q hq; simp [lpH, sl]
      · show pb x i + 4 + (lpH x i).length ≤ x.hs.length
        have := hF.pcnt; rw [hlpl, hhs]; lia
      · rw [hhs]; lia
      · rw [hlrl, hlpl]
      · intro q hq; simp [lrH, lpsL]
      · show 2 * Lv x i + (lrH x i).length + 1 ≤ 2 * x.d.bw.length
        have := hF.lps.1; simp only [lpsWords] at this; lia
      · show x.d.bw.length < 2 ^ 60
        lia
      · exact hnp'
    case hacc =>
      refine ⟨by rw [h15s]; exact haB, by rw [h14s]; exact haH, haBB, by rw [h14s]; exact haL,
        hrq.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; lia), ?_⟩
      exact hsaq
    case hstk => exact hstk0
    case hend =>
      intro ra' a' s'' hend hm'
      exact X86WP.Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hend.1 hr14 hr15 hkept,
        hend.2⟩, by xdrop hm'⟩))
    case hret =>
      intro s2 hres2
      have hr2 : s2.regs.rax.toBitVec = if x.st.pinEqE (lo32 x.d.bw (memb x i + 4 + 2 * j + 1))
          (ConLecheX86.F2.Prove.F9.PinEq.subE np nr ep) then 1#64 else 0#64 := hres2.1
      have hr2' : s2.regs.rax.toBitVec = if pinEqeM x.st (lo32 x.d.bw (memb x i + 4 + 2 * j + 1))
          (sl x.hs (pb x i + 10 + 8 * j + 5)) (lpH x i) (lrH x i) then 1#64 else 0#64 := by rw [hpe]; exact hr2
      rw [eqx_post, ConLecheX86.F2.Prove.F9.PinEq.pcells_def]
      xrun hk
      ·
        have hnz : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
        have hq : pinEqeM x.st (lo32 x.d.bw (memb x i + 4 + 2 * j + 1)) (sl x.hs (pb x i + 10 + 8 * j + 5))
            (lpH x i) (lrH x i) = true := by
          cases hq : pinEqeM x.st (lo32 x.d.bw (memb x i + 4 + 2 * j + 1)) (sl x.hs (pb x i + 10 + 8 * j + 5))
            (lpH x i) (lrH x i)
          · rw [hr2', hq] at hnz; simp at hnz
          · rfl
        have hrj : ruleOkM x.st x.d.bw x.hs (memb x i) (pb x i) (lpH x i) (lrH x i) j = true := by
          simp only [ruleOkM, Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨⟨hc1', hc2'⟩, hc3'⟩, hq⟩
        xcut (.rl i (j + 1))
        · refine ⟨⟨hsp, hr14, hr15, by first | exact hdf | rfl, hkept, hcnt⟩, ⟨hbx, h12, hbp, hin⟩, hdone, hin2,
            hhead, hk3, hrec, hjn, fun q hq => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hq with h | h
          · exact hrules q h
          · rw [h]; exact hrj
        · rw [mb_open _ _ _ _ _ _ _ hq8]; simp only [FrameB, MapC, ConLecheX86.Prove.F9.PinList.Jj, Main]; rw [← h14s, ← h15s]
          rw [hlpl] at hm
          try simp only [ConLecheX86.Prove.F9.PinList.w48_succ64] at hm
          xsep hm
        all_goals (try simp only [cuts]); all_goals lia
      ·
        have hz : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
        have hq : pinEqeM x.st (lo32 x.d.bw (memb x i + 4 + 2 * j + 1)) (sl x.hs (pb x i + 10 + 8 * j + 5))
            (lpH x i) (lrH x i) = false := by
          cases hq : pinEqeM x.st (lo32 x.d.bw (memb x i + 4 + 2 * j + 1)) (sl x.hs (pb x i + 10 + 8 * j + 5))
            (lpH x i) (lrH x i)
          · rfl
          · rw [hr2', hq] at hz; simp at hz
        pl_no (w48_rule_no hk3 hjn (by simp only [ruleOkM]; rw [hq]; simp))

end ConLecheX86.F2.Prove.F9.PinList
