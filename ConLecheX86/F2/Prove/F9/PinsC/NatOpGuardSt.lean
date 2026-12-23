import ConLecheX86.F2.Prove.F9.PinsC.NatOpGuard
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (stack_split wpS_open1 giveUpAt_of)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc RecAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_cons pointsToWords32RO_nil words32RO_append)

namespace ConLecheX86.F2.Prove.F9.PinsC.NatOpGuard
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.NatOpGuard

open_if_ns ConLecheX86.F2.Prove.F9.PinsC

variable [XHost]

/-! ## The stored record -/

omit [XHost] in
/-- The address of BLOCK word `o` (the high half of `w1`) as `shlq $3; addq S_BLOCK_BASE` computes it. -/
theorem bw_addr (w bb : BitVec 64) :
    BitVec.setWidth 64 (BitVec.extractLsb' 32 32 w) <<< 3 + bb = bb + BitVec.ofNat 64 (8 * (w.toNat / 2 ^ 32)) := by
  have hw : w.toNat < 2 ^ 32 * 2 ^ 32 := by rw [← Nat.pow_add]; exact w.isLt
  have h1 : w.toNat / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul hw
  have hx : (BitVec.extractLsb' 32 32 w).toNat = w.toNat / 2 ^ 32 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt h1]
  have hy : (BitVec.setWidth 64 (BitVec.extractLsb' 32 32 w)).toNat = w.toNat / 2 ^ 32 := by
    rw [BitVec.toNat_setWidth, hx, Nat.mod_eq_of_lt (Nat.lt_trans h1 (by decide))]
  have e : BitVec.setWidth 64 (BitVec.extractLsb' 32 32 w) <<< 3 = BitVec.ofNat 64 (8 * (w.toNat / 2 ^ 32)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, hy, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]
  rw [e, BitVec.add_comm]

omit [XHost] in
/-- The 4-byte read at the cell's own address, as the narrow-read rule writes it. -/
theorem rd_off (a b w : BitVec 64) :
    BitVec.setWidth 32 (w >>> (8 * (a + b - (b + a)).toNat)) = BitVec.setWidth 32 w := by
  rw [BitVec.add_comm a b, BitVec.sub_self, BitVec.toNat_zero, Nat.mul_zero, BitVec.ushiftRight_zero]

omit [XHost] in
/-- The lps count read by `cmpl $0, (%rax)`: the low half of BLOCK word `o`. -/
theorem lps_zero {bw : List (BitVec 64)} {o n : Nat} (h : ConLecheX86.Prove.F1.Decl.u32At bw o 0 = n) :
    BitVec.setWidth 32 (bw.getD o 0#64) = 0#32 ↔ n = 0 := by
  rw [← h, BitVec.toNat_eq, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.zero_mod]
  unfold ConLecheX86.Prove.F1.Decl.u32At
  simp only [Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one]

omit [XHost] in
theorem ty_eq {v : BitVec 32} {w : BitVec 64} : v = BitVec.setWidth 32 w ↔ v.toNat = w.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_eq, BitVec.toNat_setWidth]

omit [XHost] in
theorem lps_nil_of {bw : List (BitVec 64)} {o n : Nat} (h : ConLecheX86.Prove.F1.Decl.u32At bw o 0 = n)
    {a b : BitVec 64} (hz : BitVec.setWidth 32 (bw.getD o 0#64 >>> (8 * (a + b - (b + a)).toNat)) = 0#32) :
    n = 0 := by
  rw [rd_off] at hz; exact (lps_zero h).mp hz

theorem nog_true {T : Tables2} {x : QX T} {a : NOGArgs} {j : Nat} (hj : nogIdx x.hs a.cv.name = some j)
    (h : (nogLit x && nogDeps x a.cv.name (ent j) && nogBool x (ent j) && nogStored x a (ent j)) = true) :
    natOpGuardM x a = some true := by
  unfold natOpGuardM; rw [hj]; exact congrArg some h

set_option hygiene false in
/-- The stored region's memory at a cut or the return: every split of the region's start. -/
macro "st_mem" : tactic => `(tactic| (
  simp only [BodyMem, QCells, DeclCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, QX.upd]
  rw [hS, hS14, ← hsp, e1, e2, e3, e4, e5, tbl_cells j hj hr12,
    words_rec4 x.a.d.db _ x.a.d.dw (4 * x.a.k) (by omega) hrbx, pointsTo64_halves (s.regs.rbx.toBitVec + 8#64), e12,
    WordList.words_cell x.a.d.bb x.a.d.bw _ ho, ← bw_addr (x.a.d.dw.getD (4 * x.a.k + 1) 0#64) x.a.d.bb,
    hcell _ _ hTy hlen]
  xsep hm))

set_option hygiene false in
/-- The same after `nat_shape` (the H cells whole again). -/
macro "st_mem2" : tactic => `(tactic| (
  simp only [BodyMem, QCells, DeclCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, QX.upd]
  rw [hS, hS14, ← hsp, e1, e2, e3, e4, e5, tbl_cells j hj hr12,
    words_rec4 x.a.d.db _ x.a.d.dw (4 * x.a.k) (by omega) hrbx, pointsTo64_halves (s.regs.rbx.toBitVec + 8#64), e12,
    WordList.words_cell x.a.d.bb x.a.d.bw _ ho, ← bw_addr (x.a.d.dw.getD (4 * x.a.k + 1) 0#64) x.a.d.bb]
  xsep hm))

set_option maxHeartbeats 4000000 in
theorem r_stored {k : Nat} (hk : XInfixAt code k) (T : Tables2)
    (hns : (natShapeC T).Meets 0 (Kraken.Labels.label! "nat_shape"))
    (x : QArgs T NOGArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T x R ra t).Region ((natOpGuardC T).Outcome 0 x R ra t) .stored := by
  xenter hk
  obtain ⟨hB, j, hj, hr12, hidx, hlit, hdeps, hbool⟩ := hpre
  have hB0 := hB
  obtain ⟨hsp, h14s, h15s, hdf, hkept, hrbx, hr13, hargs, hacc, hal⟩ := hB
  obtain ⟨h14, h15, ⟨hS, hdi, hk32, hkn, hshape, hrec, hnm, hty, htop⟩, hrep, hroom⟩ := hargs
  obtain ⟨hqacc, ⟨hdacc, htacc⟩, harea⟩ := hacc
  simp only [MachineData.noMem] at h14 h15 hroom harea
  have hroom80 : x.x.lo.toNat + 80 ≤ t.regs.rsp.toBitVec.toNat := hroom
  have hS14 : x.x.S = s.regs.r14.toBitVec := by rw [h14s]; exact h14.symm
  have hB15 : x.x.B = s.regs.r15.toBitVec := by rw [h15s]; exact h15.symm
  have hlen : x.x.hs.length = 4096 := hrep.pins.1
  have hHr : RdOK (s.regs.r14.toBitVec + 8192#64) 16384 := by
    have := hqacc.2.2.2.1; rw [hS14, hlen] at this; exact this
  have hrsp : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have harea0 : StackArea x.x.lo s.regs.rsp.toBitVec := by
    rw [hsp]; exact harea.below (n := 40) (by omega)
  have hroom0 : x.x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, -⟩ := harea.guard (slack := 40) (by omega)
  have hst : RdOK s.regs.rsp.toBitVec 48 := by rw [hsp]; exact hsr
  have hp8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := hst.sub 8 8 (by omega)
  have hp16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := hst.sub 16 8 (by omega)
  have hp24 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := hst.sub 24 8 (by omega)
  have hp32 : RdOK (s.regs.rsp.toBitVec + 32#64) 8 := hst.sub 32 8 (by omega)
  have hp40 : RdOK (s.regs.rsp.toBitVec + 40#64) 8 := hst.sub 40 8 (by omega)
  clear hsr hst
  have hTr : RdOK s.regs.r12.toBitVec 48 := by
    rw [hr12]; exact htacc.sub (48 * j) 48 (by rw [natOpWords_length]; omega)
  have hdlen : x.a.d.dw.length = 4 * x.a.d.cap := hshape.2.1
  have hnc := hshape.1
  have hRb : RdOK s.regs.rbx.toBitVec 32 := by
    rw [hrbx]; exact (RdOK.of_wr hdacc.2.1).sub (8 * (4 * x.a.k)) 32 (by omega)
  have h8360 : RdOK (s.regs.r14.toBitVec + 8360#64) 4 := hrd hHr 8360 (by decide) (by decide)
  have h8484 : RdOK (s.regs.r14.toBitVec + 8484#64) 4 := hrd hHr 8484 (by decide) (by decide)
  have e12 : s.regs.rbx.toBitVec + 8#64 + 4#64 = s.regs.rbx.toBitVec + 12#64 := by rw [BitVec.add_assoc]; rfl
  have h1112 : RdOK (s.regs.r14.toBitVec + 1112#64) 8 := by
    rw [← hS14, ← hS]; exact (RdOK.of_wr hdacc.1).sub 1112 8 (by omega)
  have hlps := hrec.2.1.2.1
  have ho : (x.a.d.dw.getD (4 * x.a.k + 1) 0#64).toNat / 2 ^ 32 < x.a.d.bw.length := by
    have := hlps.1; unfold ConLecheX86.Prove.F1.Decl.lpsWords at this; omega
  have hRw : RdOK (BitVec.setWidth 64 (BitVec.extractLsb' 32 32 (x.a.d.dw.getD (4 * x.a.k + 1) 0#64)) <<< 3 +
      x.a.d.bb) 8 := by
    rw [bw_addr]; exact (RdOK.of_wr hdacc.2.2).sub _ 8 (by omega)
  have hTy : OffOk (ent j).ty := (ent_ok ⟨j, hj⟩).2.1
  have hHN : RdOK (s.regs.r14.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 (ent j).ty)) 4 := by
    rw [← hcell_addr' _ hTy.1 hTy.2.1]
    exact hHr.sub _ 4 (by have := hTy.1; have := hTy.2.1; have := hTy.2.2; omega)
  obtain ⟨e1, e2, e3, e4, e5⟩ := fr_addr hsp
  clear hmem
  refine wpS_cut (fun q hq1 hq2 => ?_)
  simp only [BodyMem, QCells, DeclCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, QX.upd]
  rw [hS, hS14, ← hsp, e1, e2, e3, e4, e5, tbl_cells j hj hr12,
    words_rec4 x.a.d.db _ x.a.d.dw (4 * x.a.k) (by omega) hrbx, pointsTo64_halves (s.regs.rbx.toBitVec + 8#64), e12,
    WordList.words_cell x.a.d.bb x.a.d.bw _ ho, ← bw_addr (x.a.d.dw.getD (4 * x.a.k + 1) 0#64) x.a.d.bb,
    hcell _ _ hTy hlen]
  have hf2 : ((BitVec.ofNat 32 (ent j).flags &&& 2#32) == 0#32) = ((ent j).flags / 2 % 2 == 0) := flag2 ⟨j, hj⟩
  have hl0 : ConLecheX86.Prove.F1.Decl.u32At x.a.d.bw ((x.a.d.dw.getD (4 * x.a.k + 1) 0#64).toNat / 4294967296) 0 =
      x.a.cv.lps.length := hlps.2.1
  have hcty : (x.a.d.dw.getD (4 * x.a.k + 2) 0#64).toNat % 2 ^ 32 = x.a.cv.type := hrec.2.1.2.2
  clear hHr
  xrun hk
  ·
    rename_i hnz
    rw [rd_off] at hnz
    have hne : x.a.cv.lps.length ≠ 0 := fun h0 => by
      rw [(lps_zero hl0).mpr h0, beq_self_eq_true] at hnz; exact Bool.noConfusion hnz
    have hE : x.a.cv.lps.isEmpty = false :=
      Bool.eq_false_iff.mpr (fun h => hne (by rw [List.isEmpty_iff.mp h]; rfl))
    xcut .no
    · exact ⟨BodyRegs.mono hB0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl, j, hj, hr12, hidx,
        nog_false hidx (by simp only [nogStored, hE, Bool.false_and, Bool.and_false])⟩
    · exact sat_cut q hq1 hq2 (by st_mem)
  all_goals
    have hE : x.a.cv.lps.isEmpty = true :=
      List.isEmpty_iff.mpr (List.eq_nil_of_length_eq_zero (lps_nil_of hl0 (by assumption)))
  ·
    rename_i hne
    have hne' : hof x.x.hs (ent j).ty ≠ x.a.cv.type := fun he => by
      rw [ty_eq.mpr (he.trans hcty.symm), beq_self_eq_true] at hne; exact Bool.noConfusion hne
    xcut .no
    · exact ⟨BodyRegs.mono hB0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl, j, hj, hr12, hidx,
        nog_false hidx (by simp only [nogStored, hE, beq_eq_false_iff_ne.mpr hne', Bool.true_and, Bool.false_and,
          Bool.and_false])⟩
    · exact sat_cut q hq1 hq2 (by st_mem)
  ·
    have heq : x.x.hs.getD (((ent j).ty - 8192) / 4) 0#32 =
        BitVec.setWidth 32 (x.a.d.dw.getD (4 * x.a.k + 2) 0#64) := by assumption
    have hfz : (BitVec.ofNat 32 (ent j).flags &&& 2#32) = 0#32 := by assumption
    have hT : hof x.x.hs (ent j).ty = x.a.cv.type := (ty_eq.mp heq).trans hcty
    have hF : ((ent j).flags / 2 % 2 == 0) = true := by rw [← hf2]; exact beq_iff_eq.mpr hfz
    have hSt : nogStored x.x x.a (ent j) = true := by
      simp only [nogStored, hE, hT, beq_self_eq_true, hF, Bool.true_and, Bool.true_or]
    xcut .yes
    · exact ⟨BodyRegs.mono hB0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl, j, hj, hr12, hidx,
        nog_true hidx (by simp only [hlit, hdeps, hbool, hSt, Bool.true_and])⟩
    · exact sat_cut q hq1 hq2 (by st_mem)

  ·
    have heq : x.x.hs.getD (((ent j).ty - 8192) / 4) 0#32 =
        BitVec.setWidth 32 (x.a.d.dw.getD (4 * x.a.k + 2) 0#64) := by assumption
    have hfs : (BitVec.ofNat 32 (ent j).flags &&& 2#32 == 0#32) = false := by assumption
    have hT : hof x.x.hs (ent j).ty = x.a.cv.type := (ty_eq.mp heq).trans hcty
    have hF0 : ((ent j).flags / 2 % 2 == 0) = false := by rw [← hf2]; exact hfs
    rw [← hcell s.regs.r14.toBitVec x.x.hs hTy hlen]
    xrun hk
    refine call_ns (y := x.x.upd q) (a := ⟨hof x.x.hs 8360, 0, hof x.x.hs 8484, 1⟩) (F := ?F1) (by xtgt) hns ?m1
      hal0 hdf hS14.symm hB15.symm ?r1 hq2 hroom0 hqacc harea0 ?e1 ?k1
    case m1 =>
      simp only [QCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, QX.upd]
      rw [hS14]; xnormt; xent
    case r1 =>
      exact ⟨sw_hof _ _, node_of_decodeN (dec_BI_N_BOOL hrep.pins), by simp, show (0 : Nat) < 2 ^ 32 by decide,
        sw_ofNat _, BitVec.isLt _, rfl, Nat.le_refl 1⟩
    case e1 =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14s h15s hkept, by xdrop hm'⟩))
    case k1 =>
    intro s1 p1 hp1 hrep1 hres1
    have hb1 := ns_bool hres1
    simp only [QCells, HCells, ConLecheX86.Prove.F9.PinsB.HCells, QX.upd]
    rw [hS14]
    xrun hk
    ·
      have h1 : natShapeM x.x (hof x.x.hs 8360) 0 (hof x.x.hs 8484) 1 = false := hb1.1 (by assumption)
      xcut .no
      · exact ⟨BodyRegs.mono hB0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl, j, hj, hr12, hidx,
          nog_false hidx (by simp only [nogStored, hE, hT, beq_self_eq_true, hF0, h1, Bool.true_and, Bool.false_or,
            Bool.and_false])⟩
      · exact sat_cut p1 (Nat.le_trans hp1 hq1) hrep1 (by st_mem2)
    ·
      have h1 : natShapeM x.x (hof x.x.hs 8360) 0 (hof x.x.hs 8484) 1 = true := hb1.2 (by assumption)
      have hSt : nogStored x.x x.a (ent j) = true := by
        simp only [nogStored, hE, hT, beq_self_eq_true, hF0, h1, Bool.true_and, Bool.false_or]
      xcut .yes
      · exact ⟨BodyRegs.mono hB0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl, j, hj, hr12, hidx,
          nog_true hidx (by simp only [hlit, hdeps, hbool, hSt, Bool.true_and])⟩
      · exact sat_cut p1 (Nat.le_trans hp1 hq1) hrep1 (by st_mem2)
/-! ## The theorem -/

theorem natOpGuard_meets_code {k : Nat} (hk : XInfixAt code k) (T : Tables2)
    (hns : (natShapeC T).Meets 0 (Kraken.Labels.label! "nat_shape"))
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")) :
    (natOpGuardC T).Meets 0 (Kraken.Labels.label! "nat_op_guard") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T x R ra t).runs_label (fun
      | .entry => r_entry hk T x R ra t
      | .find => r_find hk T x R ra t
      | .hit => r_hit hk T hns x R ra t
      | .dep => r_dep hk T hef x R ra t
      | .depsOk => r_depsOk hk T hns x R ra t
      | .stored => r_stored hk T hns x R ra t
      | .yes => r_yes hk T x R ra t
      | .no => r_no hk T x R ra t)
    .entry rfl ⟨rfl, hdf, hal, hargs, hacc⟩ hmem

theorem nat_op_guard_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_op_guard k) (T : Tables2)
    (hns : (natShapeC T).Meets 0 (Kraken.Labels.label! "nat_shape"))
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")) :
    (natOpGuardC T).Meets 0 (Kraken.Labels.label! "nat_op_guard") :=
  natOpGuard_meets_code (code_eq_text ▸ hk) T hns hef

end ConLecheX86.F2.Prove.F9.PinsC.NatOpGuard
