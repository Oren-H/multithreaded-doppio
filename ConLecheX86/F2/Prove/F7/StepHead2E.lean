import ConLecheX86.F2.Prove.F7.StepHead2Base

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Step
open_if_ns ConLecheX86.Prove

open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm
open ConLecheX86.F2.Prove.F7.Loop (UnfoldM stepUC uwlC HDL limW resUW costUW wpS_callKJ)

noncomputable section

section Regions

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (UW : UnfoldM)

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees V K UW nu n) (y : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData)  :
    (cuts V K UW n y R ra t).Region ((stepUC V K UW n).Outcome 0 y R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨h14, h15, ⟨hdi, hsi, hdx, hla, hlb⟩, hrep, hφn, hφt, hlo, -⟩, ⟨hacc, -, harea⟩,
    hal⟩ := hpre
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have hwf := hrep.1.wf
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hla
  have hspa := span_of_viewE hrep.1 hva
  obtain ⟨⟨-, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hwB' : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15]; exact hwB
  have hpre_eq : (stepUC V K UW n).pre y t.noMem = KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
      memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) := rfl
  rw [hpre_eq] at hmem ⊢
  simp only [KnotWords, LimitCell, emp_sepConj, KCells, StoreCells2] at hmem ⊢
  rw [← h14, ← hsp, ← h15] at hmem ⊢
  xrunH hk
  case ht =>
    xend
    rw [← sepConj_assoc] at hm
    exact rmC_end ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm
  case h.hf =>
    rename_i hg
    have hge : y.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
    have hsl : cStackSlack = 331776 := rfl
    have h104 : y.lo.toNat + 104 ≤ s.regs.rsp.toBitVec.toNat := by lia
    rw [memRegion_split_below (n := 104) h104]
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 104) (by lia)
    have ha32 := hla.lt32 hrep.1.wf
    have hsub : (s.regs.rsp.toBitVec - 104#64).toNat = s.regs.rsp.toBitVec.toNat - 104 := by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
    have e104 : s.regs.rsp.toBitVec - 104#64 + 104#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e96 : s.regs.rsp.toBitVec - 104#64 + 96#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e88 : s.regs.rsp.toBitVec - 104#64 + 88#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e80 : s.regs.rsp.toBitVec - 104#64 + 80#64 = s.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e72 : s.regs.rsp.toBitVec - 104#64 + 72#64 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    xrunH hk
    ·
      have h5 := ‹(BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) == 5#8) = false›
      have h5' : (BitVec.setWidth 8 (y.x.img.us.getD y.a.a 0#32) == 5#8) = false := by
        first | (rw [hdi] at h5; exact h5) | exact h5
      have hna : ∀ f x, va ≠ .app f x := fun f x he =>
        notApp_of_tag8 hrep.1.arena hla h5' f x (by rw [hva, he])
      have hself := head_self hwf hva hna
      intro m' hm'
      rw [memRegion_split (s.regs.rsp.toBitVec - 104#64) 64 8 (by lia),
        memRegion_cells (s.regs.rsp.toBitVec - 104#64) 8 (by lia), cells_succ _ 7, cells_succ _ 6, cells_succ _ 5,
        cells_succ _ 4, cells_succ _ 3, cells_succ _ 2, cells_succ _ 1, cells_succ _ 0, cells_zero] at hm'
      obtain ⟨hh, hh1, hh2⟩ := hm'
      simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh1
      obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, hh1⟩ := hh1
      have hm' : SepProp.Satisfies _ m' := ⟨hh, hh1, hh2⟩
      refine exit_cut (C := cuts V K UW n y R ra t) (Cut.haDone [v0, v1, v2, v3, v4, v5, v6, v7] y.a.a) rfl
        (M := fun m'' => m'' = m') ?_ m' rfl
      intro m'' e
      subst e
      refine ⟨⟨⟨?_, hdf, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdx, ?_, ?_, ?_, ?_, ?_, hlo, hφn, hφt, hla, hlb⟩,
        rfl, hdi, hsi, hdi, hself, hla, hrep, hacc⟩, ?_, ?_⟩
      · show s.regs.rsp.toBitVec - 104#64 = t.regs.rsp.toBitVec - 104#64; rw [hsp]
      · rw [← hsaved.2.2.2.2.1]; exact h14
      · rw [← hsaved.2.2.2.2.2]; exact h15
      · rw [← hsp]; exact hal
      · rw [← hsp]; lia
      · rw [← hsp]; exact harea
      · show m'' ⊨ CutMem V y R ra t [v0, v1, v2, v3, v4, v5, v6, v7] y.x y.φ
        simp only [CutMem, FrameS, KnotWords, LimitCell, KCells, StoreCells2, pointsToWords64_cons,
          pointsToWords64_nil, sepConj_emp]
        rw [← hsp, ← h14, ← h15, hsub, e104, e96, e88, e80, e72, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1,
          ← hsaved.2.2.2.1]
        xsep hm'
      · show 2 ^ 33 + 1 + y.a.a < 2 ^ 34
        lia
    ·
      have h5 := ‹BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) = 5#8›
      have h5' : BitVec.setWidth 8 (y.x.img.us.getD y.a.a 0#32) = 5#8 := by
        first | (rw [hdi] at h5; exact h5) | exact h5
      have hia := isApp_of_tag8 hrep.1.arena hla h5'
      intro m' hm'
      rw [memRegion_split (s.regs.rsp.toBitVec - 104#64) 64 8 (by lia),
        memRegion_cells (s.regs.rsp.toBitVec - 104#64) 8 (by lia), cells_succ _ 7, cells_succ _ 6, cells_succ _ 5,
        cells_succ _ 4, cells_succ _ 3, cells_succ _ 2, cells_succ _ 1, cells_succ _ 0, cells_zero] at hm'
      obtain ⟨hh, hh1, hh2⟩ := hm'
      simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh1
      obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, hh1⟩ := hh1
      have hm' : SepProp.Satisfies _ m' := ⟨hh, hh1, hh2⟩
      refine exit_cut (C := cuts V K UW n y R ra t) (Cut.ha [v0, v1, v2, v3, v4, v5, v6, v7] y.a.a) rfl
        (M := fun m'' => m'' = m') ?_ m' rfl
      intro m'' e
      subst e
      refine ⟨⟨⟨?_, hdf, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdx, ?_, ?_, ?_, ?_, ?_, hlo, hφn, hφt, hla, hlb⟩,
        rfl, hdi, hsi, hdi, rfl, hla, hrep, hacc, hia⟩, ?_, ?_⟩
      · show s.regs.rsp.toBitVec - 104#64 = t.regs.rsp.toBitVec - 104#64; rw [hsp]
      · rw [← hsaved.2.2.2.2.1]; exact h14
      · rw [← hsaved.2.2.2.2.2]; exact h15
      · rw [← hsp]; exact hal
      · rw [← hsp]; lia
      · rw [← hsp]; exact harea
      · show m'' ⊨ CutMem V y R ra t [v0, v1, v2, v3, v4, v5, v6, v7] y.x y.φ
        simp only [CutMem, FrameS, KnotWords, LimitCell, KCells, StoreCells2, pointsToWords64_cons,
          pointsToWords64_nil, sepConj_emp]
        rw [← hsp, ← h14, ← h15, hsub, e104, e96, e88, e80, e72, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1,
          ← hsaved.2.2.2.1]
        xsep hm'
      · show 2 ^ 33 + 2 + y.a.a < 2 ^ 34
        lia

set_option maxHeartbeats 16000000 in
theorem r_ha (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW nu n) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData) (sl : List (BitVec 64)) (cur : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n y R ra t).Region ((stepUC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n).Outcome 0 y R ra t) (.ha sl cur) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hax, happ, hlc, hrep, hacc, f, x, hvc⟩ := hpre
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  have hwf := hrep.1.wf
  have hwf2 := hrep.1.wf2
  have hspc := span_of_viewE hrep.1 hvc
  obtain ⟨⟨-, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hwB' : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact hwB
  have hfl : y.x.img.us.getD (cur + 1) 0#32 = BitVec.ofNat 32 f :=
    (ConLecheX86.F2.Prove.F7.Arm.fields_of_viewE hrep.1.arena hvc).1
  obtain ⟨hha, hfc, hlf⟩ := head_app hwf hvc
  have hfc' : @LT.lt Nat instLTNat f cur := hfc
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  have hspf := span_of_viewE hrep.1 hvf
  have hf32 : f < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hlf
  have hf64 : (BitVec.ofNat 64 f).toNat = f := by simp only [BitVec.toNat_ofNat]; lia
  simp only [CutMem, FrameS, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  xstep 2
  refine ha_wpS_rax (v := BitVec.ofNat 64 f) ?_ ?_
  · exact ha_child hax hfl hf32
  xrunH hk
  ·
    have h5 := ‹BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) = 5#8›
    have h5' : BitVec.setWidth 8 (y.x.img.us.getD f 0#32) = 5#8 := by
      first | (rw [hf64] at h5; exact h5) | (rw [Nat.mod_eq_of_lt (by lia)] at h5; exact h5) | exact h5
    xcut (.ha sl f)
    · exact ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hf64, happ.trans hha, hlf, hrep, hacc, isApp_of_tag8 hrep.1.arena hlf h5'⟩
    · simp only [CutMem, FrameS, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals lia
  ·
    have h5 := ‹(BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) == 5#8) = false›
    have h5' : (BitVec.setWidth 8 (y.x.img.us.getD f 0#32) == 5#8) = false := by
      first | (rw [hf64] at h5; exact h5) | (rw [Nat.mod_eq_of_lt (by lia)] at h5; exact h5) | exact h5
    have hna : ∀ g z, vf ≠ .app g z := fun g z he => notApp_of_tag8 hrep.1.arena hlf h5' g z (by rw [hvf, he])
    xcut (.haDone sl f)
    · exact ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hf64, (happ.trans hha).trans (head_self hwf hvf hna), hlf, hrep, hacc⟩
    · simp only [CutMem, FrameS, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals lia

end Regions

end

end ConLecheX86.F2.Prove.F7.Step
