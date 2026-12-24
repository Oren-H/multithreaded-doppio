import ConLecheX86.F2.Prove.Walk.LrTopKeep
import ConLecheX86.F2.Prove.Walk.LrAsm
import ConLecheX86.F2.Prove.Walk.WnClear
import ConLecheX86.Hand.Memo.RangeNum

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Hand.Lx (keyW)

namespace ConLecheX86.F2.Prove.Walk.LrTop
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.Lr (TopArgs TopPre TopMem topC PinP PinOK)
open ConLecheX86.F2.Prove.Walk.LrTopWays
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumGeom numW oWn wnWords clearC NFresh)
open ConLecheX86.F2.Prove.Walk.Range (numW_succ numW_last)

variable [XHost] {V V0 : Tables2} {fe : EnvV}

omit [XHost] in
/-- The third pin: the levels' node and the number of names. -/
theorem pin2 {B r10 : BitVec 64} {us n : Nat} (hu : us < 2 ^ 32) (hn : n < 2 ^ 32) (h : r10.toNat = n) :
    ((B + BitVec.ofNat 64 (4 * (us + 4)) - B - 16#64) >>> 2) <<< 32 ||| r10 = keyW us n := by
  have e1 : B + BitVec.ofNat 64 (4 * (us + 4)) - B - 16#64 = BitVec.ofNat 64 (4 * us) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := B.isLt
    lia
  have e2 : (BitVec.ofNat 64 (4 * us) >>> 2).toNat = us := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; lia
  apply BitVec.eq_of_toNat_eq
  rw [e1, BitVec.toNat_or, BitVec.toNat_shiftLeft, e2, h, Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; lia), ← Nat.shiftLeft_add_eq_or_of_lt hn,
    Nat.shiftLeft_eq]
  unfold keyW
  rw [BitVec.toNat_ofNat]
  lia

section regions

variable {k : Nat} (hk : XInfixAt LrTopCode.code_inst_lr k) (K : KeepSide V fe) (N : NumSide V V0) {dm dd : Nat}
  (hcl : clearC.Meets 16 (Kraken.Labels.label! "wk_clear")) (x : TopArgs V) (R : SepProp)
  (ra : Int64) (t : MachineData) (G : TopG V dm dd x t) (hw : WalkCase fe x t)
include hk hcl G hw

set_option maxHeartbeats 4000000 in
/-- **The pins, the walk's words, the number.** -/
theorem r_pin (kp : Kp) (pooled : Bool) (pa : Nat) : (pcuts K N dd x R ra t).Region (pinPost dm dd x R ra t) (.pin kp pooled pa) := by
  xenter hk
  obtain ⟨⟨hsp, h14, h15, hdf⟩, hdi, hsi, h10, h11, hbx, hpin, hkp⟩ := hpre
  obtain ⟨hP, hrcx, hrdx, htop, hrdi, hE, -⟩ := id G.args
  obtain ⟨n1, n2, n3, n4⟩ := G.nums
  obtain ⟨hsa, hva, hwa, hra, hlx, hea⟩ := id G.acc
  have hdd := G.dd64
  have hal := G.al
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  have hfr : WrOK s.regs.rsp.toBitVec 168 := by
    have := StackOK.wr G.stk hdd (j := 168) (n := 168) (by lia) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 168 = s.regs.rsp.toBitVec from hsp.symm] at this
  have hfrd := RdOK.of_wr hfr
  have hus : x.usn < 2 ^ 32 := by
    have hv := ConLecheX86.Hand.Lx.node_of_viewE hP.view
    have h1 : x.usn < x.L := hP.ok.wf.kids_lt hv x.usn (by simp [Node.kids])
    have h2 : (x.st.decodeE x.L).isSome := ConLecheX86.Link.decodeE_isSome_of_view hP.ok.wf hP.view
    exact Nat.lt_trans h1 (ConLecheX86.F2.Prove.Walk.Lr.handle_lt32' hP.ok h2)
  have h2 := pin2 (B := s.regs.r15.toBitVec) (r10 := s.regs.r10.toBitVec) hus hw.names32 h10
  have h11' : s.regs.r11.toBitVec = s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (x.usn + 4)) := by rw [h11, h15]; rfl
  rw [← h11'] at h2
  have hrdx' : t.regs.rdx.toBitVec = BitVec.ofNat 64 x.vs.length := by rw [← hrdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsav : fp t = s.regs.rsp.toBitVec := hsp.symm
  have hno := N.numOK x.vi
  obtain ⟨hwT, hng, -⟩ := (N.acc hva).2
  rw [show t.noMem.regs.r14 = t.regs.r14 from rfl, ← h14] at hwT hng
  simp only [pinMem, args4]
  rw [topMem_dn N]
  simp only [TopMemN, Range.Cells]
  rw [hsav, ← h14, ← h15]
  generalize hA : savedMem ra t = A
  generalize hB : kp.mem K s.regs.rsp.toBitVec = B
  have hsub8 : t.regs.rsp.toBitVec - BitVec.ofNat 64 (168 + 8) = s.regs.rsp.toBitVec - 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsub24 : t.regs.rsp.toBitVec - BitVec.ofNat 64 (168 + 8 + 16) = s.regs.rsp.toBitVec - 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [rgn _ (a := 168) (n := 8) (by lia) hdd, rgn _ (a := 168 + 8) (n := 16) (by lia) hdd, hsub8, hsub24]
  generalize hC : memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - (168 + 8 + 16)) = C
  generalize hnst : N.num x.vi = nst at hno
  have hbx' : s.regs.rbx.toBitVec = (pinP x t pooled pa).w0 := hbx
  have hL : t.regs.rcx.toBitVec = BitVec.ofNat 64 x.L := by rw [← hrcx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hlv : lvAt x t = s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (x.usn + 4)) := by rw [h15]; rfl
  have hInF : ∀ s' : MachineData, s'.regs.rsp = s.regs.rsp → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → InF t s' :=
    fun s' a b c d => ⟨by rw [a]; exact hsp, b.trans h14, c.trans h15, d⟩
  have hmemG : ∀ c : NumSt, genMem K N dd x R ra t kp pooled pa c =
      A ∗ (B ∗ ((((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ (((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rsi.toBitVec) ∗
        (((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rdx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.rcx.toBitVec)))) ∗
        (((s.regs.rsp.toBitVec ↦₆₄ s.regs.rbx.toBitVec) ∗ (((s.regs.rsp.toBitVec + 8#64) ↦₆₄ lvAt x t) ∗ (((s.regs.rsp.toBitVec + 16#64) ↦₆₄
          keyW x.usn x.ks.length) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rcx.toBitVec)))) ∗
        ((memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec - 24#64) 16 ∗ C)) ∗
          (((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ ((V0.cells s.regs.r14.toBitVec (N.down x.vi) ∗ NumCells s.regs.r14.toBitVec c) ∗
          ((((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ (((s.regs.r14.toBitVec + 448#64) ↦₆₄ s.regs.rsi.toBitVec) ∗
            (((s.regs.r14.toBitVec + 456#64) ↦₆₄ t.regs.rdx.toBitVec) ∗ (((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗
            (((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ ((x.wbase ↦₆₄* x.ws) ∗
              ConLecheX86.Prove.Store.pointsToWords32 (t.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * x.vs.length)) x.vs)))))) ∗
            ((s.regs.r14.toBitVec + 3840#64) ↦₆₄ x.c0)))) ∗
          (ConLecheX86.Hand.Lx.LxCells s.regs.r14.toBitVec x.lxb x.lxws ∗ ConLecheX86.Prove.Env.EnvCells s.regs.r14.toBitVec x.e)) ∗ R))))) := by
    intro c
    rw [hsi, hlv, hbx', ← hsub8, ← hsub24, ← hC, ← rgn _ (a := 168 + 8) (n := 16) (by lia) hdd, ← rgn _ (a := 168) (n := 8) (by lia) hdd, h15]
    simp only [genMem, args4, TopMemN, Range.Cells]
    rw [hsav, ← h14, hA, hB, show (pinP x t pooled pa).words t.regs.r15.toBitVec = [(pinP x t pooled pa).w0,
      t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (x.usn + 4)), keyW x.usn x.ks.length, BitVec.ofNat 64 x.L] from rfl, hL, hrdx']
    simp only [pointsToWords64, BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp]
  simp only [NumCells]
  generalize hN0 : numW nst.num = n0
  generalize hO0 : numW nst.old = o0
  xrun hk stops ["inst_lr__num"]
  ·
    have hnc : nst.num + 1 < 2 ^ 16 := by
      have h4 : decide (4294967296 ≤ 65536 + n0.toNat) = false := by assumption
      rw [← hN0, ConLecheX86.F2.Prove.Walk.Wn.numW_toNat hno.num] at h4
      simp only [decide_eq_false_iff_not] at h4; lia
    xcut (.gen kp pooled pa { nst with num := nst.num + 1 })
    · exact ⟨hInF _ rfl rfl rfl hdf, hdi, trivial, hsp, hbx', hpin, hkp, hno.next hnc, trivial, Nat.lt_succ_of_le hno.old,
        fun _ _ => ⟨hno.fresh.startQ hnc, ConLecheX86.F2.Prove.Walk.Wn.WkInv.start hno.wk hnc⟩⟩
    · rw [hmemG, ← h2]
      simp only [NumCells]
      rw [← numW_succ hnc, hN0, hO0]
      xsep hm
  ·
    have hc : ¬ nst.num + 1 < 2 ^ 16 := by
      have h4 : decide (4294967296 ≤ 65536 + n0.toNat) = true := by assumption
      rw [← hN0, ConLecheX86.F2.Prove.Walk.Wn.numW_toNat hno.num] at h4
      simp only [decide_eq_true_eq] at h4; lia
    have h0 : n0 + 65536#32 = numW 0 := by rw [← hN0]; exact numW_last hno.num hc
    rw [h0]
    xcallHe hcl with (⟨0, nst.old, nst.wn, nst.wk⟩ : NumSt) (frame := Fw)
    case Fw =>
      exact (((s.regs.r14.toBitVec + 456#64) ↦₆₄ t.regs.rdx.toBitVec) ∗
        (((s.regs.r14.toBitVec + 448#64) ↦₆₄ s.regs.rsi.toBitVec) ∗ (((s.regs.rsp.toBitVec + 16#64) ↦₆₄
          ((s.regs.r11.toBitVec - s.regs.r15.toBitVec - 16#64) >>> 2 <<< 32 ||| s.regs.r10.toBitVec)) ∗
        (((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rcx.toBitVec) ∗ ((s.regs.rsp.toBitVec ↦₆₄ s.regs.rbx.toBitVec) ∗ (A ∗ (B ∗
        ((((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ (((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rsi.toBitVec) ∗
        (((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rdx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.rcx.toBitVec)))) ∗
        (((s.regs.rsp.toBitVec + 8#64) ↦₆₄ lvAt x t) ∗ (C ∗ ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗
          (V0.cells s.regs.r14.toBitVec (N.down x.vi) ∗ (((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ (((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗
            (((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ ((x.wbase ↦₆₄* x.ws) ∗ (((s.regs.r14.toBitVec + 3840#64) ↦₆₄ x.c0) ∗
          ConLecheX86.Prove.Store.pointsToWords32 (t.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * x.vs.length)) x.vs))))))) ∗
          ((ConLecheX86.Hand.Lx.LxCells s.regs.r14.toBitVec x.lxb x.lxws ∗ ConLecheX86.Prove.Env.EnvCells s.regs.r14.toBitVec x.e) ∗ R))))))))))))
    case hd => decide
    case hmem =>
      simp only [clearC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, NumCells]
      rw [hO0, show s.regs.rsp.toBitVec - 8 - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xent
    case hal =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs => exact ⟨hno.len, hng⟩
    case hacc => exact ⟨hS, hwT⟩
    case hstk =>
      show StackAt 16 (s.regs.rsp.toBitVec - 8)
      exact (ConLecheX86.F2.Prove.Walk.GoM.stack_kid G.stk (j := 176) (by lia) hdd (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))).mono (by lia) (by lia)
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨rfl, h14', h15', hdf', -⟩ := hends
      have hR : ∀ {P F : SepProp}, (P ⊢ R ∗ F) → (P ⊢ SepProp.anyHeap ∗ R) := fun h =>
        entails_trans h (entails_trans (Entails.of_eq (sepConj_comm _ _)) (sepConj_mono_left (SepProp.entails_anyHeap _)))
      exact Runs.done (Or.inl (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf', Kept.intro⟩,
        SepProp.Satisfies.mono (hR (by xent)) hm'⟩)))
    case hret =>
      intro s' _
      simp only [clearC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ConLecheX86.F2.Prove.Walk.Range.wpS_pure fun hφ => ?_
      rw [show s.regs.rsp.toBitVec - 8 - 16#64 = s.regs.rsp.toBitVec - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      obtain ⟨hdi', -, -, -, -, htn⟩ := hφ
      xrun hk stops ["inst_lr__num"]
      xcut (.gen kp pooled pa nst.cleared)
      · exact ⟨hInF _ rfl rfl rfl rfl, hdi'.trans hdi, trivial, hsp, hbx', hpin, hkp, ConLecheX86.F2.Prove.Walk.Wn.NumOK.cleared hno.wk htn, Nat.le_refl _, Nat.zero_lt_one,
          fun _ _ => ⟨(NFresh.clear 0).startQ (N := 0) (by decide), ConLecheX86.F2.Prove.Walk.Wn.WkInv.start (N := 0) (ConLecheX86.F2.Prove.Walk.Wn.wk_cleared hno.wk htn 0) (by decide)⟩⟩
      · rw [hmemG, ← h2]
        simp only [NumCells, ConLecheX86.F2.Prove.Walk.Wn.NumSt.cleared] at hm ⊢
        xsep hm

end regions

end ConLecheX86.F2.Prove.Walk.LrTop
