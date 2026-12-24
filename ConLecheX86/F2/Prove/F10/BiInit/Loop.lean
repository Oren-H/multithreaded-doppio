import ConLecheX86.F2.Prove.F10.BiInit.Common
import ConLecheX86.F2.Prove.F10.BiInit.Step
import ConLecheX86.Prove.F10.BiInit.Loop

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F10.BiInit
open ConLecheX86.Prove.F10.BiInit (dec_op dec_dst dec_a dec_b dec_dst_lt reg_cons stack_join z32')
open ConLecheX86.Prove.F10.BiInit (Arm Arm.op StackCells rg stepsA nstepsA strlenA strsA HRel HCells RoCells boolW)

variable [XHost]

/-- The registers at an arm from the loop head's (the step word `w` at `r12 = k`). -/
theorem arm_regs {T : BiTabs} {x : Args T} {t s s' : MachineData} {k : Nat} (o : Arm)
    (hL : LoopRegs x t k s') (hkN : k < x.ws.length) (hr : s.regs.r12.toBitVec.toNat = k)
    (hd : (BitVec.setWidth 32 (BitVec.setWidth 16 (x.ws.getD s.regs.r12.toBitVec.toNat 0#64 >>> 8))).ult 4096#32 = true)
    (ho : BitVec.setWidth 32 (BitVec.setWidth 8 (x.ws.getD s.regs.r12.toBitVec.toNat 0#64)) = BitVec.ofNat 32 o.op)
    (hbp : s'.regs.rbp.toBitVec =
      BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (x.ws.getD s.regs.r12.toBitVec.toNat 0#64 >>> 8))))
    (hdi : s'.regs.rdi.toBitVec =
      BitVec.setWidth 64 (BitVec.setWidth 32 (x.ws.getD s.regs.r12.toBitVec.toNat 0#64 >>> 24) &&& 1048575#32))
    (hsi : s'.regs.rsi.toBitVec = x.ws.getD s.regs.r12.toBitVec.toNat 0#64 >>> 44) :
    ArmRegs x t o k s' := by
  rw [hr] at hd ho hbp hdi hsi
  have hop : (decStep (x.mws.getD k 0)).op = o.op := by
    rw [mws_getD hkN, ← dec_op, ho, BitVec.toNat_ofNat]
    cases o <;> rfl
  refine ⟨hL, hkN, hop, ?_, ?_, ?_, ?_⟩
  · rw [mws_getD hkN]; exact dec_dst_lt _ hd
  · simp only [rg]; rw [hbp, mws_getD hkN, dec_dst]
  · simp only [rg]; rw [hdi, mws_getD hkN, dec_a]
  · simp only [rg]; rw [hsi, mws_getD hkN, dec_b]

set_option hygiene false in
/-- The cut at an arm from the loop head's dispatch. -/
local macro "armcut " o:term : tactic => `(tactic| (
  xcut (.arm $o k c)
  · exact ⟨arm_regs $o ⟨hsp, hdf, hkept, h14, h15, hbx, h13, h12⟩ hkN hr12' (by assumption) (by assumption)
      rfl rfl rfl, hinv, hacc0, hal⟩
  · simp only [LoopMem, StackCells, BiCells, HCells, RoCells, stepsA, nstepsA, strlenA, strsA]
    rw [hbx] at hm
    xsep hm
  · omega))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem r_loop {k0 : Nat} (hk : XInfixAt code k0) {T : BiTabs} (x : Args T) (R : SepProp) (ra : Int64)
    (t : MachineData) (k : Nat) (c : LoopG T) : (cuts x R ra t).Region (Post x R ra t) (.loop k c) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hbx, h13, h12⟩, hinv, hacc, hal⟩ := hpre
  have hacc0 := hacc
  obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7, hstk⟩ := hacc
  simp only [LoopMem, StackCells, BiCells, HCells, RoCells, stepsA, nstepsA, strlenA, strsA] at hmem ⊢
  simp only [stepsA, nstepsA, strlenA, strsA] at hA4 hA5 hA6 hA7 hbx
  rw [← h14, ← h15] at hA1; rw [← h14] at hA2 hA3
  have hhl : c.hs.length = 4096 := hinv.hrel.1
  have hwl := hinv.wsl
  rw [← hbx] at hA4 ⊢
  have hle := hinv.le
  xrun hk
  ·
    rename_i hlt
    have hkN : k < x.ws.length := by
      rw [h12, h13] at hlt
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hlt
      rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)] at hlt
      exact hlt
    have hr12 : s.regs.r12.toBitVec.toNat < x.ws.length := by
      rw [h12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]; exact hkN
    have hr12' : s.regs.r12.toBitVec.toNat = k := by
      rw [h12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    xrun hk
    · armcut .copy
    · armcut .app
    · armcut .lit
    · armcut .pi
    · armcut .lam
    · armcut .const
    · armcut .bvar
    · armcut .nstr
    · armcut .str
    · armcut .llist
    · armcut .sort
    · armcut .lparam
    · armcut .lsucc
    · armcut .lmax
    · armcut .fvar
    · armcut .flag
    · armcut .nanon
    · armcut .lzero
    · armcut .proj
    · armcut .natlit
    all_goals (xend; exact bi_exh h14 h15 hdf hkept hm)
  ·
    rename_i hge
    have h67 : 67 < c.hs.length := by lia
    have h68 : 68 < c.hs.length := by lia
    have hw14 : WrOK s.regs.r14.toBitVec 4096 := hA1.1
    have hrs : RdOK (s.regs.rsp.toBitVec - 8#64) 56 := by
      have hs := hstk
      unfold StackOK StackAt at hs
      have e : t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [e] at hs
      exact hs.1
    xrun hk
    refine exit_end (fun m hm => ?_)
    have hkN : k = x.ws.length := by
      rw [h12, h13] at hge
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hge
      rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)] at hge
      lia
    have hrun : runStepsF2 x.bs x.mws x.r0 = some c.r := by
      have h := hinv.run
      rwa [List.take_of_length_le (by simp only [Args.mws, List.length_map]; lia)] at h
    obtain ⟨-, hV, -⟩ := hacc0
    refine Or.inl ⟨rfl, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, h14, h15⟩, ?_⟩, hkept, trivial⟩
    · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · apply sysv_ret_mem (by lia)
      simp only [biInitC, MachineData.noMem]
      refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
        (Entails.sepExists_right c.r (Entails.sepExists_right c.img (Entails.sepExists_right c.vi
          (Entails.sepExists_right c.hs (SepProp.pure_intro
            ⟨hrun, hinv.img, hinv.vok, hinv.grow, hV, hinv.hrel, hinv.w2, hinv.e2, hinv.c3, hinv.pads⟩)))))))) ?_
      have et : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e48 : s.regs.rsp.toBitVec + 40#64 - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [et, e48]
      refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
      refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (stack_join _ t.regs.r13.toBitVec
        t.regs.r12.toBitVec t.regs.rbp.toBitVec t.regs.rbx.toBitVec))) ?_
      simp only [BiCells, HCells, RoCells, boolW, stepsA, nstepsA, strlenA, strsA]
      rw [← h14, ← h15]
      rw [hbx, z32'] at hm
      xsep hm

end ConLecheX86.F2.Prove.F10.BiInit
