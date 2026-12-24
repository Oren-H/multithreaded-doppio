import ConLecheX86.F2.Prove.F9.PinsC.ByteOpCuts
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Heap.Words
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.Hand.F2.Prove.F9.ArmsBase2R

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of)
open ConLecheX86.Prove.F1.Decl (DeclCells DeclRd)
open ConLecheX86.F2.Gen.HideBV
open ConLecheX86.F2.Prove.F9.PinsC.NatOpCertify (FvLiftQ)

namespace ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertify
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.NatOpCertify

variable [XHost]

section Regions

variable {A : ArmsIR} {F : Wk → EnvV → CInfoH → WM A.C.CS Unit} {T : Tables2} {k : Nat} (hk : XInfixAt code k)
  (hK : ∀ wk V ci, F wk V ci = ByteOps.byteOpArmHF2 A.C V ci ci.cv.name)
  (hP : PinsCIR A T) (hB : ByteFacts) (hL : CoreLaws A.C) (hFL : ConLecheX86.F2.Prove.F9.PinsC.NatOpCertify.FvLiftQ A)
  (hS : (substConst0C T).Meets 0 (Kraken.Labels.label! "subst_const0"))
  (hD : (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq"))
  (x : AArgsR A (RecK × Nat)) (cv : CValH) (v : Handle) (N : Name)
  (L : List (Expr × Expr)) (hLd : L = byteOpEquations 0 N) (hh : ReducibilityHint)
  (hrec : x.a.1.r = .defnDecl cv v hh)
  (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (byteOpCR A F).args x t) (hacc : (byteOpCR A F).acc x t)
  (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)

include hk hK hL hFL hD hLd hrec hargs hacc hal in
/-- The certification loop, the epilogue and the return. -/
theorem r_cert (σ1 σ : DS A.C) (g : A.G) (ps : List (Handle × Handle)) (e : Nat)
    (fw : List (BitVec 64)) :
    (cuts A F x cv v N L R ra t).Region ((byteOpCR A F).Outcome 0 x R ra t) (.cert σ1 σ g ps e fw) := by
  xenter hk
  obtain ⟨⟨hsp, h14, h15, hdf, hkept, hbx, h12⟩, hkp, hbp, h13, hle, h7, hsub, hcert, hlive, hfw⟩ := hpre
  obtain ⟨h14t, h15t, -, hlo0, hneed⟩ := hargs
  obtain ⟨⟨hA, hdacc⟩, hsa⟩ := hacc
  change x.lo.toNat + 2048 ≤ t.regs.rsp.toBitVec.toNat at hneed
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have h15B : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  have hrt := t.regs.rsp.toBitVec.isLt
  have hrsp8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 112 := by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hroom : x.lo.toNat + 112 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hsa8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by rw [hrsp8]; exact hsa.below hroom
  have hstk8 : StackAt 0 (s.regs.rsp.toBitVec - 8#64) := hsa8.guard (by have := hsa8.1; lia)
  have hsr : X86WP.RdOK s.regs.rsp.toBitVec 112 := by
    have h := (hsa.guard (slack := 112) hroom).1
    refine h.within ?_
    rw [show s.regs.rsp.toBitVec - (t.regs.rsp.toBitVec - BitVec.ofNat 64 112) = 8#64 by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    decide
  have hfl := hfw.1
  have he9 : e < 2 ^ 32 := by lia
  have hbpn : s.regs.rbp.toBitVec.toNat = e := by rw [hbp, BitVec.toNat_ofNat]; lia
  xrunH hk
  ·
    rename_i hlt
    have hlt' : e < ps.length := by
      rw [h13, hbp] at hlt
      simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat, decide_eq_true_eq] at hlt
      lia
    have hidx : BitVec.toNat (s.regs.rbp.toBitVec * 8#64) / 8 = s.regs.rbp.toBitVec.toNat := by
      rw [BitVec.toNat_mul, hbpn]; simp only [BitVec.toNat_ofNat]; lia
    obtain ⟨hfa, hfb⟩ := hfw.2 e hlt'
    have hla := (hlive _ (ConLecheX86.Prove.F9.PinsC.NatOpCertify.getD_mem hlt')).1
    have hlb := (hlive _ (ConLecheX86.Prove.F9.PinsC.NatOpCertify.getD_mem hlt')).2
    xcallHe hD with (⟨x.S, x.B, x.d, σ, g, x.lo, ⟨3, (ps.getD e (0, 0)).1, (ps.getD e (0, 0)).2⟩⟩ :
      AArgsR A DArgs) (frame := Fr)
    case hd => decide
    case hmem =>
      simp only [defeqDCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
      xnormt
      xent
    case hal =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0
      have := hal; rw [← hsp] at this; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      simp only [defeqDCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨h14S, h15B, ⟨?_, ?_, rfl, hla, hlb⟩, hkp.lo, by rw [Nat.add_zero]; exact hsa8.1⟩
      · rw [hidx, lo_half, hbpn]; exact hfa
      · rw [hi_half, hbpn]; exact hfb
    case hacc =>
      simp only [defeqDCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨⟨hA, hdacc⟩, hsa8⟩
    case hstk => simp only [Reg64s.get64]; exact hstk8
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 hkept, by xdrop hm'⟩))
    case hret =>
    intro s2 _
    simp only [defeqDCR, amCR]
    refine wpS_open2 (fun bv p hp => ?_)
    obtain ⟨hm1, hres1, hg1⟩ := hp
    xrunH hk
    ·
      xend
      exact Or.inr ⟨giveUpAt_of GiveUp.decline h14 h15 rfl hkept, by xdrop hm⟩
    ·
      rename_i _ hnz
      have hb : bv = true := by
        apply hres1.mp
        simp only [afterCall]
        exact beq_eq_false_iff_ne.mp hnz
      obtain ⟨hd1, hp1⟩ := ConLecheX86.F2.Prove.F9.Arms.liftC_ok hm1
      have hd2 : A.C.defeq (fvxR A x) 3 (ps.getD e (0, 0)).1 (ps.getD e (0, 0)).2 σ.core = .ok (true, p.1.core) := by
        rw [← hb, ← hkp.fv]; exact hd1
      have hg1' : A.Grows σ g { σ with core := p.1.core } p.2 := by
        have h := hg1; rw [hp1] at h; exact h
      have hfv1 := hFL σ g p.1.core p.2 hg1'
      xcut (.cert σ1 p.1 p.2 ps (e + 1) fw)
      · refine ⟨⟨hsp, h14, h15, rfl, hkept, hbx, h12⟩, ⟨hkp.o3, hkp.nN, hkp.wf, hkp.dN, hkp.envs, hkp.lps, hkp.ty, core_trans hkp.core hp1,
          A.grows_trans hkp.grows hg1, A.lo_grows _ _ _ _ _ hg1 hkp.lo, ?_⟩, ?_, h13, by lia, h7, hsub,
          certInvD_step hcert hlt' hd2,
          fun q hq => ⟨⟨A.live_grows hg1 (hlive q hq).1.1, A.dec_grows hg1 (hlive q hq).1.2⟩,
            ⟨A.live_grows hg1 (hlive q hq).2.1, A.dec_grows hg1 (hlive q hq).2.2⟩⟩, hfw⟩
        · rw [hp1, hfv1, hkp.fv]
        · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec + 1#32) = _
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, hbpn]
          lia
      · xnorm_at hm
        xsep hm
      · lia
  ·
    rename_i hge
    have hge' : ps.length ≤ e := by
      rw [h13, hbp] at hge
      simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hge
      lia
    xend
    have hc := certInvD_stop hcert hge'
    obtain ⟨env, hdec, hT⟩ := hkp.envs
    have hrun := byteOpArmH_run (hh := hh) hL hkp.wf hkp.dN hdec hT hkp.lps hkp.ty (hLd ▸ hsub) hc
    unfold byteOpCR
    refine amC_retR A (v := ()) (σ' := σ) (g' := g) ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ?_ trivial
      hkp.grows ?_
    · show s.regs.rsp.toBitVec + 112#64 = _
      rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · unfold byteOpMR
      simp only [hrec, defnCI]
      rw [hK]
      unfold liftC
      rw [show (CInfoH.defnInfo cv v hh).cv.name = cv.name from rfl, hrun]
      exact congrArg (fun c => (Except.ok ((), c) : Except Exit (Unit × DS A.C))) hkp.core.symm
    · rw [ConLecheX86.F2.Prove.F9.PinsC.NatOpCertify.stack_layout x.lo t.regs.rsp.toBitVec hroom, ← hsp]
      have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (words_region _ fw (by lia)))))))) hm
      rw [hfl] at hm'
      xnormt
      xsep hm'

end Regions

end ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertify
