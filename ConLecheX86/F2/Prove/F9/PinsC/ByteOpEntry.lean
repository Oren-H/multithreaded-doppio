import ConLecheX86.F2.Prove.F9.PinsC.ByteOpTower

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of)
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.F1.Decl (DeclCells DeclRd)
open ConLecheX86.F2.Gen.HideBV
open ConLecheX86.F2.Prove.F9.PinsC.NatOpCertify (stack_layout)
open ConLecheX86.Prove.F9.PinsC.NatOpCertify (region_words wpS_ent nodeE_of_decodeE)

namespace ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertify
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC

variable [XHost]

section Regions

variable {A : ArmsIR} {F : Wk → EnvV → CInfoH → WM A.C.CS Unit} {T : Tables2} {k : Nat} (hk : XInfixAt code k)
  (hP : PinsCIR A T) (hB : ByteFacts) (hFL : NatOpCertify.FvLiftQ A)
  (hBA : (byteArrC T).Meets 0 (Kraken.Labels.label! "byte_arr_ok"))
  (x : AArgsR A (RecK × Nat)) (cv : CValH) (v : Handle) (N : Name)
  (L : List (Expr × Expr)) (hN : N = byteOpNames.getD x.a.2 .anonymous) (hL : L = byteOpEquations 0 N) (hh : ReducibilityHint)
  (hrec : x.a.1.r = .defnDecl cv v hh)
  (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (byteOpCR A F).args x t) (hacc : (byteOpCR A F).acc x t)
  (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)

set_option maxHeartbeats 4000000 in
include hk hP hB hFL hBA hN hrec hargs hacc hal in
/-- The prologue and the first test. -/
theorem r_entry : (cuts A F x cv v N L R ra t).Region ((byteOpCR A F).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hdi, hsi, ⟨hbxt, hbpt, h12t', h13t', h14t', h15t'⟩, hdf, hkept, hal'⟩ := hpre
  obtain ⟨h14t, h15t, ⟨hdi0, hk32, ⟨hkn, hshape, hrecat, hreclive⟩, hsi0, ho3, hnames⟩, hlo0, hneed⟩ := hargs
  obtain ⟨⟨hA, hdacc⟩, hsa⟩ := hacc
  change x.lo.toNat + 2048 ≤ t.regs.rsp.toBitVec.toNat at hneed
  have hrt' := s.regs.rsp.toBitVec.isLt
  have hroom : x.lo.toNat + 112 ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp]; lia
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14t']; exact h14t
  have h15B : s.regs.r15.toBitVec = x.B := by rw [h15t']; exact h15t
  have hdiS : s.regs.rdi.toBitVec = BitVec.ofNat 64 x.a.1.k := by rw [hdi]; exact hdi0
  have hsiS : s.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.2 := by rw [hsi]; exact hsi0
  have hstk112 : StackAt 112 s.regs.rsp.toBitVec := by rw [hsp]; exact hsa.guard (by lia)
  have hsw : X86WP.WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 112) 120 := hstk112.2
  have hsr : X86WP.RdOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 112) 120 := hstk112.1
  have hsa8 : StackArea x.lo (s.regs.rsp.toBitVec - 112#64) := by rw [hsp]; exact hsa.below (by lia)
  have hcall8 : s.regs.rsp.toBitVec - 104#64 - 8#64 = s.regs.rsp.toBitVec - 112#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hstk8 : StackAt 0 (s.regs.rsp.toBitVec - 104#64 - 8#64) := by
    rw [hcall8]; exact hsa8.guard (by have := hsa8.1; lia)
  have hr112 : (s.regs.rsp.toBitVec - 112#64).toNat = s.regs.rsp.toBitVec.toNat - 112 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hH : VHeldR A x.S x.B x.σ x.g := by
    have h := hmem
    simp only [byteOpCR, amCR, ACellsR, MachineData.noMem] at h
    exact vheld_ofR A h (by xent)
  obtain ⟨hs, F0, hV0, hpo, hra, hwf, hwk, -⟩ := slots_of hP hlo0 hH
  obtain ⟨cv', v', hh', hrec', hnm⟩ := hnames
  rw [hrec, DeclH.defnDecl.injEq] at hrec'
  obtain ⟨rfl, rfl, rfl⟩ := hrec'
  have hdN : (stOR A x.σ).decodeN cv.name = some N := by
    rw [hN, hnm]; exact (hwk _).trans (congrArg some (hB.wk _ ho3))
  have hmid : Mid A x cv N x.g := ⟨ho3, hN, hwf, hdN, A.grows_refl _ _, hlo0, rfl⟩
  have hba := tBA_of hP hBA
  have hrw : memRegion (s.regs.rsp.toBitVec - 104#64) 72 ⊢
      ∃∗ fw : List (BitVec 64), ⌜fw.length = 9⌝ ∗ ((s.regs.rsp.toBitVec - 104#64) ↦₆₄* fw) :=
    region_words (s.regs.rsp.toBitVec - 104#64) 9 (by lia)
  simp only [byteOpCR, amCR, ACellsR, MachineData.noMem]
  rw [← hsp, stack_layout x.lo s.regs.rsp.toBitVec hroom]
  refine wpS_ent (P' := (DeclCells x.S x.d ∗ A.V x.S x.B x.σ x.g) ∗
      ((∃∗ fw : List (BitVec 64), ⌜fw.length = 9⌝ ∗ ((s.regs.rsp.toBitVec - 104#64) ↦₆₄* fw)) ∗
        ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
          memRegion x.lo ((s.regs.rsp.toBitVec - 112#64).toNat - x.lo.toNat) ∗
          memRegion (s.regs.rsp.toBitVec - 112#64) 8 ∗
          memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗
          memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ R)))
    (entails_trans (Entails.of_eq (by ac_rfl)) (sepConj_mono_right (sepConj_mono_left hrw))) ?_
  refine ConLecheX86.Prove.F9.Decl.wpS_open1r (fun fw hfwl => ?_)
  have hdi32 : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) = BitVec.ofNat 64 x.a.1.k := by
    rw [hdiS]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  have hsi32 : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) = BitVec.ofNat 64 x.a.2 := by
    rw [hsiS]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  have h12S : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)) =
      BitVec.ofNat 32 x.a.2 := by
    rw [hsi32]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  xrunH hk
  ·
    rename_i hz
    have ho2 : x.a.2 = 2 := by
      have h := congrArg BitVec.toNat hz
      rw [hsiS] at h
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
      lia
    xcut (.ofnat x.g fw)
    · exact ⟨⟨by show s.regs.rsp.toBitVec - 104#64 + 104#64 = _; rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), h14t', h15t',
        by first | rfl | exact hdf | assumption, hkept⟩, hdi32, hsi32, hmid, hfwl, ho2⟩
    · xnorm_at hm
      rw [hbxt, hbpt, h12t', h13t'] at hm
      simp only [ACellsR]
      xsep hm
  ·
    rename_i hnz
    have ho2 : x.a.2 ≠ 2 := by
      intro h
      apply beq_eq_false_iff_ne.1 hnz
      rw [hsiS, h]
      rfl
    xcallHe hba with (⟨x.S, x.B, x.d, x.σ, x.g, x.lo, ()⟩ : AArgsR A Unit) (frame := Fr)
    case hd => decide
    case hmem =>
      simp only [tBA, envTC, amCR, ACellsR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
      xnormt
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 104#64).toNat % 16 = 0
      have := hal'; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      simp only [tBA, envTC, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨h14S, h15B, trivial, hlo0, ?_⟩
      show x.lo.toNat + 1024 ≤ (s.regs.rsp.toBitVec - 104#64 - 8#64).toNat
      rw [hcall8, hr112, hsp]; lia
    case hacc =>
      simp only [tBA, envTC, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨⟨hA, hdacc⟩, by rw [← hcall8] at hsa8; exact hsa8⟩
    case hstk => simp only [Reg64s.get64]; exact hstk8
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14t' h15t' hkept, by xdrop hm'⟩))
    case hret =>
    intro s2 _
    simp only [tBA, envTC, amCR, ACellsR]
    refine wpS_open2 (fun b1 p hp => ?_)
    obtain ⟨σ2, g2⟩ := p
    obtain ⟨hm2, hr1, hg2⟩ := hp
    obtain ⟨env1, hdec1, hb1, hσ⟩ := envTM_ok hm2
    clear hm2
    dsimp only at hσ hdec1 hb1 hr1 hg2 ⊢
    subst hσ
    xrunH hk
    · xend
      exact Or.inr ⟨giveUpAt_of GiveUp.decline h14t' h15t' (by first | rfl | exact hdf | assumption) hkept,
        by xdrop hm⟩
    ·
      rename_i hz1 _ hz
      have e1 := hmid.test (φ := byteArraySupported) hdec1 hb1
        (hr1.mp (by simp only [afterCall]; exact beq_eq_false_iff_ne.mp hz1))
      have ho0 : x.a.2 = 0 := by
        have h := congrArg BitVec.toNat hz
        rw [hsiS] at h
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
        lia
      xcut (.stored g2 fw)
      · refine ⟨⟨by show s.regs.rsp.toBitVec - 104#64 + 104#64 = _; rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), h14t', h15t',
          by first | rfl | exact hdf | assumption, hkept⟩, hdi32, hsi32, hmid.step hFL hg2, hfwl, ?_⟩
        refine e1.mono (fun env h => ?_)
        rw [hN, ho0]
        exact envOk_size h
      · xnorm_at hm
        rw [hbxt, hbpt, h12t', h13t'] at hm
        simp only [ACellsR]
        xsep hm
    ·
      rename_i hz1 _ hz
      have e1 := hmid.test (φ := byteArraySupported) hdec1 hb1
        (hr1.mp (by simp only [afterCall]; exact beq_eq_false_iff_ne.mp hz1))
      have ho0 : x.a.2 ≠ 0 := by
        intro h
        apply beq_eq_false_iff_ne.1 hz
        rw [hsiS, h]
        rfl
      have ho1 : x.a.2 = 1 := by lia
      xcut (.tower g2 fw)
      · refine ⟨⟨by show s.regs.rsp.toBitVec - 104#64 + 104#64 = _; rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), h14t', h15t',
          by first | rfl | exact hdf | assumption, hkept⟩, hdi32, hsi32, hmid.step hFL hg2, hfwl, ho0, ?_⟩
        refine e1.mono (fun env h => ?_)
        simp only [preTower, ho1, ite_true, h]
      · xnorm_at hm
        rw [hbxt, hbpt, h12t', h13t'] at hm
        simp only [ACellsR]
        xsep hm

end Regions

end ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertify
