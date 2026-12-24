import ConLecheX86.F2.Prove.F9.PinsC.ReducePinApp
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.ReducePinCutsR

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F9.Pin
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd RecAt LpsAt CVAt)
namespace ConLecheX86.F2.Prove.F9.PinsC.ReducePin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.ReducePin
variable [XHost]
section Regions
variable {A : ArmsIR} {k : Nat} (hk : XInfixAt code k) {T : Tables2} (H : RPHR A T)
  (x : AArgsR A RecK) (R : SepProp) (ra : Int64) (t : MachineData)
include hk H
set_option maxHeartbeats 4000000 in
/-- **`app`, Bool**: `st_mk_app(value, BI_CERTVAR_BOOL)`, then `id`. -/
theorem kr_app_bool_pfR : ∀ (q : KG T) (cN : CInfoH) (σ1 : DS A.C) (g1 : A.G) (x1 : QX T) (F1 : SepProp),
    q.b = false → (kcutsR A x R ra t).Region (KPostR x R ra t) (.app q cN σ1 g1 x1 F1) := by
  intro q cN σ1 g1 x1 F1 hb
  rcases q with ⟨b, cvF2, v, x0, F0⟩
  simp only at hb
  subst hb
  xenter hk
  obtain ⟨⟨hrsp, hbp, h14', h15', hdf, hkept, hrbx, h12, h13, hv32, hKC⟩, hSp, hChk, hTG, hDq, hGr, hLo1, hfv1,
    hSp1, hdi, hsi⟩ := hpre
  have hKC' := hKC
  obtain ⟨h14t, h15t, hk32, hrec, hr, hname, hlo, hneed, ⟨hA, hdacc⟩, hsa, hal⟩ := hKC'
  have hSp1' := hSp1
  obtain ⟨hS1, hB1, hst1, hV1, hlo1, hrep1, hqacc1, hclose1, hmake1, -⟩ := hSp1'
  dsimp only at h12 h13 hv32 hr hname hdi hsi
  simp only [calleeNeed] at hneed
  have h14 : s.regs.r14.toBitVec = x.S := by rw [h14']; exact h14t
  have h15 : s.regs.r15.toBitVec = x.B := by rw [h15']; exact h15t
  have hsp24 : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by
    rw [hrsp]; have := hsa.1; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hdv : (x1.st.decodeE v).isSome := by
    have h0 := H.hR.valE x.d x.σ x.a.k cvF2 v (by rw [← hr]; exact hrec)
    rw [hst1]; exact ConLecheX86.Link.isSome_decodeE_ext (H.hR.ext _ _ _ _ hGr) h0
  have hdc : (x1.st.decodeE (hslot x1.hs (sCv false))).isSome := by
    rw [show sCv false = 93 from rfl, dec_BI_CERTVAR_BOOL hrep1.pins hrep1.closed]; rfl
  have h12' : s.regs.r12.toBitVec = 0#64 := by simpa using h12
  have hhl : x1.hs.length = 4096 := hrep1.pins.1
  obtain ⟨hqs, hqt, hqe, hqh, hqw⟩ := hqacc1
  have hr8564 : RdOK (s.regs.r14.toBitVec + 8564#64) 4 := by
    have := hqh.sub (4 * 93) 4 (by rw [hhl]; lia)
    rw [h14, ← hS1]; rwa [BitVec.add_assoc] at this
  simp only [KMemR, KStackR, DeclCells, QCells, ConLecheX86.Prove.F9.PinsB.HCells]
  rw [stack_split x.lo s.regs.rsp.toBitVec 8 (by lia), hS1, hB1, ← h14, ← h15]
  xrun hk
  xcallHe H.hM with (⟨x1.st, x1.img, v, hslot x1.hs (sCv false)⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := Fr)
  case hd => decide
  case hmem =>
    simp only [MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero]
    xent
  case hal => ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    dsimp only [MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hrep1.img, hdv, hdc, ?_, ?_⟩
    ·
      have hv' : @LT.lt Nat instLTNat v (2 ^ 32) := hv32
      rw [hdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hv' (Nat.pow_le_pow_right (by decide) (by decide)))]
    · rw [hsi, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (x1.hs.getD (sCv false) 0#32).isLt; lia)]
      rfl
  case hacc =>
    show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x1.img
    have h := hqs
    rw [hB1, hS1, ← h14, ← h15] at h
    exact h
  case hstk =>
    simp only [Reg64s.get64]
    have hb := hsa.below (n := 32) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hb
    exact hb.guard (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  case hend =>
    intro ra' a' s'' hends hm'
    refine X86WP.Runs.done (Or.inl (Or.inr ⟨giveUpAt_of (by rw [hends.1]; exact GiveUp.exhausted)
      (hends.2.2.1.trans h14') (hends.2.2.2.1.trans h15') hends.2.2.2.2.1
      (ConLecheX86.Prove.Exit.kept_trans hkept hends.2.2.2.2.2), ?_⟩))
    have h := hm'
    iterate 16 (try replace h := rpa_any_absorb h)
    exact h
  case hret =>
  intro s1 _
  refine rpa_wpS_open2 (fun st3 img3 hφ => ?_)
  obtain ⟨hmk3, hok3, hg3⟩ := hφ
  dsimp only [callEntry, X86WP.afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hmk3 ⊢
  rw [memRegion_zero, SepProp.emp_sepConj]
  have htab := H.hT.app hmk3 hrep1.img hok3 hg3 hrep1.tab
  obtain ⟨hq2, hms2⟩ := H.hQM x1 _ _ _ st3 img3 hrep1 hmk3 hok3 hg3 htab
  xrun hk
  ·
    exfalso
    rename_i hz
    rw [h12'] at hz
    exact absurd hz (by decide)
  ·
    xcut (KCutR.id (A := A) ⟨false, cvF2, v, x0, F0⟩ cN σ1 g1 x1 F1 { x1 with st := st3, img := img3 }
      s1.regs.rax.toBitVec.toNat)
    · exact ⟨⟨hrsp, hbp, h14', h15', rfl, hkept, hrbx, h12, h13, hv32, hKC⟩, hSp, hChk, hTG, hDq, hGr, hLo1, hfv1,
        hSp1, hms2, hq2, hmk3, rfl, rfl⟩
    · simp only [KMemR, KStackR, DeclCells, QCells, ConLecheX86.Prove.F9.PinsB.HCells]
      rw [stack_split x.lo s.regs.rsp.toBitVec 8 (by lia), hS1, hB1, ← h14, ← h15]
      xsep hm
set_option maxHeartbeats 4000000 in
/-- **`app`, Nat**: `st_mk_app(value, BI_CERTVAR_NAT)`, then `id`. -/
theorem kr_app_nat_pfR : ∀ (q : KG T) (cN : CInfoH) (σ1 : DS A.C) (g1 : A.G) (x1 : QX T) (F1 : SepProp),
    q.b = true → (kcutsR A x R ra t).Region (KPostR x R ra t) (.app q cN σ1 g1 x1 F1) := by
  intro q cN σ1 g1 x1 F1 hb
  rcases q with ⟨b, cvF2, v, x0, F0⟩
  simp only at hb
  subst hb
  xenter hk
  obtain ⟨⟨hrsp, hbp, h14', h15', hdf, hkept, hrbx, h12, h13, hv32, hKC⟩, hSp, hChk, hTG, hDq, hGr, hLo1, hfv1,
    hSp1, hdi, hsi⟩ := hpre
  have hKC' := hKC
  obtain ⟨h14t, h15t, hk32, hrec, hr, hname, hlo, hneed, ⟨hA, hdacc⟩, hsa, hal⟩ := hKC'
  have hSp1' := hSp1
  obtain ⟨hS1, hB1, hst1, hV1, hlo1, hrep1, hqacc1, hclose1, hmake1, -⟩ := hSp1'
  dsimp only at h12 h13 hv32 hr hname hdi hsi
  simp only [calleeNeed] at hneed
  have h14 : s.regs.r14.toBitVec = x.S := by rw [h14']; exact h14t
  have h15 : s.regs.r15.toBitVec = x.B := by rw [h15']; exact h15t
  have hsp24 : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by
    rw [hrsp]; have := hsa.1; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hdv : (x1.st.decodeE v).isSome := by
    have h0 := H.hR.valE x.d x.σ x.a.k cvF2 v (by rw [← hr]; exact hrec)
    rw [hst1]; exact ConLecheX86.Link.isSome_decodeE_ext (H.hR.ext _ _ _ _ hGr) h0
  have hdc : (x1.st.decodeE (hslot x1.hs (sCv true))).isSome := by
    rw [show sCv true = 92 from rfl, dec_BI_CERTVAR_NAT hrep1.pins hrep1.closed]; rfl
  have h12' : s.regs.r12.toBitVec = 1#64 := by simpa using h12
  have hhl : x1.hs.length = 4096 := hrep1.pins.1
  obtain ⟨hqs, hqt, hqe, hqh, hqw⟩ := hqacc1
  have hr8560 : RdOK (s.regs.r14.toBitVec + 8560#64) 4 := by
    have := hqh.sub (4 * 92) 4 (by rw [hhl]; lia)
    rw [h14, ← hS1]; rwa [BitVec.add_assoc] at this
  simp only [KMemR, KStackR, DeclCells, QCells, ConLecheX86.Prove.F9.PinsB.HCells]
  rw [stack_split x.lo s.regs.rsp.toBitVec 8 (by lia), hS1, hB1, ← h14, ← h15]
  xrun hk
  xcallHe H.hM with (⟨x1.st, x1.img, v, hslot x1.hs (sCv true)⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := Fr)
  case hd => decide
  case hmem =>
    simp only [MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero]
    xent
  case hal => ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    dsimp only [MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hrep1.img, hdv, hdc, ?_, ?_⟩
    ·
      have hv' : @LT.lt Nat instLTNat v (2 ^ 32) := hv32
      rw [hdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hv' (Nat.pow_le_pow_right (by decide) (by decide)))]
    · rw [hsi, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (x1.hs.getD (sCv true) 0#32).isLt; lia)]
      rfl
  case hacc =>
    show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x1.img
    have h := hqs
    rw [hB1, hS1, ← h14, ← h15] at h
    exact h
  case hstk =>
    simp only [Reg64s.get64]
    have hb := hsa.below (n := 32) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hb
    exact hb.guard (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  case hend =>
    intro ra' a' s'' hends hm'
    refine X86WP.Runs.done (Or.inl (Or.inr ⟨giveUpAt_of (by rw [hends.1]; exact GiveUp.exhausted)
      (hends.2.2.1.trans h14') (hends.2.2.2.1.trans h15') hends.2.2.2.2.1
      (ConLecheX86.Prove.Exit.kept_trans hkept hends.2.2.2.2.2), ?_⟩))
    have h := hm'
    iterate 16 (try replace h := rpa_any_absorb h)
    exact h
  case hret =>
  intro s1 _
  refine rpa_wpS_open2 (fun st3 img3 hφ => ?_)
  obtain ⟨hmk3, hok3, hg3⟩ := hφ
  dsimp only [callEntry, X86WP.afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hmk3 ⊢
  rw [memRegion_zero, SepProp.emp_sepConj]
  have htab := H.hT.app hmk3 hrep1.img hok3 hg3 hrep1.tab
  obtain ⟨hq2, hms2⟩ := H.hQM x1 _ _ _ st3 img3 hrep1 hmk3 hok3 hg3 htab
  xrun hk
  ·
    xcut (KCutR.id (A := A) ⟨true, cvF2, v, x0, F0⟩ cN σ1 g1 x1 F1 { x1 with st := st3, img := img3 }
      s1.regs.rax.toBitVec.toNat)
    · exact ⟨⟨hrsp, hbp, h14', h15', rfl, hkept, hrbx, h12, h13, hv32, hKC⟩, hSp, hChk, hTG, hDq, hGr, hLo1, hfv1,
        hSp1, hms2, hq2, hmk3, rfl, rfl⟩
    · simp only [KMemR, KStackR, DeclCells, QCells, ConLecheX86.Prove.F9.PinsB.HCells]
      rw [stack_split x.lo s.regs.rsp.toBitVec 8 (by lia), hS1, hB1, ← h14, ← h15]
      xsep hm
  ·
    exfalso
    rename_i hz
    rw [h12'] at hz
    exact absurd hz (by decide)
end Regions
end ConLecheX86.F2.Prove.F9.PinsC.ReducePin
