import ConLecheX86.F2.FlushCone.Cap16.TopCrecList
import ConLecheX86.F2.FlushCone.Cap16.TopCrecCells
import ConLecheX86.F2.FlushCone.Cap16.TopCrecCallL
import ConLecheX86.F2.FlushCone.Cap16.PromoteAxiomDone
import ConLecheX86.F2.FlushCone.Cap16.TopIndZ
import ConLecheX86.F2.FlushCone.Cap16.TopIndStep
import ConLecheX86.F2.FlushCone.Cap16.TopCrecHdr
import ConLecheX86.F2.FlushCone.Cap16.TopListRen
import ConLecheX86.F2.FlushCone.Cap16.TopEnvFrame
import ConLecheX86.F2.FlushCone.Cap16.PartTopValue
import ConLecheX86.F2.FlushCone.Cap16.TopValueInv
import ConLecheX86.F2.FlushCone.Cap16.PromoteArea
import ConLecheX86.F2.FlushCone.Cap16.PromoteCode2
import ConLecheX86.F2.FlushCone.Cap16.PartPromoteGo2
import ConLecheX86.F2.FlushCone.Cap16.PromoteTopInv
import ConLecheX86.F2.FlushCone.Cap16.PromoteTopTable
import ConLecheX86.F2.FlushCone.Cap16.PromoteZero
import ConLecheX86.F2.FlushCone.Cap16.TopCanon
import ConLecheX86.F2.FlushCone.Cap16.TopIndPhase
import ConLecheX86.F2.Flush.TiledS2Flush
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.FlushCone.Cap16.PartTopCrec

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom EnvAcc CRecOK crecSize kindOf KindAt u32At ListAt listWords)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.F2.Prove.Cap16.TopCrec
open_if_ns ConLecheX86.Prove.Cap16.TopCrec
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16

open ConLecheX86.Prove.Cap16.Top (code Cut mapCv frame Saved)
open ConLecheX86.Prove.Cap16.EnvFrame
open ConLecheX86.F2.Prove.Cap16.Top
open ConLecheX86.F2.Flush.Promote
open_if_ns ConLecheX86.F2.Prove.Cap16 ConLecheX86.F2.Prove.Cap16.Top ConLecheX86.F2.Prove.Cap16.EnvFrame
open_if_ns ConLecheX86.Prove.Cap16.TopValue
open_if_ns ConLecheX86.F2.Prove.Cap16.TopValue

variable [XHost]

/-- **The region of `cap_promote__crec`**, for every table family `V` with the seven callees, the zero paths
and `hP`, and every placement of the text. -/
theorem crec_region {V : Tables2} (hC : Callees V) (hZ0 : ConLecheX86.F2.Prove.Cap16.Zero74.Callees0 V)
    (hP : ∀ {st : Store} {img : StoreImg2} {vi : V.Img}, V.ok st img vi → PayloadOK2 st img.us)
    {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote k) : CrecRegion V := by
  intro x hsrc R ra t
  xenter hk
  have hpre' : Regs x t s := hpre
  obtain ⟨h14, h15, hsp, hdf, hal, hkept, hargs, hacc⟩ := hpre'
  obtain ⟨hAR, hBR, hZ, hEB, -, hok0, hvok0, hlr0, hfit⟩ := id hargs
  obtain ⟨hsa0, hva0, hea0, hSA0⟩ := id hacc
  have hSA : StackArea x.lo t.regs.rsp.toBitVec := hSA0
  have hT : x.lo.toNat + 160 ≤ t.regs.rsp.toBitVec.toNat := hfit.2
  have hsa : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img := hsa0
  have hea : EnvAcc x.e := hea0
  refine wpS_body (fun gh ⟨hinv, hscan, _, hvacc⟩ => ?_)
  have h14v : s.regs.r14.toBitVec = t.regs.r14.toBitVec := by rw [h14]
  have hrdT : RdOK (s.regs.r14.toBitVec + 1256#64) 8 := by
    rw [h14v]
    refine RdOK.within_wr hsa.1 ?_
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
    simp only [BitVec.toNat_ofNat]
    omega
  refine wpS_conseq (M' := SepProp.Satisfies
    (((s.regs.r14.toBitVec + 1256#64) ↦₆₄ (gh.e.eb + BitVec.ofNat 64 (8 * gh.e.et))) ∗ HoleT x R ra t gh))
    (fun m hm => ?_) ?_
  · rw [frontT, ← h14v] at hm; exact hm
  xrun hk
  case ht =>
    rename_i hge
    have hi : gh.i = x.e.et := by
      have hf := hEB.env_fits
      have hle := hinv.scan_hi
      have hlt := x.e.eb.isLt
      rw [hscan, hinv.geom.1, hinv.et] at hge
      simp only [BitVec.ult_eq_decide, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_add,
        BitVec.toNat_ofNat] at hge
      rw [Nat.mod_eq_of_lt (show 8 * x.e.et < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 8 * gh.i < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show x.e.eb.toNat + 8 * x.e.et < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show x.e.eb.toNat + 8 * gh.i < 2 ^ 64 by omega)] at hge
      omega
    xcut Cut.done
    · exact ⟨by xnormt; exact h14, by xnormt; exact h15, by xnormt; exact hsp, by xnormt; exact hdf, hal, hkept,
        hargs, hacc⟩
    · refine sat_close_body gh ⟨hinv, ?_, hi, hvacc⟩ ?_
      · show _ = _
        xnormt
        exact hscan
      · rw [frontT, ← h14v]; exact hm
    · show _ < _
      simp only [ConLecheX86.F2.Prove.Cap16.Top.Cut.meas, bytesLeft]
      omega
  rename_i hlt0
  have hlt : gh.i < x.e.et := by
    have hf := hEB.env_fits
    have hle := hinv.scan_hi
    have hlt := x.e.eb.isLt
    rw [hscan, hinv.geom.1, hinv.et] at hlt0
    simp only [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat] at hlt0
    rw [Nat.mod_eq_of_lt (show 8 * x.e.et < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 8 * gh.i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show x.e.eb.toNat + 8 * x.e.et < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show x.e.eb.toNat + 8 * gh.i < 2 ^ 64 by omega)] at hlt0
    omega
  obtain ⟨k0, ho⟩ := hinv.boundary hlt
  have hk0 : k0 < x.fe.base.consts.size := by
    rw [← hEB.rep.off_len]; exact (List.getElem?_eq_some_iff.mp ho).1
  obtain ⟨c, hc⟩ : ∃ c, x.fe.base.consts[k0]? = some c := ⟨_, Array.getElem?_eq_getElem hk0⟩
  have hgo : gh.e.off[k0]? = some gh.i := by rw [hinv.off]; exact ho
  have hrow : gh.V.consts[k0]? = some c := by rw [hinv.view_cur k0 gh.i ho rfl, hc]; rfl
  have hcrec := hinv.rep.crec k0 _ gh.i hrow hgo
  have h6 : gh.i + 6 ≤ gh.e.et := hcrec.1
  have hetl : gh.e.et ≤ gh.e.ews.length := hinv.rep.et_le
  have hj2 : 2 * gh.i + 2 ≤ 2 * gh.e.ews.length := by omega
  have hEA : EnvAcc gh.e := hea.of_geom hinv.geom
  have hrd0 : RdOK s.regs.r12.toBitVec 4 := by
    rw [hscan]; refine RdOK.within_wr hEA.1 ?_
    rw [BitVec.add_comm gh.e.eb, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    have := Nat.mod_le (8 * gh.i) (2 ^ 64); omega
  have hrd0b : RdOK s.regs.r12.toBitVec 1 := by
    rw [hscan]; refine RdOK.within_wr hEA.1 ?_
    rw [BitVec.add_comm gh.e.eb, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    have := Nat.mod_le (8 * gh.i) (2 ^ 64); omega
  have hrd1 : RdOK (s.regs.r12.toBitVec + 4#64) 4 := by
    rw [hscan]; refine RdOK.within_wr hEA.1 ?_
    rw [BitVec.add_assoc, BitVec.add_comm gh.e.eb, BitVec.add_sub_cancel, BitVec.ofNat_add_ofNat,
      BitVec.toNat_ofNat]
    have := Nat.mod_le (8 * gh.i + 4) (2 ^ 64); omega
  refine wpS_conseq (M' := SepProp.Satisfies
    (((s.regs.r14.toBitVec + 1256#64) ↦₆₄ (gh.e.eb + BitVec.ofNat 64 (8 * gh.e.et))) ∗
      (s.regs.r12.toBitVec ↦₃₂ (halves gh.e.ews).getD (2 * gh.i) 0) ∗
      ((s.regs.r12.toBitVec + 4#64) ↦₃₂ (halves gh.e.ews).getD (2 * gh.i + 1) 0) ∗ Hole0 x R ra t gh))
    (fun m hm => ?_) ?_
  · rw [h14v, ← frontT, front0 _ _ _ _ _ hj2, ← hscan, ← h14v] at hm; exact hm
  xrun hk
  have hlim : gh.img.limit = x.pl := hinv.img_limit
  have h40 := rsp40 t.regs.rsp.toBitVec (by omega)
  have hSA40 : StackArea x.lo (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame) :=
    hSA.below (by simp only [frame]; omega)
  have hSA48 : StackArea x.lo (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64) :=
    hSA40.below (n := 8) (by rw [h40]; omega)
  have h48 := rsp48 t.regs.rsp.toBitVec (by omega)
  have hscr : ∀ (img : StoreImg2), img.limit = x.pl → ScratchAcc t.regs.r15.toBitVec img.limit (scrW x) := by
    intro img hl
    unfold ScratchAcc; rw [hl]
    by_cases hpl : x.pl ≤ x.img.us.length
    · refine hsa.2.1.within ?_
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      have := Nat.mod_le (8 * x.pl) (2 ^ 64)
      simp only [scrW, List.length_drop]; omega
    · have e : (scrW x).length = 0 := by simp only [scrW, List.length_drop]; omega
      rw [e]; exact RdOK.zero _
  have hzone : ∀ (img : StoreImg2), Grow2 (zoneImg x) img →
      StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img := by
    intro img hg
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hsa
    have hz : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec (zoneImg x) :=
      ⟨a1, a2.within (by simp only [zoneImg, BitVec.sub_self, BitVec.toNat_zero, List.length_take]; omega),
        a3, a4, a5, ConLecheX86.Prove.Store.wr_less a6.1 (by simp only [zoneImg, List.length_take]; omega), a6.2⟩
    exact hz.of_geom hg.len hg.tabs hg.keep
  have hwfO : ∀ d, d < 6 → WrOK (gh.e.eb + BitVec.ofNat 64 (8 * gh.i) + BitVec.ofNat 64 (4 * d)) 4 := by
    intro d hd
    refine WrOK.within hEA.1 ?_
    rw [BitVec.add_assoc, BitVec.add_comm gh.e.eb, BitVec.add_sub_cancel, BitVec.ofNat_add_ofNat,
      BitVec.toNat_ofNat]
    have := Nat.mod_le (8 * gh.i + 4 * d) (2 ^ 64); omega
  have hj1 : loJ gh.i 1 < 2 * gh.e.ews.length := by unfold loJ; omega
  have ha1 : gh.e.eb + BitVec.ofNat 64 (4 * loJ gh.i 1) =
      gh.e.eb + BitVec.ofNat 64 (8 * gh.i) + BitVec.ofNat 64 8 := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; unfold loJ; omega
  have hlow1 : (hdrW gh 1).toNat < x.sb := by
    rw [name_word hinv hc ho rfl]; exact hEB.name_low k0 c hc
  xcallHe hC.field with (faO x gh 8 (hdrW gh 1)) (frame := F)
  case F => exact FrO x R ra t gh (loJ gh.i 1)
  case hd => omega
  case hmem =>
    simp only [fieldC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    xnormt
    rw [hsp, h14, h15]
    refine SepProp.entails_trans (X86WP.Heap.Entails.of_eq ?_)
      (call_memO x R ra t gh 8 (loJ gh.i 1) hj1 ha1 hlim (by omega))
    rw [hscan]; exact (front0 _ _ _ _ _ hj2).symm
  case hal =>
    xnormt
    rw [hsp, h40]; omega
  case hdf => xnormt; exact hdf
  case hargs =>
    simp only [fieldC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xnormt
    refine ⟨by rw [hscan]; rfl, by simp [faO], hinv.imgok, hinv.vok, hinv.wf2, ⟨hBR.sb_lt, hsrc⟩, hinv.litres,
      hinv.scratch, hinv.src_agree, ?_, fun hge => absurd hge (Nat.not_le.mpr hlow1), ⟨hfit.1, ?_⟩, hinv.pads⟩
    · show gh.img.limit ≤ x.sb
      rw [hlim]; exact hZ.below_scratch
    show x.lo.toNat + needField ≤ _
    rw [hsp, h48, h40]
    simp only [needField, needGo]; omega
  case hacc =>
    simp only [fieldC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xnormt
    rw [hsp, h14, h15]
    exact ⟨hzone _ hinv.grow, hvacc, by simpa [faO] using hwfO 2 (by omega), hSA48, hscr _ hlim⟩
  case hstk =>
    xnormt
    rw [hsp]
    exact hSA48.guard (by rw [h48, h40]; omega)
  case hend =>
    intro ra' a' s' hends hm'
    refine Runs.done (Or.inl (Or.inr ⟨?_, ?_⟩))
    · refine ConLecheX86.Prove.Exit.GiveUpAt.trans hends ?_ ?_ ?_
      · xnormt; exact h14
      · xnormt; exact h15
      · exact ConLecheX86.Prove.Exit.kept_trans hkept ⟨rfl, rfl, rfl, rfl⟩
    · have e : (FrO x R ra t gh (loJ gh.i 1)) = ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Saved t ∗
          (EnvHole t.regs.r14.toBitVec gh.e (loJ gh.i 1) 1 ∗ PromoTopCell t.regs.r14.toBitVec x.P ∗
            ((t.regs.r14.toBitVec + BitVec.ofNat 64 O_PROMO_LIMIT) ↦₆₄ BitVec.ofNat 64 x.pl) ∗
            ScanCell t.regs.r14.toBitVec x.e x.ss)) ∗ R := by
        simp only [FrO]; ac_rfl
      rw [e, ← sepConj_assoc] at hm'
      exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm'
  case hret =>
    intro s1 _
    simp only [fieldC]
    refine wpS_open4 (fun st1 img1 vi1 h1 hφ => ?_)
    obtain ⟨hpw1, hok1, hvok1, hva1, hgr1, hlr1, hsc1, hsa1, hdecl1, hnw1, hcz1, hpz1⟩ := hφ
    obtain ⟨hh1, hst1, hinv1⟩ :=
      name_inv hP hEB hinv hc ho hpw1 hok1 hvok1 hgr1 hlr1 hsc1 hsa1 hdecl1 hnw1 hpz1
    xrun hk
    have hjT : loJ gh.i 2 < 2 * gh.e.ews.length := by unfold loJ; omega
    have haT : gh.e.eb + BitVec.ofNat 64 (4 * loJ gh.i 2) =
        gh.e.eb + BitVec.ofNat 64 (8 * gh.i) + BitVec.ofNat 64 16 := by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; unfold loJ; omega
    have hret1 := ret_memO x R ra t gh 8 (loJ gh.i 1) (hdrW gh 1) (gName gh st1 img1 vi1) img1 vi1 h1
      hj1 ha1 hlim (by omega) rfl rfl (by rw [hh1]; exact envCells_same _ gh.e _ hj1)
    have hva1' : V.acc t.regs.r14.toBitVec vi1 := by
      simpa [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14] using hva1
    xcallHe hC.field with (faO x (gName gh st1 img1 vi1) 16 (hdrW (gName gh st1 img1 vi1) 2)) (frame := F)
    case F => exact FrO x R ra t (gName gh st1 img1 vi1) (loJ gh.i 2)
    case hd => omega
    case hmem =>
      simp only [fieldC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj]
      xnormt
      rw [hsp, h14, h15]
      exact SepProp.entails_trans hret1
        (call_memO x R ra t (gName gh st1 img1 vi1) 16 (loJ gh.i 2) hjT haT hinv1.img_limit (by omega))
    case hal =>
      xnormt
      rw [hsp, h40]; omega
    case hdf => xnormt; rfl
    case hargs =>
      simp only [fieldC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xnormt
      refine ⟨by rw [hscan]; rfl, by simp [faO], hinv1.imgok, hinv1.vok, hinv1.wf2, ⟨hBR.sb_lt, hsrc⟩, hinv1.litres,
        hinv1.scratch, hinv1.src_agree, ?_, type_live hEB hinv1 hc ho, ⟨hfit.1, ?_⟩, hinv1.pads⟩
      · show (gName gh st1 img1 vi1).img.limit ≤ x.sb
        rw [hinv1.img_limit]; exact hZ.below_scratch
      show x.lo.toNat + needField ≤ _
      rw [hsp, h48, h40]
      simp only [needField, needGo]; omega
    case hacc =>
      simp only [fieldC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xnormt
      rw [hsp, h14, h15]
      exact ⟨hzone _ hinv1.grow, hva1', by simpa [faO, gName] using hwfO 4 (by omega), hSA48,
        hscr _ hinv1.img_limit⟩
    case hstk =>
      xnormt
      rw [hsp]
      exact hSA48.guard (by rw [h48, h40]; omega)
    case hend =>
      intro ra' a' s' hends hm'
      refine Runs.done (Or.inl (Or.inr ⟨?_, ?_⟩))
      · refine ConLecheX86.Prove.Exit.GiveUpAt.trans hends ?_ ?_ ?_
        · xnormt; exact h14
        · xnormt; exact h15
        · exact ConLecheX86.Prove.Exit.kept_trans hkept ⟨rfl, rfl, rfl, rfl⟩
      · have e : (FrO x R ra t (gName gh st1 img1 vi1) (loJ gh.i 2)) = ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
            Saved t ∗ (EnvHole t.regs.r14.toBitVec (gName gh st1 img1 vi1).e (loJ gh.i 2) 1 ∗
              PromoTopCell t.regs.r14.toBitVec x.P ∗
              ((t.regs.r14.toBitVec + BitVec.ofNat 64 O_PROMO_LIMIT) ↦₆₄ BitVec.ofNat 64 x.pl) ∗
              ScanCell t.regs.r14.toBitVec x.e x.ss)) ∗ R := by
          simp only [FrO]; ac_rfl
        rw [e, ← sepConj_assoc] at hm'
        exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm'
    case hret =>
      intro s2 _
      simp only [fieldC]
      refine wpS_open4 (fun st2 img2 vi2 h2 hφ => ?_)
      obtain ⟨hpw2, hok2, hvok2, hva2, hgr2, hlr2, hsc2, hsa2, hdecl2, hnw2, hcz2, hpz2⟩ := hφ
      have hinv2 := type_inv hP hEB hinv1 hc ho hpw2 hok2 hvok2 hgr2 hlr2 hsc2 hsa2 hdecl2 hnw2 hcz2 hpz2
      have hscan2 : s.regs.r12.toBitVec = (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2).e.eb +
          BitVec.ofNat 64 (8 * (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2).i) := hscan
      have hj3 : 2 * gh.i + 3 < 2 * (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2).e.ews.length := by
        have e1 := hinv2.rep.et_le
        have e2 : (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2).e.et = x.e.et := hinv2.et
        have e3 : gh.e.et = x.e.et := hinv.et
        omega
      have hrd3 : RdOK (s.regs.r12.toBitVec + 12#64) 4 := by
        rw [hscan]; refine RdOK.within_wr hEA.1 ?_
        rw [BitVec.add_assoc, BitVec.add_comm gh.e.eb, BitVec.add_sub_cancel, BitVec.ofNat_add_ofNat,
          BitVec.toNat_ofNat]
        have := Nat.mod_le (8 * gh.i + 12) (2 ^ 64); omega
      refine wpS_conseq (M' := SepProp.Satisfies
        (((s.regs.r12.toBitVec + 12#64) ↦₃₂
          (halves (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2).e.ews).getD (2 * gh.i + 3) 0) ∗
          Hole3 x R ra t (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2))) (fun m hm => ?_) ?_
      · simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero,
          SepProp.emp_sepConj] at hm
        rw [hsp, h14, h15] at hm
        have hm2 := Satisfies.mono (ret_memO x R ra t (gName gh st1 img1 vi1) 16 (loJ gh.i 2)
          (hdrW (gName gh st1 img1 vi1) 2) (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) img2 vi2 h2
          hjT haT hinv1.img_limit (by omega) rfl rfl rfl) hm
        rw [front3 _ _ _ _ _ hj3, ← hscan2] at hm2
        exact hm2
      xrun hk
      have hrowT : (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2).V.consts[k0]? = some (rowT (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2).rho c) := by
        rw [hinv2.view_cur k0 gh.i ho rfl, hc]; rfl
      have hcrec2 := hinv2.rep.crec k0 _ gh.i hrowT (by rw [hinv2.off]; exact ho)
      have hLA2 : ListAt (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2).e.ews (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2).e.et (lpsOff (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2)) c.cv.lps := by
        have := hcrec2.2.2.1; simp only [rowT, cv_withCv] at this; exact this
      have hjL : 2 * lpsOff (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) + 1 + u32At (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2).e.ews (lpsOff (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2)) 0 ≤ 2 * (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2).e.ews.length := by
        have e1 := hLA2.1; have e2 := hLA2.2.1; have e3 := hinv2.rep.et_le
        rw [e2]; unfold listWords at e1; omega
      have hmapL : (TopInd.listHs (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2).e.ews (lpsOff (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2))).map (·.toNat) = c.cv.lps :=
        listHs_map hLA2 hinv2.rep.et_le
      have hp0 : lpsOff (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) = 0 → c.cv.lps = [] := by
        intro h0
        have e2 := hLA2.2.1
        rw [h0, hinv2.word0] at e2
        exact List.eq_nil_of_length_eq_zero e2.symm
      have hva2' : V.acc t.regs.r14.toBitVec vi2 := by
        simpa [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14] using hva2
      xcallHe (ConLecheX86.F2.Prove.Cap16.IndZ.listZ_meets hC.list hZ0.list0) with (ConLecheX86.F2.Prove.Cap16.TopInd.listArgs x (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) (lpsOff (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2))) (frame := F)
      case F => exact FrL x R ra t (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) (lpsOff (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2)) (u32At (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2).e.ews (lpsOff (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2)) 0)
      case hd => omega
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Cap16.IndZ.listZ, listC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [memRegion_zero, SepProp.emp_sepConj]
        xnormt
        rw [hsp, h14, h15]
        refine SepProp.entails_trans (X86WP.Heap.Entails.of_eq ?_)
          (call_memL x R ra t (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) (lpsOff (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2)) hjL hinv2.img_limit (by omega))
        rw [hscan2]; exact (front3 _ _ _ _ _ hj3).symm
      case hal =>
        xnormt
        rw [hsp, h40]; omega
      case hdf => xnormt; rfl
      case hargs =>
        simp only [ConLecheX86.F2.Prove.Cap16.IndZ.listZ, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        xnormt
        refine ⟨?_, ?_, ?_, hinv2.imgok, hinv2.vok, hinv2.wf2, ⟨hBR.sb_lt, hsrc⟩, hinv2.litres, hinv2.scratch,
          hinv2.src_agree, ?_, ?_, ?_, ⟨hfit.1, ?_⟩, hinv2.pads⟩
        · rw [ConLecheX86.Prove.Cap16.TopCrec.toNat_setWidth64]; exact (lpsOff_half _).symm
        · intro h0
          apply List.eq_nil_of_length_eq_zero
          show (TopInd.listHs _ _).length = 0
          rw [listHs_length _ _ hjL, hLA2.2.1, hp0 h0]; rfl
        · show lpsOff _ < _
          rw [lpsOff_half]; omega
        · exact Nat.le_trans (Nat.le_of_eq hinv2.img_limit) hZ.below_scratch
        · intro h hh hge
          have hm : h.toNat ∈ (TopInd.listHs (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2).e.ews (lpsOff (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2))).map (·.toNat) := List.mem_map.mpr ⟨h, hh, rfl⟩
          rw [hmapL] at hm
          exact hEB.live k0 c hc _ (lps_mem_hs c hm) hge
        · show (TopInd.listHs _ _).length < _
          rw [listHs_length _ _ hjL, u32At_halves]; omega
        · show x.lo.toNat + needList ≤ _
          rw [hsp, h48, h40]
          simp only [needList, needGo]; omega
      case hacc =>
        simp only [ConLecheX86.F2.Prove.Cap16.IndZ.listZ, listC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        xnormt
        rw [hsp, h14, h15]
        refine ⟨hzone _ hinv2.grow, hva2', ?_, hSA48, hscr _ hinv2.img_limit⟩
        have hEA2 : EnvAcc (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2).e := hea.of_geom hinv2.geom
        show WrOK ((gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2).e.eb + BitVec.ofNat 64 (8 * lpsOff (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2))) (4 + 4 * (TopInd.listHs (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2).e.ews (lpsOff (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2))).length)
        rw [listHs_length _ _ hjL]
        refine WrOK.within hEA2.1 ?_
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        have := Nat.mod_le (8 * lpsOff (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2)) (2 ^ 64)
        omega
      case hstk =>
        xnormt
        rw [hsp]
        exact hSA48.guard (by rw [h48, h40]; omega)
      case hend =>
        intro ra' a' s' hends hm'
        refine Runs.done (Or.inl (Or.inr ⟨?_, ?_⟩))
        · refine ConLecheX86.Prove.Exit.GiveUpAt.trans hends ?_ ?_ ?_
          · xnormt; exact h14
          · xnormt; exact h15
          · exact ConLecheX86.Prove.Exit.kept_trans hkept ⟨rfl, rfl, rfl, rfl⟩
        · have e : (FrL x R ra t (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) (lpsOff (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2)) (u32At (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2).e.ews (lpsOff (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2)) 0)) =
              ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Saved t ∗
                ((EnvRestB t.regs.r14.toBitVec (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2).e ∗
                  (ConLecheX86.Prove.Store.pointsToWords32 (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2).e.eb ((halves (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2).e.ews).take (2 * lpsOff (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2))) ∗
                    ConLecheX86.Prove.Store.pointsToWords32
                      ((gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2).e.eb + BitVec.ofNat 64 (4 * (2 * lpsOff (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) + (1 + u32At (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2).e.ews (lpsOff (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2)) 0))))
                      ((halves (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2).e.ews).drop (2 * lpsOff (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) + (1 + u32At (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2).e.ews (lpsOff (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2)) 0))))) ∗
                  PromoTopCell t.regs.r14.toBitVec x.P ∗
                  ((t.regs.r14.toBitVec + BitVec.ofNat 64 O_PROMO_LIMIT) ↦₆₄ BitVec.ofNat 64 x.pl) ∗
                  ScanCell t.regs.r14.toBitVec x.e x.ss)) ∗ R := by
            simp only [FrL]; ac_rfl
          rw [e, ← sepConj_assoc] at hm'
          exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm'
      case hret =>
        intro s3 _
        simp only [ConLecheX86.F2.Prove.Cap16.IndZ.listZ, listC]
        refine wpS_open4 (fun st3 img3 vi3 hs3 hφ => ?_)
        obtain ⟨hpl3, hok3, hvok3, hva3, hgr3, hlr3, hsc3, hsa3, hdecl3, hnw3, hlen3, hcz3, hpz3⟩ := hφ
        have hpl3' : PromotedList x.sb x.st (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2).st st3 c.cv.lps (hs3.map (·.toNat)) := by
          have h := hpl3
          simp only [ConLecheX86.F2.Prove.Cap16.TopInd.listArgs, ConLecheX86.F2.Prove.Cap16.RunArgs.ns] at h
          rw [hmapL] at h
          exact h
        have hlen3' : hs3.length = u32At (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2).e.ews (lpsOff (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2)) 0 := by
          rw [hlen3]; exact listHs_length _ _ hjL
        have hinv3 := list_inv hP hEB hinv2 hc ho hp0 hpl3' hok3 hvok3 hgr3 hlr3 hsc3 hsa3 hdecl3 hnw3 hcz3 hpz3
        refine wpS_conseq (M' := SepProp.Satisfies (Spat x R ra t (gList x (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) k0 c st3 img3 vi3 hs3)))
          (fun m hm => ?_) ?_
        · simp only [callEntry, Reg64s.get64, Reg64s.set64, memRegion_zero, SepProp.emp_sepConj] at hm
          rw [hsp, h14, h15] at hm
          exact Satisfies.mono (ret_memL x R ra t (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) (lpsOff (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2)) (gList x (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) k0 c st3 img3 vi3 hs3) img3 vi3 hs3
            hjL hlen3' hinv2.img_limit (by omega) rfl rfl rfl) hm
        have hlenL : hs3.length = c.cv.lps.length := hlen3'.trans hLA2.2.1
        have hw3 : (gList x (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) k0 c st3 img3 vi3 hs3).e.ews.getD gh.i 0 = gh.e.ews.getD gh.i 0 :=
          (list_hdr hinv2 hc ho hp0 hlenL gh.i (show gh.i < gh.i + 6 by omega)).trans
            (type_hdr gh.e.ews gh.i h2 hjT gh.i (by omega))
        have hkind3 : kindOf (gList x (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) k0 c st3 img3 vi3 hs3).e.ews (gList x (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) k0 c st3 img3 vi3 hs3).i = kindOf gh.e.ews gh.i := by
          show kindOf (gList x (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) k0 c st3 img3 vi3 hs3).e.ews gh.i = _
          unfold kindOf; rw [hw3]
        have hsize3 : crecSize (gList x (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) k0 c st3 img3 vi3 hs3).e.ews (gList x (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) k0 c st3 img3 vi3 hs3).i = crecSize gh.e.ews gh.i := by
          show crecSize (gList x (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) k0 c st3 img3 vi3 hs3).e.ews gh.i = _
          unfold crecSize; rw [hw3]
        have hva3' : V.acc t.regs.r14.toBitVec vi3 := by
          simpa [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14] using hva3
        xrun hk
        case ht =>
          rename_i hkb
          have hkv : kindOf gh.e.ews gh.i = 2 := by rw [kind_half]; exact ConLecheX86.Prove.Cap16.TopCrec.kind_eq_of (by decide) hkb
          xcut Cut.value
          · exact ⟨by xnormt; exact h14, by xnormt; exact h15, by xnormt; exact hsp, rfl, hal, hkept, hargs, hacc⟩
          · refine sat_close_body (gList x (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) k0 c st3 img3 vi3 hs3) ⟨hinv3, ?_, ?_, hva3'⟩ hm
            · show _ = _
              xnormt
              exact hscan
            · refine ⟨?_, ?_, ?_, ?_, k0, c, hc, ho⟩
              · xnormt; exact hscan
              · xnormt; rw [ConLecheX86.Prove.Cap16.TopCrec.toNat_setWidth64, hsize3, size_half]; rfl
              · xnormt; rw [ConLecheX86.Prove.Cap16.TopCrec.toNat_kind64, hkind3, kind_half]; rfl
              · rw [hkind3, hkv]; simp [Cut.kinds]
          · show _ < _
            simp only [ConLecheX86.F2.Prove.Cap16.Top.Cut.meas, bytesLeft]
            omega
        case ht =>
          rename_i hkb
          have hkv : kindOf gh.e.ews gh.i = 3 := by rw [kind_half]; exact ConLecheX86.Prove.Cap16.TopCrec.kind_eq_of (by decide) hkb
          xcut Cut.value
          · exact ⟨by xnormt; exact h14, by xnormt; exact h15, by xnormt; exact hsp, rfl, hal, hkept, hargs, hacc⟩
          · refine sat_close_body (gList x (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) k0 c st3 img3 vi3 hs3) ⟨hinv3, ?_, ?_, hva3'⟩ hm
            · show _ = _
              xnormt
              exact hscan
            · refine ⟨?_, ?_, ?_, ?_, k0, c, hc, ho⟩
              · xnormt; exact hscan
              · xnormt; rw [ConLecheX86.Prove.Cap16.TopCrec.toNat_setWidth64, hsize3, size_half]; rfl
              · xnormt; rw [ConLecheX86.Prove.Cap16.TopCrec.toNat_kind64, hkind3, kind_half]; rfl
              · rw [hkind3, hkv]; simp [Cut.kinds]
          · show _ < _
            simp only [ConLecheX86.F2.Prove.Cap16.Top.Cut.meas, bytesLeft]
            omega
        case ht =>
          rename_i hkb
          have hkv : kindOf gh.e.ews gh.i = 5 := by rw [kind_half]; exact ConLecheX86.Prove.Cap16.TopCrec.kind_eq_of (by decide) hkb
          xcut Cut.induct
          · exact ⟨by xnormt; exact h14, by xnormt; exact h15, by xnormt; exact hsp, rfl, hal, hkept, hargs, hacc⟩
          · refine sat_close_body (gList x (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) k0 c st3 img3 vi3 hs3) ⟨hinv3, ?_, ?_, hva3'⟩ hm
            · show _ = _
              xnormt
              exact hscan
            · refine ⟨?_, ?_, ?_, ?_, k0, c, hc, ho⟩
              · xnormt; exact hscan
              · xnormt; rw [ConLecheX86.Prove.Cap16.TopCrec.toNat_setWidth64, hsize3, size_half]; rfl
              · xnormt; rw [ConLecheX86.Prove.Cap16.TopCrec.toNat_kind64, hkind3, kind_half]; rfl
              · rw [hkind3, hkv]; simp [Cut.kinds]
          · show _ < _
            simp only [ConLecheX86.F2.Prove.Cap16.Top.Cut.meas, bytesLeft]
            omega
        case ht =>
          rename_i hkb
          have hkv : kindOf gh.e.ews gh.i = 4 := by rw [kind_half]; exact ConLecheX86.Prove.Cap16.TopCrec.kind_eq_of (by decide) hkb
          xcut Cut.ind
          · exact ⟨by xnormt; exact h14, by xnormt; exact h15, by xnormt; exact hsp, rfl, hal, hkept, hargs, hacc⟩
          · refine sat_close_body (gList x (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) k0 c st3 img3 vi3 hs3) ⟨hinv3, ?_, ?_, hva3'⟩ hm
            · show _ = _
              xnormt
              exact hscan
            · refine ⟨?_, ?_, ?_, ?_, k0, c, hc, ho⟩
              · xnormt; exact hscan
              · xnormt; rw [ConLecheX86.Prove.Cap16.TopCrec.toNat_setWidth64, hsize3, size_half]; rfl
              · xnormt; rw [ConLecheX86.Prove.Cap16.TopCrec.toNat_kind64, hkind3, kind_half]; rfl
              · rw [hkind3, hkv]; simp [Cut.kinds]
          · show _ < _
            simp only [ConLecheX86.F2.Prove.Cap16.Top.Cut.meas, bytesLeft]
            omega
        case ht =>
          rename_i hkb
          have hkv : kindOf gh.e.ews gh.i = 6 := by rw [kind_half]; exact ConLecheX86.Prove.Cap16.TopCrec.kind_eq_of (by decide) hkb
          xcut Cut.recr
          · exact ⟨by xnormt; exact h14, by xnormt; exact h15, by xnormt; exact hsp, rfl, hal, hkept, hargs, hacc⟩
          · refine sat_close_body (gList x (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) k0 c st3 img3 vi3 hs3) ⟨hinv3, ?_, ?_, hva3'⟩ hm
            · show _ = _
              xnormt
              exact hscan
            · refine ⟨?_, ?_, ?_, ?_, k0, c, hc, ho⟩
              · xnormt; exact hscan
              · xnormt; rw [ConLecheX86.Prove.Cap16.TopCrec.toNat_setWidth64, hsize3, size_half]; rfl
              · xnormt; rw [ConLecheX86.Prove.Cap16.TopCrec.toNat_kind64, hkind3, kind_half]; rfl
              · rw [hkind3, hkv]; simp [Cut.kinds]
          · show _ < _
            simp only [ConLecheX86.F2.Prove.Cap16.Top.Cut.meas, bytesLeft]
            omega
        rename_i hn2 hn3 hn5 hn4 hn6
        have hk2 : kindOf (gList x (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) k0 c st3 img3 vi3 hs3).e.ews (gList x (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) k0 c st3 img3 vi3 hs3).i ≠ 2 := by
          rw [hkind3, kind_half]; exact ConLecheX86.Prove.Cap16.TopCrec.kind_ne_of (by decide) hn2
        have hk3 : kindOf (gList x (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) k0 c st3 img3 vi3 hs3).e.ews (gList x (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) k0 c st3 img3 vi3 hs3).i ≠ 3 := by
          rw [hkind3, kind_half]; exact ConLecheX86.Prove.Cap16.TopCrec.kind_ne_of (by decide) hn3
        have hk5 : kindOf (gList x (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) k0 c st3 img3 vi3 hs3).e.ews (gList x (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) k0 c st3 img3 vi3 hs3).i ≠ 5 := by
          rw [hkind3, kind_half]; exact ConLecheX86.Prove.Cap16.TopCrec.kind_ne_of (by decide) hn5
        have hk4 : kindOf (gList x (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) k0 c st3 img3 vi3 hs3).e.ews (gList x (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) k0 c st3 img3 vi3 hs3).i ≠ 4 := by
          rw [hkind3, kind_half]; exact ConLecheX86.Prove.Cap16.TopCrec.kind_ne_of (by decide) hn4
        have hk6 : kindOf (gList x (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) k0 c st3 img3 vi3 hs3).e.ews (gList x (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) k0 c st3 img3 vi3 hs3).i ≠ 6 := by
          rw [hkind3, kind_half]; exact ConLecheX86.Prove.Cap16.TopCrec.kind_ne_of (by decide) hn6
        have hdone := axiom_done hEB hinv3 hc ho ⟨hk2, hk3, hk4, hk5, hk6⟩
        have hrow3 : (gList x (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) k0 c st3 img3 vi3 hs3).V.consts[k0]? = some (mapCv (gList x (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) k0 c st3 img3 vi3 hs3).rho c) := by
          rw [hinv3.view_cur k0 gh.i ho rfl, hc]; rfl
        have hrange := ConLecheX86.Prove.Cap16.TopCrec.kind_range (hinv3.rep.crec k0 _ gh.i hrow3 (by rw [hinv3.off]; exact ho)).2.2.2.2
        xcut Cut.next
        · exact ⟨by xnormt; exact h14, by xnormt; exact h15, by xnormt; exact hsp, rfl, hal, hkept, hargs, hacc⟩
        · refine sat_close_body (gList x (gType (gName gh st1 img1 vi1) k0 c st2 img2 vi2 h2) k0 c st3 img3 vi3 hs3) ⟨hdone, ?_, ?_, hva3'⟩ hm
          · show _ = _
            xnormt
            exact hscan
          · refine ⟨?_, ?_, ?_, ?_, k0, c, hc, ho⟩
            · xnormt; exact hscan
            · xnormt; rw [ConLecheX86.Prove.Cap16.TopCrec.toNat_setWidth64, hsize3, size_half]; rfl
            · xnormt; rw [ConLecheX86.Prove.Cap16.TopCrec.toNat_kind64, hkind3, kind_half]; rfl
            · have e : Cut.next.kinds = [1, 2, 3, 4, 5, 6] := rfl
              rw [e]; exact hrange
        · show _ < _
          simp only [ConLecheX86.F2.Prove.Cap16.Top.Cut.meas, bytesLeft]
          omega

end ConLecheX86.F2.Prove.Cap16.TopCrec
