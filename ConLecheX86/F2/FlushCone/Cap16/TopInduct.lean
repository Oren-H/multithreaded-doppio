import ConLecheX86.F2.FlushCone.Cap16.PartTopValue
import ConLecheX86.F2.FlushCone.Cap16.TopInductInv
import ConLecheX86.F2.FlushCone.Cap16.PromoteTopInv
import ConLecheX86.F2.FlushCone.Cap16.PromoteTopTable
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom EnvAcc CRecOK crecSize kindOf KindAt u32At)
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.F2.Prove.Cap16.TopValue
open_if_ns ConLecheX86.Prove.Cap16.TopValue
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.TopValue

open ConLecheX86.Prove.Cap16.Top (code Cut mapCv TabRow IsMapH isMapH_mapH not_isMapH_mapCv not_isMapH_id c5Of_setHalves_out frame Saved)
open ConLecheX86.F2.Prove.Cap16.Top
open ConLecheX86.F2.Flush.Promote
open_if_ns ConLecheX86.Prove.Cap16.EnvFrame
open_if_ns ConLecheX86.F2.Prove.Cap16 ConLecheX86.F2.Prove.Cap16.Top ConLecheX86.F2.Prove.Cap16.EnvFrame

variable [XHost]

set_option maxHeartbeats 8000000 in
/-- **The region of `cap_promote__induct`**, for every table family `V` with the seven callees and `hP`, and
every placement of the text. -/
theorem induct_region {V : Tables2} (hC : Callees V)
    (hP : ∀ {st : Store} {img : StoreImg2} {vi : V.Img}, V.ok st img vi → PayloadOK2 st img.us)
    {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote k) : InductRegion V := by
  intro x hsrc R ra t
  xenter hk
  have hpre' : Regs x t s := hpre
  obtain ⟨h14, h15, hsp, hdf, hal, hkept, hargs, hacc⟩ := hpre'
  obtain ⟨hAR, hBR, hZ, hEB, -, harena0, hpay0, hlr0, hfit⟩ := id hargs
  obtain ⟨hsa0, hva0, hea0, hSA0⟩ := id hacc
  have hSA : StackArea x.lo t.regs.rsp.toBitVec := hSA0
  have hT : x.lo.toNat + 160 ≤ t.regs.rsp.toBitVec.toNat := hfit.2
  have hsa : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img := hsa0
  have hea : EnvAcc x.e := hea0
  refine wpS_body (fun gh ⟨hinv, hscan, harm, hvacc⟩ => ?_)
  obtain ⟨hrbx, hrbp, hr13, hkin, k0, c, hc, ho⟩ := harm
  have hkind : kindOf gh.e.ews gh.i = 5 := by
    simpa [Cut.kinds] using hkin
  have hj1 : valJ gh.i + 1 ≤ 2 * gh.e.ews.length := value_hj hinv hc ho
  have hj : valJ gh.i < 2 * gh.e.ews.length := by omega
  have hlive := induct_live hEB hinv hc ho hkind
  have hlim : gh.img.limit = x.pl := hinv.img_limit
  have h40 := ConLecheX86.Prove.Cap16.TopValue.rsp40 t.regs.rsp.toBitVec (by omega)
  have hSA40 : StackArea x.lo (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame) :=
    hSA.below (by simp only [frame]; omega)
  have hSA48 : StackArea x.lo (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64) :=
    hSA40.below (n := 8) (by rw [h40]; omega)
  have h48 := ConLecheX86.Prove.Cap16.TopValue.rsp48 t.regs.rsp.toBitVec (by omega)
  have hsaZ : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec gh.img := by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hsa
    have hz : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec (zoneImg x) :=
      ⟨a1, a2.within (by simp only [zoneImg, BitVec.sub_self, BitVec.toNat_zero, List.length_take]; omega),
        a3, a4, a5, ConLecheX86.Prove.Store.wr_less a6.1 (by simp only [zoneImg, List.length_take]; omega), a6.2⟩
    exact hz.of_geom hinv.grow.len hinv.grow.tabs hinv.grow.keep
  have hwf : WrOK (gh.e.eb + BitVec.ofNat 64 (8 * gh.i) + BitVec.ofNat 64 20) 4 := by
    refine WrOK.within (hea.of_geom hinv.geom).1 ?_
    rw [BitVec.add_assoc, BitVec.add_comm gh.e.eb, BitVec.add_sub_cancel, BitVec.ofNat_add_ofNat,
      BitVec.toNat_ofNat]
    have := Nat.mod_le (8 * gh.i + 20) (2 ^ 64)
    unfold valJ at hj1; omega
  have hscr : ScratchAcc t.regs.r15.toBitVec gh.img.limit (scrW x) := by
    unfold ScratchAcc; rw [hlim]
    by_cases hpl : x.pl ≤ x.img.us.length
    · refine hsa.2.1.within ?_
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      have := Nat.mod_le (8 * x.pl) (2 ^ 64)
      simp only [scrW, List.length_drop]; omega
    · have e : (scrW x).length = 0 := by simp only [scrW, List.length_drop]; omega
      rw [e]; exact RdOK.zero _
  xrun hk
  xcallHe hC.field with (fa x gh) (frame := F)
  case F => exact Fr x R ra t gh
  case hd => omega
  case hmem =>
    simp only [fieldC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    xnormt
    rw [hsp, h14, h15]
    exact call_mem x R ra t gh hj hlim (by omega)
  case hal =>
    xnormt
    rw [hsp, h40]; omega
  case hdf => xnormt; exact hdf
  case hargs =>
    simp only [fieldC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xnormt
    refine ⟨by rw [hrbx]; rfl, by simp [fa], hinv.imgok, hinv.vok, hinv.imgok.wf2, ⟨hBR.sb_lt, hsrc⟩, hinv.litres,
      hinv.scratch, hinv.src_agree, ?_, hlive, ⟨hfit.1, ?_⟩, hinv.pads⟩
    · show gh.img.limit ≤ x.sb
      rw [hlim]; exact hZ.below_scratch
    show x.lo.toNat + needField ≤ _
    rw [hsp, h48, h40]
    simp only [needField, needGo]; omega
  case hacc =>
    simp only [fieldC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xnormt
    rw [hsp, h14, h15]
    exact ⟨hsaZ, hvacc, hwf, hSA48, hscr⟩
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
    · have e : (Fr x R ra t gh) = ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Saved t ∗
          (EnvHole t.regs.r14.toBitVec gh.e (valJ gh.i) 1 ∗ PromoTopCell t.regs.r14.toBitVec x.P ∗
            ((t.regs.r14.toBitVec + BitVec.ofNat 64 O_PROMO_LIMIT) ↦₆₄ BitVec.ofNat 64 x.pl) ∗
            ScanCell t.regs.r14.toBitVec x.e x.ss)) ∗ R := by
        simp only [Fr]; ac_rfl
      rw [e, ← sepConj_assoc] at hm'
      exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm'
  case hret =>
    intro s' _
    simp only [fieldC]
    refine ConLecheX86.Prove.Cap16.TopValue.wpS_open4 (fun st' img' vi' h' hφ => ?_)
    obtain ⟨hpw, hok', hvok', hva', hgr', hlr', hsc', hsa', hdecl', hnw', hcz', hpz'⟩ := hφ
    have hinv' := induct_inv hP hEB hinv hc ho hkind hpw hok' hvok' hgr' hlr' hsc' hsa' hdecl' hnw' hcz' hpz'
    xrun hk
    xcut Cut.next
    · exact ⟨by xnormt; exact h14, by xnormt; exact h15, by xnormt; exact hsp, rfl, hal, hkept, hargs, hacc⟩
    · refine sat_close_body (after gh k0 c st' img' vi' h') ⟨hinv', ?_, ?_, ?_⟩ ?_
      · show _ = _
        xnormt
        simpa [ScanAt, EnvImg.setHalves] using hscan
      · refine ⟨?_, ?_, ?_, ?_, k0, c, hc, ho⟩
        · xnormt; simpa [EnvImg.setHalves] using hrbx
        · xnormt; simp only [after_e, after_i, EnvImg.setHalves]
          rw [w_size (w := h') hj1 gh.i (by omega)]; exact hrbp
        · xnormt; simp only [after_e, after_i, EnvImg.setHalves]
          rw [w_kind (w := h') hj1]; exact hr13
        · simp only [after_e, after_i, EnvImg.setHalves]
          rw [w_kind (w := h') hj1]
          simp [Cut.kinds, hkind]
      · simpa [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14] using hva'
      · rw [hsp, h14, h15] at hm
        exact Satisfies.mono (ret_mem x R ra t gh k0 c st' img' vi' h' hj hlim (by omega)) hm
    · show _ < _
      simp only [ConLecheX86.F2.Prove.Cap16.Top.Cut.meas, bytesLeft]
      omega

end ConLecheX86.F2.Prove.Cap16.TopValue
