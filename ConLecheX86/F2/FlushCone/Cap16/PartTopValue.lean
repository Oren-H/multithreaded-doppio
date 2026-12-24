import ConLecheX86.F2.FlushCone.Cap16.TopValueInv
import ConLecheX86.F2.FlushCone.Cap16.TopEnvFrame
import ConLecheX86.F2.FlushCone.Cap16.PromoteArea
import ConLecheX86.F2.FlushCone.Cap16.PromoteCode2
import ConLecheX86.F2.FlushCone.Cap16.PartPromoteGo2
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.FlushCone.Cap16.PromoteTopInv
import ConLecheX86.F2.FlushCone.Cap16.PromoteTopTable
import ConLecheX86.F2.Flush.TiledS2Flush
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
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
import ConLecheX86.FlushCone.Cap16.PartTopValue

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

/-! ## The cut's memory, opened and closed -/

section Body

variable {V : Tables2} {x : PromoArgs2 V} {R : SepProp} {ra : Int64} {t s0 : MachineData}
  {cur : (Handle → Handle) → CInfoH → CInfoH} {hsCur : CInfoH → List Handle}
  {extra : Ghost V → MachineData → Prop}

/-- The spatial part of `BodyMem` at the ghost `gh`. -/
abbrev Spat (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh : Ghost V) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Saved t ∗
    (ConLecheX86.F2.Prove.Cap16.Top.Mem x gh t.regs.r15.toBitVec t.regs.r14.toBitVec (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame) ∗ R)

theorem sat_body {m : DataMem} (hm : m ⊨ BodyMem x R ra t s0 cur hsCur extra) :
    ∃ gh : Ghost V, (Inv x gh cur hsCur ∧ ScanAt gh s0 ∧ extra gh s0 ∧ V.acc t.regs.r14.toBitVec gh.vi) ∧
      m ⊨ Spat x R ra t gh := by
  obtain ⟨h, ⟨gh, hh⟩, hk⟩ := hm
  have hh' : (⌜Inv x gh cur hsCur ∧ ScanAt gh s0 ∧ extra gh s0 ∧ V.acc t.regs.r14.toBitVec gh.vi⌝ ∗
      Spat x R ra t gh).holds h := hh
  rw [pure_sepConj] at hh'
  exact ⟨gh, hh'.1, h, hh'.2, hk⟩

theorem sat_close_body {m : DataMem} (gh : Ghost V)
    (hφ : Inv x gh cur hsCur ∧ ScanAt gh s0 ∧ extra gh s0 ∧ V.acc t.regs.r14.toBitVec gh.vi)
    (hm : m ⊨ Spat x R ra t gh) : m ⊨ BodyMem x R ra t s0 cur hsCur extra := by
  obtain ⟨h, hh, hk⟩ := hm
  have hh' : (⌜Inv x gh cur hsCur ∧ ScanAt gh s0 ∧ extra gh s0 ∧ V.acc t.regs.r14.toBitVec gh.vi⌝ ∗
      Spat x R ra t gh).holds h := by
    rw [pure_sepConj]; exact ⟨hφ, hh⟩
  exact ⟨h, ⟨gh, hh'⟩, hk⟩

theorem wpS_body {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    (h : ∀ gh : Ghost V, (Inv x gh cur hsCur ∧ ScanAt gh s0 ∧ extra gh s0 ∧ V.acc t.regs.r14.toBitVec gh.vi) →
      wpS p Q E s (Satisfies (Spat x R ra t gh))) :
    wpS p Q E s (Satisfies (BodyMem x R ra t s0 cur hsCur extra)) :=
  fun m hm => let ⟨gh, hφ, hm'⟩ := sat_body hm; h gh hφ m hm'

end Body

/-! ## The call's ghost and its frame -/

def fa {V : Tables2} (x : PromoArgs2 V) (gh : Ghost V) : FieldArgs V :=
  { src := x.st, sus := scrW x, st := gh.st, img := gh.img, vi := gh.vi, sb := x.sb, lim := x.lim,
    lo := x.lo, lr := x.lr, a := gh.e.eb + BitVec.ofNat 64 (8 * gh.i), off := 20, h := valW gh }

/-- What the call does not touch: the return cell and the saved words of the entry, ENV without the one
half, the zone's top and limit words, the scan word, and the caller's frame. -/
def Fr {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh : Ghost V) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Saved t ∗
    (EnvHole t.regs.r14.toBitVec gh.e (valJ gh.i) 1 ∗ PromoTopCell t.regs.r14.toBitVec x.P ∗
      ((t.regs.r14.toBitVec + BitVec.ofNat 64 O_PROMO_LIMIT) ↦₆₄ BitVec.ofNat 64 x.pl) ∗
      ScanCell t.regs.r14.toBitVec x.e x.ss ∗ R)

/-- **The cells at the call**: `Top.Mem` at the arm is the callee's `pre`, its return cell, and the frame. -/
theorem call_mem {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh : Ghost V)
    (hj : valJ gh.i < 2 * gh.e.ews.length) (hlim : gh.img.limit = x.pl)
    (hT : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat) :
    Spat x R ra t gh ⊢
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64) 8 ∗
        ((fa x gh).toGoArgs.cells t.regs.r15.toBitVec t.regs.r14.toBitVec gh.img gh.vi
            (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64) ∗
          (((fa x gh).a + BitVec.ofNat 64 (fa x gh).off) ↦₃₂ (fa x gh).h)) ∗ Fr x R ra t gh := by
  have h40 := ConLecheX86.Prove.Cap16.TopValue.rsp40 t.regs.rsp.toBitVec (by omega)
  have h48 := ConLecheX86.Prove.Cap16.TopValue.rsp48 t.regs.rsp.toBitVec (by omega)
  simp only [Spat, Fr, fa, ConLecheX86.F2.Prove.Cap16.GoArgs.cells, ConLecheX86.F2.Prove.Cap16.Top.Mem, ZoneCells, ConLecheX86.Prove.F5c.StackCells, hlim, valW]
  rw [env_carve1 _ gh.e (valJ gh.i) hj, ConLecheX86.Prove.Cap16.TopValue.addr20,
    memRegion_split_below (n := 8) (lo := x.lo) (r := t.regs.rsp.toBitVec - BitVec.ofNat 64 frame)
      (by rw [h40]; omega), h48]
  xent

/-- **The cells after the call**: the callee's post cells, its return cell and the frame are `Top.Mem` at the
ghost `after`. -/
theorem ret_mem {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh : Ghost V)
    (k0 : Nat) (c : CInfoH) (st' : Store) (img' : StoreImg2) (vi' : V.Img) (h' : BitVec 32)
    (hj : valJ gh.i < 2 * gh.e.ews.length) (hlim : gh.img.limit = x.pl)
    (hT : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat) :
    memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64) 8 ∗
        ((fa x gh).toGoArgs.cells t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi'
            (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64) ∗
          (((fa x gh).a + BitVec.ofNat 64 (fa x gh).off) ↦₃₂ h')) ∗ Fr x R ra t gh ⊢
      Spat x R ra t (after gh k0 c st' img' vi' h') := by
  have h40 := ConLecheX86.Prove.Cap16.TopValue.rsp40 t.regs.rsp.toBitVec (by omega)
  have h48 := ConLecheX86.Prove.Cap16.TopValue.rsp48 t.regs.rsp.toBitVec (by omega)
  simp only [Spat, Fr, fa, ConLecheX86.F2.Prove.Cap16.GoArgs.cells, ConLecheX86.F2.Prove.Cap16.Top.Mem, ZoneCells, ConLecheX86.Prove.F5c.StackCells, hlim, after_img, after_vi, after_e]
  rw [← env_fill1 _ gh.e (valJ gh.i) h' hj, ConLecheX86.Prove.Cap16.TopValue.addr20,
    memRegion_split_below (n := 8) (lo := x.lo) (r := t.regs.rsp.toBitVec - BitVec.ofNat 64 frame)
      (by rw [h40]; omega), h48]
  xent

/-! ## The region -/

set_option maxHeartbeats 8000000 in
/-- **The region of `cap_promote__value`**, for every table family `V` with the seven callees and `hP`, and
every placement of the text. -/
theorem value_region {V : Tables2} (hC : Callees V)
    (hP : ∀ {st : Store} {img : StoreImg2} {vi : V.Img}, V.ok st img vi → PayloadOK2 st img.us)
    {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote k) : ValueRegion V := by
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
  have hkind : kindOf gh.e.ews gh.i = 2 ∨ kindOf gh.e.ews gh.i = 3 := by
    simpa [Cut.kinds] using hkin
  have hj1 : valJ gh.i + 1 ≤ 2 * gh.e.ews.length := value_hj hinv hc ho
  have hj : valJ gh.i < 2 * gh.e.ews.length := by omega
  have hlive := value_live hEB hinv hc ho hkind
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
    have hinv' := value_inv hP hEB hinv hc ho hkind hpw hok' hvok' hgr' hlr' hsc' hsa' hdecl' hnw' hcz' hpz'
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
          rcases hkind with e | e <;> simp [Cut.kinds, e]
      · simpa [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14] using hva'
      · rw [hsp, h14, h15] at hm
        exact Satisfies.mono (ret_mem x R ra t gh k0 c st' img' vi' h' hj hlim (by omega)) hm
    · show _ < _
      simp only [ConLecheX86.F2.Prove.Cap16.Top.Cut.meas, bytesLeft]
      omega

end ConLecheX86.F2.Prove.Cap16.TopValue
