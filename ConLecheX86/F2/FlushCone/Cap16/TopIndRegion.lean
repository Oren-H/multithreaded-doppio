import ConLecheX86.F2.FlushCone.Cap16.TopIndArgs
import ConLecheX86.F2.FlushCone.Cap16.TopIndMem
import ConLecheX86.F2.FlushCone.Cap16.TopIndProj
import ConLecheX86.F2.FlushCone.Cap16.TopIndStep
import ConLecheX86.F2.FlushCone.Cap16.TopIndZ
import ConLecheX86.F2.FlushCone.Cap16.TopIndZero
import ConLecheX86.F2.FlushCone.Cap16.PartTopValue
import ConLecheX86.F2.FlushCone.Cap16.PromoteArea
import ConLecheX86.F2.FlushCone.Cap16.PromoteTopInv
import ConLecheX86.F2.FlushCone.Cap16.PromoteTopTable
import ConLecheX86.F2.FlushCone.Cap16.PromoteZero
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.FlushCone.Cap16.TopIndRegion

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom EnvAcc CRecOK crecSize kindOf KindAt u32At c5Of
  listWords tableWords)
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.Prove.Env.Halves

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ConLecheX86.F2.Prove.Cap16.TopInd
open_if_ns ConLecheX86.Prove.Cap16.TopInd
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.TopInd

open ConLecheX86.Prove.Cap16.Top (code Cut mapCv frame Saved)
open ConLecheX86.Prove.Cap16.EnvFrame
open ConLecheX86.F2.Prove.Cap16.Top
open ConLecheX86.F2.Flush.Promote
open_if_ns ConLecheX86.F2.Prove.Cap16 ConLecheX86.F2.Prove.Cap16.Top ConLecheX86.F2.Prove.Cap16.EnvFrame
open ConLecheX86.F2.Prove.Cap16.TopValue (Spat sat_close_body wpS_body)
open ConLecheX86.Prove.Cap16.TopValue (rsp40 rsp48 wpS_open4)
open ConLecheX86.Prove.Cap16.TopInd (wpS_rbx' wpS_conseq env_within kind_size_keep setw_toNat ends_drop)

variable [XHost]

/-! ## A header half carved out of the cut's memory -/

def SpatH {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh : Ghost V)
    (j : Nat) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Saved t ∗
    ((ConLecheX86.Prove.Store.StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec gh.img ∗
      V.cells t.regs.r14.toBitVec gh.vi ∗
      LitCell t.regs.r14.toBitVec x.lr ∗ EnvHole t.regs.r14.toBitVec gh.e j 1 ∗
      PromoTopCell t.regs.r14.toBitVec x.P ∗ ZoneCells t.regs.r14.toBitVec x.pl x.sb ∗
      ScanCell t.regs.r14.toBitVec x.e x.ss ∗ ConLecheX86.Prove.F7.LimitCell t.regs.r14.toBitVec x.lim ∗
      ConLecheX86.Prove.F5c.StackCells x.lo (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame) ∗
      ConLecheX86.F2.Flush.Promote.ScratchCells2 t.regs.r15.toBitVec x.pl (scrW x)) ∗ R)

theorem spat_hdr {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh : Ghost V)
    (j d : Nat) (a : BitVec 64) (ha : gh.e.eb + BitVec.ofNat 64 (8 * gh.i) = a) (hj : j < 2 * gh.e.ews.length)
    (hd : 4 * j = 8 * gh.i + d) :
    Spat x R ra t gh = (((a + BitVec.ofNat 64 d) ↦₃₂ (halves gh.e.ews).getD j 0) ∗ SpatH x R ra t gh j) := by
  subst ha
  simp only [Spat, SpatH, ConLecheX86.F2.Prove.Cap16.Top.Mem]
  rw [ConLecheX86.Prove.Cap16.TopInd.hdr_carve _ gh.e gh.i j d hj hd]
  apply SepProp.Entails.antisymm <;> xent

/-! ## The zero path's frame -/

/-- What a call that returns at once does not touch: everything but the callee's return cell. -/
def FrZ {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh : Ghost V) :
    SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Saved t ∗
    ((ConLecheX86.Prove.Store.StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec gh.img ∗
      V.cells t.regs.r14.toBitVec gh.vi ∗
      LitCell t.regs.r14.toBitVec x.lr ∗ EnvCells t.regs.r14.toBitVec gh.e ∗
      PromoTopCell t.regs.r14.toBitVec x.P ∗ ZoneCells t.regs.r14.toBitVec x.pl x.sb ∗
      ScanCell t.regs.r14.toBitVec x.e x.ss ∗ ConLecheX86.Prove.F7.LimitCell t.regs.r14.toBitVec x.lim ∗
      memRegion x.lo ((t.regs.rsp.toBitVec - BitVec.ofNat 64 frame).toNat - 8 - x.lo.toNat) ∗
      ConLecheX86.F2.Flush.Promote.ScratchCells2 t.regs.r15.toBitVec x.pl (scrW x)) ∗ R)

theorem call_mem_zero {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData)
    (gh : Ghost V) (hT : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat) :
    Spat x R ra t gh ⊢
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64) 8 ∗ (emp ∗ FrZ x R ra t gh) := by
  have h40 := rsp40 t.regs.rsp.toBitVec (by omega)
  simp only [Spat, FrZ, ConLecheX86.F2.Prove.Cap16.Top.Mem, ConLecheX86.Prove.F5c.StackCells]
  rw [memRegion_split_below (n := 8) (lo := x.lo) (r := t.regs.rsp.toBitVec - BitVec.ofNat 64 frame)
      (by rw [h40]; omega)]
  xent

theorem ret_mem_zero {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData)
    (gh : Ghost V) (hT : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat) :
    memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64) 8 ∗ (emp ∗ FrZ x R ra t gh) ⊢
      Spat x R ra t gh := by
  have h40 := rsp40 t.regs.rsp.toBitVec (by omega)
  simp only [Spat, FrZ, ConLecheX86.F2.Prove.Cap16.Top.Mem, ConLecheX86.Prove.F5c.StackCells]
  rw [memRegion_split_below (n := 8) (lo := x.lo) (r := t.regs.rsp.toBitVec - BitVec.ofNat 64 frame)
      (by rw [h40]; omega)]
  xent

/-! ## The record is an IND -/

theorem ind_of_kind {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V} (hinv : AtArm x gh) {k0 : Nat}
    {c : CInfoH} (hc : x.fe.base.consts[k0]? = some c) (ho : x.e.off[k0]? = some gh.i)
    (hk : kindOf gh.e.ews gh.i = 4) : ∃ v caps, c = .indInfo v caps := by
  have hrow : gh.V.consts[k0]? = some (mapCv gh.rho c) := by rw [hinv.view_cur k0 gh.i ho rfl, hc]; rfl
  have hka := (crec_at hinv hrow ho).2.2.2.2
  unfold kindOf at hk
  cases c with
  | indInfo v caps => exact ⟨v, caps, rfl⟩
  | axiomInfo v => simp only [mapCv, KindAt] at hka; omega
  | defnInfo v x h => simp only [mapCv, KindAt] at hka; have := hka.1; omega
  | thmInfo v => simp only [mapCv, KindAt] at hka; omega
  | ctorInfo v a b d => simp only [mapCv, KindAt] at hka; have := hka.1; omega
  | recInfo v a b d e => simp only [mapCv, KindAt] at hka; have := hka.1; omega

/-! ## The frames, split off the caller's `R` -/

theorem frl_split {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh : Ghost V)
    (off : Nat) : FrL x R ra t gh off = (((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Saved t ∗
      (ConLecheX86.Prove.Cap16.TopInd.ListHole t.regs.r14.toBitVec gh.e off (u32At gh.e.ews off 0) ∗
        PromoTopCell t.regs.r14.toBitVec x.P ∗
        ((t.regs.r14.toBitVec + BitVec.ofNat 64 O_PROMO_LIMIT) ↦₆₄ BitVec.ofNat 64 x.pl) ∗
        ScanCell t.regs.r14.toBitVec x.e x.ss)) ∗ R) := by
  simp only [FrL]; ac_rfl

theorem frp_split {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh : Ghost V)
    (p : Nat) : FrP x R ra t gh p = (((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Saved t ∗
      (ConLecheX86.Prove.Cap16.TopInd.PHole t.regs.r14.toBitVec gh.e p
          (4 + ConLecheX86.Prove.Cap16.TopInd.tabNF gh.e.ews p) ∗
        PromoTopCell t.regs.r14.toBitVec x.P ∗
        ((t.regs.r14.toBitVec + BitVec.ofNat 64 O_PROMO_LIMIT) ↦₆₄ BitVec.ofNat 64 x.pl) ∗
        ScanCell t.regs.r14.toBitVec x.e x.ss)) ∗ R) := by
  simp only [FrP]; ac_rfl

/-! ## The region -/

theorem ind_region {V : Tables2} (hC : Callees V) (hC0 : Zero74.Callees0 V)
    (hP : ∀ {st : Store} {img : StoreImg2} {vi : V.Img}, V.ok st img vi → PayloadOK2 st img.us)
    (hA : AllStep V) (hCt : CtorsStep V) (hPj : ProjStep V)
    {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote k) : IndRegion V := by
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
  have hwf0 : x.st.WF2 := hinv.scratch.1
  obtain ⟨hrbx, hrbp, hr13, hkin, k0, c, hc, ho⟩ := harm
  have hk4 : kindOf gh.e.ews gh.i = 4 := by simpa [Cut.kinds] using hkin
  obtain ⟨v, caps, rfl⟩ := ind_of_kind hinv hc ho hk4
  have hlim : gh.img.limit = x.pl := hinv.img_limit
  have h40 := rsp40 t.regs.rsp.toBitVec (by omega)
  have hSA40 : StackArea x.lo (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame) :=
    hSA.below (by simp only [frame]; omega)
  have hSA48 : StackArea x.lo (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64) :=
    hSA40.below (n := 8) (by rw [h40]; omega)
  have h48 := rsp48 t.regs.rsp.toBitVec (by omega)
  have hsaZ : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec gh.img := by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hsa
    have hz : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec (zoneImg x) :=
      ⟨a1, a2.within (by simp only [zoneImg, BitVec.sub_self, BitVec.toNat_zero, List.length_take]; omega),
        a3, a4, a5, ConLecheX86.Prove.Store.wr_less a6.1 (by simp only [zoneImg, List.length_take]; omega), a6.2⟩
    exact hz.of_geom hinv.grow.len hinv.grow.tabs hinv.grow.keep
  have hscr : ScratchAcc t.regs.r15.toBitVec gh.img.limit (scrW x) := by
    unfold ScratchAcc; rw [hlim]
    by_cases hpl : x.pl ≤ x.img.us.length
    · refine hsa.2.1.within ?_
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      have := Nat.mod_le (8 * x.pl) (2 ^ 64)
      simp only [scrW, List.length_drop]; omega
    · have e : (scrW x).length = 0 := by simp only [scrW, List.length_drop]; omega
      rw [e]; exact RdOK.zero _
  have hscrP : ScratchAcc t.regs.r15.toBitVec x.pl (scrW x) := by rw [← hlim]; exact hscr
  have hEW : WrOK gh.e.eb (8 * gh.e.ews.length) := (hea.of_geom hinv.geom).1
  have hcr0 := crec_at hinv (row_arm hinv hc ho) ho
  have hi6 : gh.i + 6 ≤ gh.e.ews.length := by have := hcr0.1; have := hinv.rep.et_le; omega
  obtain ⟨hbA, hzA, hlvA, hlnA, h32A⟩ := all_ok hEB hinv hc ho
  have hwlA : WrOK (gh.e.eb + BitVec.ofNat 64 (8 * offAll gh))
      (4 + 4 * (ConLecheX86.Prove.Cap16.TopInd.listHs gh.e.ews (offAll gh)).length) := by
    refine env_within hEW ?_
    rw [ConLecheX86.Prove.Cap16.TopInd.listHs_length _ _ hbA]; omega
  refine wpS_rbx' hrbx ?_
  rw [spat_hdr x R ra t gh (2 * (gh.i + 4)) 32 _ rfl (by omega) (by omega)]
  xrunH hk
  xcallHe (IndZ.listZ_meets hC.list hC0.list0) with (listArgs x gh (offAll gh)) (frame := F)
  case F => exact FrL x R ra t gh (offAll gh)
  case hd => omega
  case hmem =>
    simp only [IndZ.listZ, listC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, SepProp.emp_sepConj]
    xnormt
    rw [hsp, h14, h15]
    refine Entails.trans ?_ (call_mem_list x R ra t gh (offAll gh) hbA hlim (by omega))
    rw [spat_hdr x R ra t gh (2 * (gh.i + 4)) 32 _ rfl (by omega) (by omega)]
    exact Entails.refl _
  case hal =>
    xnormt
    rw [hsp, h40]; omega
  case hdf => xnormt; exact hdf
  case hargs =>
    simp only [IndZ.listZ, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xnormt
    refine ⟨?_, hzA, h32A, hinv.imgok, hinv.vok, hinv.imgok.wf2, ⟨hBR.sb_lt, hsrc⟩, hinv.litres, hinv.scratch,
      hinv.src_agree, ?_, hlvA, hlnA, ⟨hfit.1, ?_⟩, hinv.pads⟩
    · rw [setw_toNat]
      show ((halves gh.e.ews).getD (2 * (gh.i + 4)) 0).toNat = offAll gh
      rw [← ConLecheX86.Prove.Cap16.TopInd.u32_lo]; rfl
    · show gh.img.limit ≤ x.sb
      rw [hlim]; exact hZ.below_scratch
    show x.lo.toNat + needList ≤ _
    rw [hsp, h48, h40]
    simp only [needList, needGo]; omega
  case hacc =>
    simp only [IndZ.listZ, listC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xnormt
    rw [hsp, h14, h15]
    exact ⟨hsaZ, hvacc, hwlA, hSA48, hscr⟩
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
    · exact ends_drop (frl_split x R ra t gh (offAll gh)) hm'
  case hret =>
    intro s1 _
    simp only [IndZ.listZ, listC]
    refine wpS_open4 (fun st1 img1 vi1 hs1 hφ => ?_)
    obtain ⟨hpl1, hok1, hvok1, hva1, hgr1, hlr1, hsc1, hsa1, hdecl1, hnw1, hlen1, hcz1, hpz1⟩ := hφ
    have hLP : ListPost x gh (offAll gh) st1 img1 vi1 hs1 :=
      ⟨hpl1, hok1, hvok1, hgr1, hlr1, hsc1, hsa1, hdecl1, hnw1, hlen1, hcz1, hpz1⟩
    have hinv1 := hA x gh k0 v caps st1 img1 vi1 hs1 hP hwf0 hEB hinv hc ho hLP
    have hva1' : V.acc t.regs.r14.toBitVec vi1 := by
      simpa [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14] using hva1
    have hlen1' : hs1.length = u32At gh.e.ews (offAll gh) 0 := by
      rw [hlen1]; exact ConLecheX86.Prove.Cap16.TopInd.listHs_length _ _ hbA
    refine wpS_conseq (B := Spat x R ra t
      (afterList gh k0 (fun ρ => ConLecheX86.Prove.Cap16.Top.curAll ρ (.indInfo v caps)) (offAll gh)
        st1 img1 vi1 hs1)) ?_ ?_
    · simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj]
      xnormt
      rw [hsp, h14, h15]
      exact ret_mem_list x R ra t gh k0 _ (offAll gh) st1 img1 vi1 hs1 hbA hlen1' hlim (by omega)
    generalize hg1 : afterList gh k0 (fun ρ => ConLecheX86.Prove.Cap16.Top.curAll ρ (.indInfo v caps))
      (offAll gh) st1 img1 vi1 hs1 = gh1
    rw [hg1] at hinv1
    have he1 : gh1.e.eb = gh.e.eb := by rw [← hg1]; rfl
    have hi1 : gh1.i = gh.i := by rw [← hg1]; rfl
    have hws1 : gh1.e.ews.getD gh.i 0 = gh.e.ews.getD gh.i 0 := by
      rw [← hg1]
      have htl := (hinv.tails k0 _ gh.i (row_arm hinv hc ho) ho).2.2.1.1
      exact ConLecheX86.Prove.Cap16.TopInd.word_keep_list (p := offAll gh) htl
        (fun h0 => List.eq_nil_of_length_eq_zero (by
          rw [hlen1', ← ConLecheX86.Prove.Cap16.TopInd.listHs_length _ _ hbA, hzA h0, List.length_nil]))
        (by rw [hlen1']; exact hbA)
    have hsc1 : ScanAt gh1 s := by rw [ScanAt, he1, hi1]; exact hscan
    have hlim1 : gh1.img.limit = x.pl := hinv1.img_limit
    have hsaZ1 : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec gh1.img := by
      rw [← hg1]; exact hsaZ.of_geom hgr1.len hgr1.tabs hgr1.keep
    have hva1'' : V.acc t.regs.r14.toBitVec gh1.vi := by rw [← hg1]; exact hva1'
    have hEW1 : WrOK gh1.e.eb (8 * gh1.e.ews.length) := (hea.of_geom hinv1.geom).1
    have hcr1 := crec_at hinv1 (row_all hinv1 hc (hi1 ▸ ho)) (hi1 ▸ ho)
    have hi61 : gh1.i + 6 ≤ gh1.e.ews.length := by have := hcr1.1; have := hinv1.rep.et_le; omega
    obtain ⟨hbB, hzB, hlvB, hlnB, h32B⟩ := ctors_ok hEB hinv1 hc (hi1 ▸ ho)
    have hwlB : WrOK (gh1.e.eb + BitVec.ofNat 64 (8 * offCtors gh1))
        (4 + 4 * (ConLecheX86.Prove.Cap16.TopInd.listHs gh1.e.ews (offCtors gh1)).length) := by
      refine env_within hEW1 ?_
      rw [ConLecheX86.Prove.Cap16.TopInd.listHs_length _ _ hbB]; omega
    rw [spat_hdr x R ra t gh1 (2 * (gh1.i + 4) + 1) 36 (gh.e.eb + BitVec.ofNat 64 (8 * gh.i))
      (by rw [he1, hi1]) (by omega) (by omega)]
    xrunH hk
    have ho1 : x.e.off[k0]? = some gh1.i := by rw [hi1]; exact ho
    xcallHe (IndZ.listZ_meets hC.list hC0.list0) with (listArgs x gh1 (offCtors gh1)) (frame := F)
    case F => exact FrL x R ra t gh1 (offCtors gh1)
    case hd => omega
    case hmem =>
      simp only [IndZ.listZ, listC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj]
      xnormt
      rw [hsp, h14, h15]
      refine Entails.trans ?_ (call_mem_list x R ra t gh1 (offCtors gh1) hbB hlim1 (by omega))
      rw [spat_hdr x R ra t gh1 (2 * (gh1.i + 4) + 1) 36 (gh.e.eb + BitVec.ofNat 64 (8 * gh.i))
        (by rw [he1, hi1]) (by omega) (by omega)]
      exact Entails.refl _
    case hal =>
      xnormt
      rw [hsp, h40]; omega
    case hdf => first | rfl | (xnormt; rfl) | (xnormt; exact hdf)
    case hargs =>
      simp only [IndZ.listZ, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xnormt
      refine ⟨?_, hzB, h32B, hinv1.imgok, hinv1.vok, hinv1.imgok.wf2, ⟨hBR.sb_lt, hsrc⟩, hinv1.litres, hinv1.scratch,
        hinv1.src_agree, ?_, hlvB, hlnB, ⟨hfit.1, ?_⟩, hinv1.pads⟩
      · rw [setw_toNat]
        show ((halves gh1.e.ews).getD (2 * (gh1.i + 4) + 1) 0).toNat = offCtors gh1
        rw [← ConLecheX86.Prove.Cap16.TopInd.u32_hi]; rfl
      · show gh1.img.limit ≤ x.sb
        rw [hlim1]; exact hZ.below_scratch
      show x.lo.toNat + needList ≤ _
      rw [hsp, h48, h40]
      simp only [needList, needGo]; omega
    case hacc =>
      simp only [IndZ.listZ, listC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xnormt
      rw [hsp, h14, h15]
      exact ⟨hsaZ1, hva1'', hwlB, hSA48,
        by show ScratchAcc t.regs.r15.toBitVec gh1.img.limit (scrW x); rw [hlim1]; exact hscrP⟩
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
      · exact ends_drop (frl_split x R ra t gh1 (offCtors gh1)) hm'
    case hret =>
      intro s2 _
      simp only [IndZ.listZ, listC]
      refine wpS_open4 (fun st2 img2 vi2 hs2 hφ => ?_)
      obtain ⟨hpl2, hok2, hvok2, hva2, hgr2, hlr2, hsc2, hsa2, hdecl2, hnw2, hlen2, hcz2, hpz2⟩ := hφ
      have hLP2 : ListPost x gh1 (offCtors gh1) st2 img2 vi2 hs2 :=
        ⟨hpl2, hok2, hvok2, hgr2, hlr2, hsc2, hsa2, hdecl2, hnw2, hlen2, hcz2, hpz2⟩
      have hinv2 := hCt x gh1 k0 v caps st2 img2 vi2 hs2 hP hwf0 hEB hinv1 hc ho1 hLP2
      have hva2' : V.acc t.regs.r14.toBitVec vi2 := by
        simpa [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14] using hva2
      have hlen2' : hs2.length = u32At gh1.e.ews (offCtors gh1) 0 := by
        rw [hlen2]; exact ConLecheX86.Prove.Cap16.TopInd.listHs_length _ _ hbB
      refine wpS_conseq (B := Spat x R ra t
        (afterList gh1 k0 (fun ρ => ConLecheX86.Prove.Cap16.Top.curCtors ρ (.indInfo v caps)) (offCtors gh1)
          st2 img2 vi2 hs2)) ?_ ?_
      · simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [memRegion_zero, SepProp.emp_sepConj]
        xnormt
        rw [hsp, h14, h15]
        exact ret_mem_list x R ra t gh1 k0 _ (offCtors gh1) st2 img2 vi2 hs2 hbB hlen2' hlim1 (by omega)
      generalize hg2 : afterList gh1 k0 (fun ρ => ConLecheX86.Prove.Cap16.Top.curCtors ρ (.indInfo v caps))
        (offCtors gh1) st2 img2 vi2 hs2 = gh2
      rw [hg2] at hinv2
      have he2 : gh2.e.eb = gh.e.eb := by rw [← hg2]; exact he1
      have hi2 : gh2.i = gh.i := by rw [← hg2]; exact hi1
      have ho2 : x.e.off[k0]? = some gh2.i := by rw [hi2]; exact ho
      have hws2 : gh2.e.ews.getD gh.i 0 = gh.e.ews.getD gh.i 0 := by
        rw [← hws1, ← hg2, ← hi1]
        have htl := (hinv1.tails k0 _ gh1.i (row_all hinv1 hc ho1) ho1).2.2.1.2.1
        exact ConLecheX86.Prove.Cap16.TopInd.word_keep_list (p := offCtors gh1) htl
          (fun h0 => List.eq_nil_of_length_eq_zero (by
            rw [hlen2', ← ConLecheX86.Prove.Cap16.TopInd.listHs_length _ _ hbB, hzB h0, List.length_nil]))
          (by rw [hlen2']; exact hbB)
      have hlim2 : gh2.img.limit = x.pl := hinv2.img_limit
      have hsaZ2 : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec gh2.img := by
        rw [← hg2]; exact hsaZ1.of_geom hgr2.len hgr2.tabs hgr2.keep
      have hva2'' : V.acc t.regs.r14.toBitVec gh2.vi := by rw [← hg2]; exact hva2'
      have hEW2 : WrOK gh2.e.eb (8 * gh2.e.ews.length) := (hea.of_geom hinv2.geom).1
      have hcr2 := crec_at hinv2 (row_ctors hinv2 hc ho2) ho2
      have hi62 : gh2.i + 6 ≤ gh2.e.ews.length := by have := hcr2.1; have := hinv2.rep.et_le; omega
      have hk42 : kindOf gh2.e.ews gh2.i = 4 := by
        rw [hi2]; unfold kindOf; rw [hws2]; exact hk4
      rw [spat_hdr x R ra t gh2 (2 * (gh2.i + 5)) 40 (gh.e.eb + BitVec.ofNat 64 (8 * gh.i))
        (by rw [he2, hi2]) (by omega) (by omega)]
      xrunH hk
      by_cases hz : offTab gh2 = 0
      ·
        xcallHe hC0.proj0 with () (frame := F)
        case F => exact FrZ x R ra t gh2
        case hd => omega
        case hmem =>
          simp only [Zero74.zeroC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [memRegion_zero, SepProp.emp_sepConj]
          xnormt
          try rw [hsp]
          try rw [h14]
          try rw [h15]
          refine Entails.trans ?_ (Entails.trans (call_mem_zero x R ra t gh2 (by omega)) ?_)
          · rw [spat_hdr x R ra t gh2 (2 * (gh2.i + 5)) 40 (gh.e.eb + BitVec.ofNat 64 (8 * gh.i))
              (by rw [he2, hi2]) (by omega) (by omega)]
            exact Entails.refl _
          · first | exact Entails.refl _ | xent
        case hal =>
          xnormt
          rw [hsp, h40]; omega
        case hdf => first | rfl | (xnormt; rfl) | (xnormt; exact hdf)
        case hargs =>
          simp only [Zero74.zeroC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          xnormt
          rw [setw_toNat]
          show ((halves gh2.e.ews).getD (2 * (gh2.i + 5)) 0).toNat = 0
          rw [← ConLecheX86.Prove.Cap16.TopInd.u32_lo]; exact hz
        case hacc => trivial
        case hstk =>
          xnormt
          rw [hsp]
          exact hSA48.guard (by rw [h48, h40]; omega)
        case hend =>
          intro _ _ _ hends
          exact (hends : False).elim
        case hret =>
          intro s3 _
          simp only [Zero74.zeroC]
          refine wpS_conseq (B := Spat x R ra t gh2) ?_ ?_
          · try simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            rw [memRegion_zero, SepProp.emp_sepConj]
            xnormt
            try rw [hsp]
            try rw [h14]
            try rw [h15]
            refine Entails.trans ?_ (ret_mem_zero x R ra t gh2 (by omega))
            first | exact Entails.refl _ | xent
          have hinvF := projZero V x gh2 k0 v caps hwf0 hEB hinv2 hc ho2 hz
          xrunH hk
          xcut Cut.next
          · exact ⟨by xnormt; exact h14, by xnormt; exact h15, by xnormt; exact hsp, rfl, hal, hkept, hargs, hacc⟩
          · refine sat_close_body gh2 ⟨hinvF, ?_, ?_, hva2''⟩ ?_
            · show _ = _
              xnormt
              rw [he2, hi2]; exact hscan
            · refine ⟨?_, ?_, ?_, ?_, k0, _, hc, ho2⟩
              · xnormt
                rw [he2, hi2]
              · xnormt
                rw [hi2, (kind_size_keep hws2).2]; exact hrbp
              · xnormt
                rw [hi2, (kind_size_keep hws2).1]; exact hr13
              · rw [hi2, (kind_size_keep hws2).1, hk4]; simp [Cut.kinds]
            · exact hm
          · show _ < _
            simp only [ConLecheX86.F2.Prove.Cap16.Top.Cut.meas, bytesLeft]
            omega
      ·
        have hfitT := tab_fit hinv2 hc ho2 hk42 hz
        have hlvT := tab_live hEB hinv2 hc ho2 hz
        have hwlT : WrOK (gh2.e.eb + BitVec.ofNat 64 (8 * offTab gh2))
            (16 + 4 * (ConLecheX86.Prove.Cap16.TopInd.tabOf gh2.e.ews (offTab gh2)).bodies.length) := by
          refine env_within hEW2 ?_
          rw [ConLecheX86.Prove.Cap16.TopInd.tabOf_length _ _ hfitT]; omega
        have hbl : (ConLecheX86.Prove.Cap16.TopInd.tabOf gh2.e.ews (offTab gh2)).bodies.length < 2 ^ 32 := by
          rw [ConLecheX86.Prove.Cap16.TopInd.tabOf_length _ _ hfitT]
          exact ConLecheX86.Prove.Cap16.TopInd.u32At_lt _ _ _
        xcallHe hC.proj with (projArgs x gh2 (offTab gh2)) (frame := F)
        case F => exact FrP x R ra t gh2 (offTab gh2)
        case hd => omega
        case hmem =>
          simp only [projC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [memRegion_zero, SepProp.emp_sepConj]
          xnormt
          rw [hsp, h14, h15]
          refine Entails.trans ?_ (call_mem_proj x R ra t gh2 (offTab gh2) hfitT hlim2 (by omega))
          rw [spat_hdr x R ra t gh2 (2 * (gh2.i + 5)) 40 (gh.e.eb + BitVec.ofNat 64 (8 * gh.i))
            (by rw [he2, hi2]) (by omega) (by omega)]
          exact Entails.refl _
        case hal =>
          xnormt
          rw [hsp, h40]; omega
        case hdf => first | rfl | (xnormt; rfl) | (xnormt; exact hdf)
        case hargs =>
          simp only [projC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          xnormt
          refine ⟨?_, hz, ConLecheX86.Prove.Cap16.TopInd.u32At_lt _ _ _, hinv2.imgok, hinv2.vok,
            hinv2.imgok.wf2, ⟨hBR.sb_lt, hsrc⟩, hinv2.litres, hinv2.scratch, hinv2.src_agree, ?_, hlvT, hbl,
            ⟨hfit.1, ?_⟩, hinv2.pads⟩
          · rw [setw_toNat]
            show ((halves gh2.e.ews).getD (2 * (gh2.i + 5)) 0).toNat = offTab gh2
            rw [← ConLecheX86.Prove.Cap16.TopInd.u32_lo]; rfl
          · show gh2.img.limit ≤ x.sb
            rw [hlim2]; exact hZ.below_scratch
          show x.lo.toNat + needProj ≤ _
          rw [hsp, h48, h40]
          simp only [needProj, needKid]; omega
        case hacc =>
          simp only [projC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          xnormt
          rw [hsp, h14, h15]
          exact ⟨hsaZ2, hva2'', hwlT, hSA48,
            by show ScratchAcc t.regs.r15.toBitVec gh2.img.limit (scrW x); rw [hlim2]; exact hscrP⟩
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
          · exact ends_drop (frp_split x R ra t gh2 (offTab gh2)) hm'
        case hret =>
          intro s3 _
          simp only [projC]
          refine wpS_open4 (fun st3 img3 vi3 tab3 hφ => ?_)
          obtain ⟨hpl3, hnp3, hw33, hbl3, hok3, hvok3, hva3, hgr3, hlr3, hsc3, hsa3, hdecl3, hnw3, hcz3, hpz3⟩ :=
            hφ
          have hPP : ProjPost x gh2 (offTab gh2) st3 img3 vi3 tab3 :=
            ⟨hpl3, hnp3, hw33, hbl3, hok3, hvok3, hgr3, hlr3, hsc3, hsa3, hdecl3, hnw3, hcz3, hpz3⟩
          have hinvF := hPj x gh2 k0 v caps st3 img3 vi3 tab3 hP hwf0 hEB hinv2 hc ho2 hz hPP
          have hva3' : V.acc t.regs.r14.toBitVec vi3 := by
            simpa [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14] using hva3
          have hlen3 : tab3.bodies.length = ConLecheX86.Prove.Cap16.TopInd.tabNF gh2.e.ews (offTab gh2) := by
            rw [hbl3]; exact ConLecheX86.Prove.Cap16.TopInd.tabOf_length _ _ hfitT
          refine wpS_conseq (B := Spat x R ra t
            (afterProj x gh2 k0 (.indInfo v caps) (offTab gh2) st3 img3 vi3 tab3)) ?_ ?_
          · simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            rw [memRegion_zero, SepProp.emp_sepConj]
            xnormt
            rw [hsp, h14, h15]
            exact ret_mem_proj x R ra t gh2 k0 _ (offTab gh2) st3 img3 vi3 tab3 hfitT hlen3 hlim2 (by omega)
          generalize hg3 : afterProj x gh2 k0 (.indInfo v caps) (offTab gh2) st3 img3 vi3 tab3 = ghF
          rw [hg3] at hinvF
          have heF : ghF.e.eb = gh.e.eb := by rw [← hg3]; exact he2
          have hiF : ghF.i = gh.i := by rw [← hg3]; exact hi2
          have hoF : x.e.off[k0]? = some ghF.i := by rw [hiF]; exact ho
          have hwsF : ghF.e.ews.getD gh.i 0 = gh.e.ews.getD gh.i 0 := by
            rw [← hws2, ← hg3, ← hi2]
            have htl := (hinv2.tails k0 _ gh2.i (row_ctors hinv2 hc ho2) ho2).2.2.1.2.2 hz
            exact ConLecheX86.Prove.Cap16.TopInd.word_keep_tab (c := offTab gh2) htl hz
              (by rw [ConLecheX86.Prove.Cap16.TopInd.projHalves_length, hlen3]; omega)
          have hvaF : V.acc t.regs.r14.toBitVec ghF.vi := by rw [← hg3]; exact hva3'
          xrunH hk
          xcut Cut.next
          · exact ⟨by xnormt; exact h14, by xnormt; exact h15, by xnormt; exact hsp, rfl, hal, hkept, hargs, hacc⟩
          · refine sat_close_body ghF ⟨hinvF, ?_, ?_, hvaF⟩ ?_
            · show _ = _
              xnormt
              rw [heF, hiF]; exact hscan
            · refine ⟨?_, ?_, ?_, ?_, k0, _, hc, hoF⟩
              · xnormt
                rw [heF, hiF]
              · xnormt
                rw [hiF, (kind_size_keep hwsF).2]; exact hrbp
              · xnormt
                rw [hiF, (kind_size_keep hwsF).1]; exact hr13
              · rw [hiF, (kind_size_keep hwsF).1, hk4]; simp [Cut.kinds]
            · exact hm
          · show _ < _
            simp only [ConLecheX86.F2.Prove.Cap16.Top.Cut.meas, bytesLeft]
            omega

end ConLecheX86.F2.Prove.Cap16.TopInd
