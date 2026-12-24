import ConLecheX86.FlushCone.Cap16.TopRecRegion
import ConLecheX86.FlushCone.Cap16.RecRegionMem
import ConLecheX86.F2.FlushCone.Cap16.RecRegionMem
import ConLecheX86.FlushCone.Cap16.PromoteArea
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.F2.FlushCone.Cap16.PromoteZero

import ConLecheX86.F2.FlushCone.Cap16.PromoteCode2
import ConLecheX86.F2.FlushCone.Cap16.PromoteArea
import ConLecheX86.F2.FlushCone.Cap16.PromoteTopTable
import ConLecheX86.F2.FlushCone.Cap16.PartTopValue
import ConLecheX86.F2.FlushCone.Cap16.PromoteRecFireMain
import ConLecheX86.F2.Flush.PromoteGo2
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom EnvAcc CRecOK crecSize kindOf KindAt u32At)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.F2.Prove.Cap16.RecRegion118
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.RecRegion118

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame
open_if_ns ConLecheX86.F2.Prove.Cap16.Top ConLecheX86.F2.Prove.Cap16.EnvFrame ConLecheX86.F2.Prove.Cap16.TopValue ConLecheX86.F2.Prove.Cap16.EnvGate ConLecheX86.F2.Prove.Cap16.GoLeafArms
open_if_ns ConLecheX86.F2.Prove.Cap16
open ConLecheX86.Prove.Cap16.RecInv ConLecheX86.Prove.Cap16.RecMem
open_if_ns ConLecheX86.F2.Prove.Cap16.RecInv
open ConLecheX86.Prove.Cap16.TopValue (rsp40 rsp48)
open ConLecheX86.F2.Prove.Cap16.TopValue (Spat wpS_body sat_close_body)

variable [XHost]

/-! ## Small facts -/

/-! ## The region -/

set_option maxHeartbeats 16000000 in
/-- **The region of `cap_promote__rec`**, for every table family `V` with the seven callees, the zero path of
`cap_promote_rules` and `hP`, and every placement of the 648-repaired text. -/
theorem rec_region {V : Tables2} (hC : Callees V) (hC0 : Zero74.Callees0 V)
    (hP : ∀ {st : Store} {img : StoreImg2} {vi : V.Img}, V.ok st img vi → PayloadOK2 st img.us)
    {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote k) : RecRegion V := by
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
  refine wpS_body (fun gh ⟨hinv, hscan, harm, hvacc⟩ => ?_)
  obtain ⟨hrbx, hrbp, hr13, hkin, k0, c, hc, ho⟩ := harm
  have hk6 : kindOf gh.e.ews gh.i = 6 := by simpa [Cut.kinds] using hkin
  obtain ⟨v, mI, rP, isK, rs, rfl⟩ := rec_of_kind hinv hc ho hk6
  have hf := rec_facts hinv hc ho
  obtain ⟨hcrec, htl, hfa, hfl, hTl⟩ := arm_rec hinv hc ho
  have hlim : gh.img.limit = x.pl := hinv.img_limit
  have h40 := rsp40 t.regs.rsp.toBitVec (by omega)
  have hSA40 : StackArea x.lo (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame) :=
    hSA.below (by simp only [frame]; omega)
  have hSA48 : StackArea x.lo (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64) :=
    hSA40.below (n := 8) (by rw [h40]; omega)
  have h48 := rsp48 t.regs.rsp.toBitVec (by omega)
  have hsaZ : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec gh.img := by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hsa
    have hz : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec (ConLecheX86.F2.Prove.Cap16.Top.zoneImg x) :=
      ⟨a1, a2.within (by simp only [ConLecheX86.F2.Prove.Cap16.Top.zoneImg, BitVec.sub_self, BitVec.toNat_zero, List.length_take]; omega),
        a3, a4, a5, ConLecheX86.Prove.Store.wr_less a6.1 (by simp only [Top.zoneImg, List.length_take]; omega), a6.2⟩
    exact hz.of_geom hinv.grow.len hinv.grow.tabs hinv.grow.keep
  have hscr : ScratchAcc t.regs.r15.toBitVec gh.img.limit (ConLecheX86.F2.Prove.Cap16.Top.scrW x) := by
    unfold ScratchAcc; rw [hlim]
    by_cases hpl : x.pl ≤ x.img.us.length
    · refine hsa.2.1.within ?_
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      have := Nat.mod_le (8 * x.pl) (2 ^ 64)
      simp only [ConLecheX86.F2.Prove.Cap16.Top.scrW, List.length_drop]; omega
    · have e : (ConLecheX86.F2.Prove.Cap16.Top.scrW x).length = 0 := by simp only [ConLecheX86.F2.Prove.Cap16.Top.scrW, List.length_drop]; omega
      rw [e]; exact RdOK.zero _
  have hgo : gh.e.off[k0]? = some gh.i := by rw [hinv.off]; exact ho
  have hTE := tile_le_et hinv.rep hgo
  have hfits : gh.e.eb.toNat + 8 * (gh.i + crecSize gh.e.ews gh.i) < 2 ^ 64 := by
    have h1 := hEB.env_fits
    have h2 := hinv.et
    have h3 := hinv.geom.1
    rw [h3]; omega
  have hs32 : crecSize gh.e.ews gh.i < 2 ^ 32 := fld32_lt _ _
  have hWE : WrOK gh.e.eb (8 * gh.e.ews.length) := (hea.of_geom hinv.geom).1
  have h6 := hf.size6
  have hfi := hf.fits
  have h5 : gh.i + 5 ≤ gh.e.ews.length := by omega
  have hR36 : RdOK (s.regs.rbx.toBitVec + 36#64) 4 := by
    rw [hrbx]
    refine RdOK.within_wr hWE ?_
    rw [BitVec.add_assoc, BitVec.add_comm gh.e.eb, BitVec.add_sub_cancel, BitVec.ofNat_add_ofNat,
      BitVec.toNat_ofNat]
    have := Nat.mod_le (8 * gh.i + 36) (2 ^ 64)
    omega
  have hR32 : RdOK (s.regs.rbx.toBitVec + 32#64) 4 := by
    rw [hrbx]
    refine RdOK.within_wr hWE ?_
    rw [BitVec.add_assoc, BitVec.add_comm gh.e.eb, BitVec.add_sub_cancel, BitVec.ofNat_add_ofNat,
      BitVec.toNat_ofNat]
    have := Nat.mod_le (8 * gh.i + 32) (2 ^ 64)
    omega
  have hp36 : ((halves gh.e.ews).getD (2 * (gh.i + 4) + 1) 0).toNat = pOf gh.e.ews gh.i :=
    (half_hi gh.e.ews (gh.i + 4)).symm
  have hn32 : ((halves gh.e.ews).getD (2 * (gh.i + 4)) 0).toNat = nOf gh.e.ews gh.i :=
    (half_lo gh.e.ews (gh.i + 4)).symm
  have hp32 : pOf gh.e.ews gh.i < 2 ^ 32 := fld32_lt _ _
  have hnl32 : nOf gh.e.ews gh.i < 2 ^ 32 := fld32_lt _ _
  have hfl32 := fireFrom_lens ((halves gh.e.ews).drop (2 * (pOf gh.e.ews gh.i + 2 * nOf gh.e.ews gh.i)))
  have hnrs : nOf gh.e.ews gh.i = rs.length := hf.len
  refine wpS_ent' (read_out x R ra t gh s.regs.rbx.toBitVec hrbx h5) ?_
  generalize hv36 : (halves gh.e.ews).getD (2 * (gh.i + 4) + 1) 0 = v36 at hp36 ⊢
  generalize hv32 : (halves gh.e.ews).getD (2 * (gh.i + 4)) 0 = v32 at hn32 ⊢
  xrun hk
  by_cases hp0 : pOf gh.e.ews gh.i = 0
  ·
    have hrs0 : rs = [] := rs_nil_of_p0 hinv hc ho hp0
    subst hrs0
    xcallHe hC0.rules0 with () (frame := Fz)
    case Fz => exact FrZ x R ra t gh
    case hd => omega
    case hmem =>
      simp only [Zero74.zeroC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, SepProp.emp_sepConj]
      xnormt
      rw [hsp, ← hv36, ← hv32]
      first
        | exact entails_trans (read_in x R ra t gh s.regs.rbx.toBitVec hrbx h5)
            (call_memZ x R ra t gh (by omega))
        | exact entails_trans (read_in x R ra t gh s.regs.rbx.toBitVec hrbx h5)
            (entails_trans (call_memZ x R ra t gh (by omega)) (by xent))
    case hal =>
      xnormt
      rw [hsp, h40]; omega
    case hdf => xnormt; exact hdf
    case hargs =>
      simp only [Zero74.zeroC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xnormt
      first
        | exact ((toNat_zext v36).trans hp36).trans hp0
        | exact hp36.trans hp0
        | (simp only [BitVec.toNat_setWidth]; rw [Nat.mod_eq_of_lt (by omega), hp36]; exact hp0)
    case hacc => trivial
    case hstk =>
      xnormt
      rw [hsp]
      exact hSA48.guard (by rw [h48, h40]; omega)
    case hend =>
      intro ra' a' s' hends hm'
      exact False.elim hends
    case hret =>
      intro s' _
      simp only [Zero74.zeroC]
      have hinv' := rec_inv_empty hP hEB hinv hc ho (st' := gh.st) (img' := gh.img) (vi' := gh.vi)
        ConLecheX86.F2.Prove.Cap16.PromotedList.nil hinv.imgok hinv.vok (Grow2.refl _) hinv.litres hinv.scratch hinv.src_agree rfl
        (fun hh v h1 h2 => by rw [h1] at h2; cases h2)
        (ConLecheX86.F2.Prove.Cap16.GoLeafArms.cacheZero_refl gh.st gh.img.us) hinv.pads
      xrun hk
      xcut Cut.next
      · exact ⟨by xnormt; exact h14, by xnormt; exact h15, by xnormt; exact hsp, rfl, hal, hkept, hargs, hacc⟩
      · refine sat_close_body (ConLecheX86.F2.Prove.Cap16.RecInv.afterR gh k0 (.recInfo v mI rP isK []) gh.st gh.img gh.vi [] [] gh.e.ews)
          ⟨hinv', ?_, ?_, ?_⟩ ?_
        · show _ = _
          xnormt
          simpa [ConLecheX86.F2.Prove.Cap16.Top.ScanAt, ConLecheX86.F2.Prove.Cap16.RecInv.afterR] using hscan
        · refine ⟨?_, ?_, ?_, ?_, k0, _, hc, ho⟩
          · xnormt; simpa [ConLecheX86.F2.Prove.Cap16.RecInv.afterR] using hrbx
          · xnormt; simpa [ConLecheX86.F2.Prove.Cap16.RecInv.afterR] using hrbp
          · xnormt; simpa [ConLecheX86.F2.Prove.Cap16.RecInv.afterR] using hr13
          · simp [ConLecheX86.F2.Prove.Cap16.RecInv.afterR, Cut.kinds, hk6]
        · simpa [ConLecheX86.F2.Prove.Cap16.RecInv.afterR] using hvacc
        · simp only [hsp, h14, h15] at hm
          first
            | exact Satisfies.mono (ret_memZ x R ra t gh _ rfl rfl rfl (by omega)) hm
            | exact Satisfies.mono (entails_trans (by xent)
                (ret_memZ x R ra t gh _ rfl rfl rfl (by omega))) hm
      · show _ < _
        simp only [ConLecheX86.F2.Prove.Cap16.Top.Cut.meas, ConLecheX86.F2.Prove.Cap16.Top.bytesLeft]
        omega
  ·
    have hpe : pOf gh.e.ews gh.i ≤ gh.i + crecSize gh.e.ews gh.i := hf.pend hp0
    by_cases hwk : FireWalked gh.e.ews gh.i
    ·
      obtain ⟨hl2, hlen⟩ := walk_len hf hwk
      have hp6 := walk_p6 hf hwk
      obtain ⟨hx, hRL, hpad⟩ := run_eq gh.e.ews _ _ hl2 hlen
      have hfo := length_fire_old gh.e.ews _ _ hl2 hlen
      have hfu := span_le_run (fireOf gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).1
        (fireOf gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).2.1 hpad
      have hHF : (rA x gh).hasFire := by
        show ((gh.e.eb + BitVec.ofNat 64 (8 * pOf gh.e.ews gh.i +
            16 * (rulesAt gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).length)).ult
          (gh.e.eb + BitVec.ofNat 64 (8 * (gh.i + crecSize gh.e.ews gh.i))) = true)
        rw [hRL, hnrs]
        exact (hasFire_iff gh.e.eb hf hfits hp0 hpe).mpr hwk
      have hE : EnvCells t.regs.r14.toBitVec gh.e =
          (((t.regs.r14.toBitVec + 1248#64) ↦₆₄ gh.e.eb) ∗
            ((RuleCells ((rA x gh).eb + BitVec.ofNat 64 (8 * (rA x gh).off)) (rA x gh).rs ∗
                FireCells (rA x gh).fireAt (rA x gh).fire) ∗
              (EnvHoleB t.regs.r14.toBitVec gh.e (2 * pOf gh.e.ews gh.i)
                  (recLen gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)) ∗
                ConLecheX86.Prove.Store.pointsToWords32
                  (gh.e.eb + BitVec.ofNat 64 (8 * pOf gh.e.ews gh.i + 16 * nOf gh.e.ews gh.i +
                    (8 + 4 * (fireOf gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).1.lev.length)))
                  (fireOf gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).2.1))) := by
        simp only [RulesArgs.fireAt, rA]
        rw [hRL]
        exact split_fire _ gh.e _ _ hl2 hlen
      have hwr : WrOK ((rA x gh).eb + BitVec.ofNat 64 (8 * (rA x gh).off))
          (16 * (rA x gh).rs.length + (rA x gh).fire.span) := by
        simp only [rA]
        refine WrOK.within hWE ?_
        rw [BitVec.add_comm gh.e.eb, BitVec.add_sub_cancel, BitVec.toNat_ofNat, hRL]
        have := Nat.mod_le (8 * pOf gh.e.ews gh.i) (2 ^ 64)
        have hrl : recLen gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i) =
          4 * nOf gh.e.ews gh.i + (fireOf gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).2.2 := rfl
        omega
      have hlive := rules_live hEB hinv hc ho (by omega)
      have h2fb : 2 * fireBase gh.e.ews gh.i + 2 ≤ 2 * gh.e.ews.length := by
        rw [fireBase_eq]; omega
      have hflive := fire_live hZ.wf hfl hk6 hwk h2fb
      xcallHe hC.rules with (rA x gh) (frame := Fw)
      case Fw =>
        exact FrR x R ra t
            (EnvHoleB t.regs.r14.toBitVec gh.e (2 * pOf gh.e.ews gh.i)
                (recLen gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)) ∗
              ConLecheX86.Prove.Store.pointsToWords32
                (gh.e.eb + BitVec.ofNat 64 (8 * pOf gh.e.ews gh.i + 16 * nOf gh.e.ews gh.i +
                  (8 + 4 * (fireOf gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).1.lev.length)))
                (fireOf gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).2.1)
      case hd => omega
      case hmem =>
        simp only [rulesC, if_pos hHF, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [memRegion_zero, SepProp.emp_sepConj]
        xnormt
        rw [hsp, h14, h15, ← hv36, ← hv32]
        first
          | exact entails_trans (read_in x R ra t gh s.regs.rbx.toBitVec hrbx h5)
              (call_memR x R ra t gh _ _ hE hlim (by omega))
          | exact entails_trans (read_in x R ra t gh s.regs.rbx.toBitVec hrbx h5)
              (entails_trans (call_memR x R ra t gh _ _ hE hlim (by omega)) (by xent))
      case hal =>
        xnormt
        rw [hsp, h40]; omega
      case hdf => xnormt; exact hdf
      case hargs =>
        simp only [rulesC, if_pos hHF, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        xnormt
        refine ⟨?_, hp0, hp32, ?_, ?_, hinv.imgok, hinv.vok, hinv.imgok.wf2, ⟨hBR.sb_lt, hsrc⟩, hinv.litres,
          hinv.scratch, hinv.src_agree, ?_, ?_, ?_, hfl32.1, hfl32.2, ⟨hfit.1, ?_⟩, hinv.pads⟩
        · first
            | exact (toNat_zext v36).trans hp36
            | exact hp36
            | (simp only [BitVec.toNat_setWidth]; rw [Nat.mod_eq_of_lt (by omega)]; exact hp36)
        · first
            | exact ((toNat_zext v32).trans hn32).trans hRL.symm
            | exact hn32.trans hRL.symm
            | (simp only [BitVec.toNat_setWidth]; rw [Nat.mod_eq_of_lt (by omega), hn32]; exact hRL.symm)
        · first
            | (exact rdx_end _ _ _ _ _ hrbp hs32 hrbx)
        · show gh.img.limit ≤ x.sb
          rw [hlim]; exact hZ.below_scratch
        · intro u hu hsb
          rcases List.mem_append.mp hu with hu | hu
          · have h := hlive u hu hsb
            exact ⟨top_of_some hZ.wf h, h⟩
          · exact hflive u hu hsb
        · show (rulesAt gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).length < 2 ^ 32
          rw [hRL]; exact hnl32
        · show x.lo.toNat + needRules ≤ _
          rw [hsp, h48, h40]
          simp only [needRules, needFire, needKid]; omega
      case hacc =>
        simp only [rulesC, if_pos hHF, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        xnormt
        rw [hsp, h14, h15]
        exact ⟨hsaZ, hvacc, hwr, hSA48, hscr⟩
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
        · have e : (FrR x R ra t (EnvHoleB t.regs.r14.toBitVec gh.e (2 * pOf gh.e.ews gh.i)
                (recLen gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)) ∗
              ConLecheX86.Prove.Store.pointsToWords32
                (gh.e.eb + BitVec.ofNat 64 (8 * pOf gh.e.ews gh.i + 16 * nOf gh.e.ews gh.i +
                  (8 + 4 * (fireOf gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).1.lev.length)))
                (fireOf gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).2.1)) =
              ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Saved t ∗
                ((EnvHoleB t.regs.r14.toBitVec gh.e (2 * pOf gh.e.ews gh.i)
                  (recLen gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)) ∗
                  ConLecheX86.Prove.Store.pointsToWords32
                    (gh.e.eb + BitVec.ofNat 64 (8 * pOf gh.e.ews gh.i + 16 * nOf gh.e.ews gh.i +
                      (8 + 4 * (fireOf gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).1.lev.length)))
                    (fireOf gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).2.1) ∗
                  PromoTopCell t.regs.r14.toBitVec x.P ∗
                  ((t.regs.r14.toBitVec + BitVec.ofNat 64 O_PROMO_LIMIT) ↦₆₄ BitVec.ofNat 64 x.pl) ∗
                  ScanCell t.regs.r14.toBitVec x.e x.ss)) ∗ R := by
            simp only [FrR]; ac_rfl
          rw [e, ← sepConj_assoc] at hm'
          exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm'
      case hret =>
        intro s' _
        simp only [rulesC, if_pos hHF]
        refine wpS_open5 (fun st' img' vi' rs' fi' hφ => ?_)
        obtain ⟨hpl, hnf, hfo', ⟨hkd, hlv, hpn⟩, hn', hok', hvok', hva', hgr', hlr', hsc', hsa', hdecl', hnw', hcz', hpz'⟩ := hφ
        have hn : rs'.length = nOf gh.e.ews gh.i := hn'.trans hRL
        have hinv' := rec_inv_fire hP hEB hZ.below_scratch hinv hc ho hwk hn hkd hlv hpn hnf hfo' hpl
          hok' hvok' hgr' hlr' hsc' hsa' hdecl' hnw' hcz' hpz'
        have hrr := length_recRun gh.e.ews _ _ hl2 hlen rs' fi' hn hlv hpn hkd
        obtain ⟨hsz, hkd'⟩ := size_kind_out gh.e.ews gh.i (2 * pOf gh.e.ews gh.i)
          (recRun gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i) rs' fi') (by omega) (by omega)
        have hE' : (((t.regs.r14.toBitVec + 1248#64) ↦₆₄ gh.e.eb) ∗
            ((RuleCells ((rA x gh).eb + BitVec.ofNat 64 (8 * (rA x gh).off)) rs' ∗
                FireCells (rA x gh).fireAt fi') ∗
              (EnvHoleB t.regs.r14.toBitVec gh.e (2 * pOf gh.e.ews gh.i)
                  (recLen gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)) ∗
                ConLecheX86.Prove.Store.pointsToWords32
                  (gh.e.eb + BitVec.ofNat 64 (8 * pOf gh.e.ews gh.i + 16 * nOf gh.e.ews gh.i +
                    (8 + 4 * (fireOf gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).1.lev.length)))
                  (fireOf gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).2.1))) =
            EnvCells t.regs.r14.toBitVec (ConLecheX86.F2.Prove.Cap16.RecInv.afterR gh k0 (.recInfo v mI rP isK rs) st' img' vi'
              (fireHs gh.e.ews gh.i) (ruleHs rs' ++ fi'.hs)
              (setHalves gh.e.ews (2 * pOf gh.e.ews gh.i)
                (recRun gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i) rs' fi'))).e := by
          show _ = EnvCells t.regs.r14.toBitVec (gh.e.setHalves (2 * pOf gh.e.ews gh.i)
            (recRun gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i) rs' fi'))
          simp only [RulesArgs.fireAt, rA]
          rw [hRL]
          exact fill_fire _ gh.e _ _ hl2 hlen rs' fi' hn hlv hpn hkd
        xrun hk
        xcut Cut.next
        · exact ⟨by xnormt; exact h14, by xnormt; exact h15, by xnormt; exact hsp, rfl, hal, hkept, hargs, hacc⟩
        · refine sat_close_body (ConLecheX86.F2.Prove.Cap16.RecInv.afterR gh k0 (.recInfo v mI rP isK rs) st' img' vi'
              (fireHs gh.e.ews gh.i) (ruleHs rs' ++ fi'.hs)
              (setHalves gh.e.ews (2 * pOf gh.e.ews gh.i)
                (recRun gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i) rs' fi')))
            ⟨hinv', ?_, ?_, ?_⟩ ?_
          · show _ = _
            xnormt
            simpa [ConLecheX86.F2.Prove.Cap16.Top.ScanAt, ConLecheX86.F2.Prove.Cap16.RecInv.afterR] using hscan
          · refine ⟨?_, ?_, ?_, ?_, k0, _, hc, ho⟩
            · xnormt; simpa [ConLecheX86.F2.Prove.Cap16.RecInv.afterR] using hrbx
            · xnormt; simp only [ConLecheX86.F2.Prove.Cap16.RecInv.afterR]; rw [hsz]; exact hrbp
            · xnormt; simp only [ConLecheX86.F2.Prove.Cap16.RecInv.afterR]; rw [hkd']; exact hr13
            · simp only [ConLecheX86.F2.Prove.Cap16.RecInv.afterR]; rw [hkd', hk6]; simp [Cut.kinds]
          · simpa [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, ConLecheX86.F2.Prove.Cap16.RecInv.afterR] using hva'
          · simp only [hsp, h14, h15] at hm
            first
              | exact Satisfies.mono (ret_memR x R ra t gh _ _ _ img' vi' hE' rfl rfl hlim (by omega)) hm
              | exact Satisfies.mono (entails_trans (by xent)
                  (ret_memR x R ra t gh _ _ _ img' vi' hE' rfl rfl hlim (by omega))) hm
        · show _ < _
          simp only [ConLecheX86.F2.Prove.Cap16.Top.Cut.meas, ConLecheX86.F2.Prove.Cap16.Top.bytesLeft]
          omega
    · have hHF : ¬ (rA x gh).hasFire := by
        intro h
        apply hwk
        have h' : ((gh.e.eb + BitVec.ofNat 64 (8 * pOf gh.e.ews gh.i +
            16 * (rulesAt gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).length)).ult
          (gh.e.eb + BitVec.ofNat 64 (8 * (gh.i + crecSize gh.e.ews gh.i))) = true) := h
        rcases Nat.eq_zero_or_pos (nOf gh.e.ews gh.i) with hn0 | hpos
        · have hRL : (rulesAt gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).length = rs.length := by
            rw [← hnrs, hn0]; exact (rulesFrom_spec _ 0 (by omega)).2
          rw [hRL] at h'
          exact (hasFire_iff gh.e.eb hf hfits hp0 hpe).mp h'
        · obtain ⟨hr2, -⟩ := rules_len hf (by omega)
          have hRL := (rules_eq gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i) hr2).2
          rw [hRL, hnrs] at h'
          exact (hasFire_iff gh.e.eb hf hfits hp0 hpe).mp h'
      rcases Nat.eq_zero_or_pos (nOf gh.e.ews gh.i) with hn0 | hpos
      ·
        have hrs0 : rs = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hrs0
        have hnil : rulesAt gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i) = [] := by
          rw [hn0]; exact List.eq_nil_of_length_eq_zero (rulesFrom_spec _ 0 (by omega)).2
        have hE : EnvCells t.regs.r14.toBitVec gh.e =
            (((t.regs.r14.toBitVec + 1248#64) ↦₆₄ gh.e.eb) ∗
              (RuleCells ((rA x gh).eb + BitVec.ofNat 64 (8 * (rA x gh).off)) (rA x gh).rs ∗
                (EnvRestB t.regs.r14.toBitVec gh.e ∗ (gh.e.eb ↦₆₄* gh.e.ews)))) := by
          rw [split_none]
          simp only [rA]
          rw [hnil]
          simp only [RuleCells, SepProp.emp_sepConj]
        have hwr : WrOK ((rA x gh).eb + BitVec.ofNat 64 (8 * (rA x gh).off))
            (16 * (rA x gh).rs.length + 0) := by
          simp only [rA]
          rw [hnil]
          refine WrOK.within hWE ?_
          rw [BitVec.add_comm gh.e.eb, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
          have := Nat.mod_le (8 * pOf gh.e.ews gh.i) (2 ^ 64)
          simp only [List.length_nil]
          omega
        have hlive := rules_live hEB hinv hc ho (by omega)
        xcallHe hC.rules with (rA x gh) (frame := F0)
        case F0 =>
          exact FrR x R ra t (EnvRestB t.regs.r14.toBitVec gh.e ∗ (gh.e.eb ↦₆₄* gh.e.ews))
        case hd => omega
        case hmem =>
          simp only [rulesC, if_neg hHF, sepConj_emp, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [memRegion_zero, SepProp.emp_sepConj]
          xnormt
          rw [hsp, h14, h15, ← hv36, ← hv32]
          first
            | exact entails_trans (read_in x R ra t gh s.regs.rbx.toBitVec hrbx h5)
                (call_memR x R ra t gh _ _ hE hlim (by omega))
            | exact entails_trans (read_in x R ra t gh s.regs.rbx.toBitVec hrbx h5)
                (entails_trans (call_memR x R ra t gh _ _ hE hlim (by omega)) (by xent))
        case hal =>
          xnormt
          rw [hsp, h40]; omega
        case hdf => xnormt; exact hdf
        case hargs =>
          simp only [rulesC, if_neg hHF, sepConj_emp, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          xnormt
          refine ⟨?_, hp0, hp32, ?_, ?_, hinv.imgok, hinv.vok, hinv.imgok.wf2, ⟨hBR.sb_lt, hsrc⟩, hinv.litres,
            hinv.scratch, hinv.src_agree, ?_, ?_, ?_, hfl32.1, hfl32.2, ⟨hfit.1, ?_⟩, hinv.pads⟩
          · first
              | exact (toNat_zext v36).trans hp36
              | exact hp36
              | (simp only [BitVec.toNat_setWidth]; rw [Nat.mod_eq_of_lt (by omega)]; exact hp36)
          · have hz : nOf gh.e.ews gh.i = (rulesAt gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).length := by
              rw [hnil]; exact hn0
            first
              | exact ((toNat_zext v32).trans hn32).trans hz
              | exact hn32.trans hz
              | (simp only [BitVec.toNat_setWidth]; rw [Nat.mod_eq_of_lt (by omega), hn32]; exact hz)
          · first
              | (exact rdx_end _ _ _ _ _ hrbp hs32 hrbx)
          · show gh.img.limit ≤ x.sb
            rw [hlim]; exact hZ.below_scratch
          · intro u hu hsb
            rcases List.mem_append.mp hu with hu | hu
            · have h := hlive u hu hsb
              exact ⟨top_of_some hZ.wf h, h⟩
            · simp at hu
          · show (rulesAt gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).length < 2 ^ 32
            rw [hnil]; simp
          · show x.lo.toNat + needRules ≤ _
            rw [hsp, h48, h40]
            simp only [needRules, needFire, needKid]; omega
        case hacc =>
          simp only [rulesC, if_neg hHF, sepConj_emp, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          xnormt
          rw [hsp, h14, h15]
          exact ⟨hsaZ, hvacc, hwr, hSA48, hscr⟩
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
          · have e : (FrR x R ra t (EnvRestB t.regs.r14.toBitVec gh.e ∗ (gh.e.eb ↦₆₄* gh.e.ews))) =
                ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Saved t ∗
                  ((EnvRestB t.regs.r14.toBitVec gh.e ∗ (gh.e.eb ↦₆₄* gh.e.ews)) ∗
                    PromoTopCell t.regs.r14.toBitVec x.P ∗
                    ((t.regs.r14.toBitVec + BitVec.ofNat 64 O_PROMO_LIMIT) ↦₆₄ BitVec.ofNat 64 x.pl) ∗
                    ScanCell t.regs.r14.toBitVec x.e x.ss)) ∗ R := by
              simp only [FrR]; ac_rfl
            rw [e, ← sepConj_assoc] at hm'
            exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm'
        case hret =>
          intro s' _
          simp only [rulesC, if_neg hHF, sepConj_emp]
          refine wpS_open5 (fun st' img' vi' rs' fi' hφ => ?_)
          obtain ⟨hpl, hnf, hfo', hfe, hn', hok', hvok', hva', hgr', hlr', hsc', hsa', hdecl', hnw', hcz', hpz'⟩ := hφ
          have hrs' : rs' = [] := by
            apply List.eq_nil_of_length_eq_zero
            rw [hn']; show (rulesAt gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).length = 0
            simp [hnil]
          subst hrs'
          have hpl' : PromotedList x.sb x.st gh.st st' [] [] := by
            have h := hpl
            simp only [rA, hnil, List.append_nil] at h
            exact h
          have hinv' := rec_inv_empty hP hEB hinv hc ho hpl' hok' hvok' hgr' hlr' hsc' hsa' hdecl' hnw' hcz' hpz'
          have hE' : (((t.regs.r14.toBitVec + 1248#64) ↦₆₄ gh.e.eb) ∗
              (RuleCells ((rA x gh).eb + BitVec.ofNat 64 (8 * (rA x gh).off)) [] ∗
                (EnvRestB t.regs.r14.toBitVec gh.e ∗ (gh.e.eb ↦₆₄* gh.e.ews)))) =
              EnvCells t.regs.r14.toBitVec
                (ConLecheX86.F2.Prove.Cap16.RecInv.afterR gh k0 (.recInfo v mI rP isK []) st' img' vi' [] [] gh.e.ews).e := by
            show _ = EnvCells t.regs.r14.toBitVec gh.e
            rw [split_none]
            simp only [RuleCells, SepProp.emp_sepConj]
          xrun hk
          xcut Cut.next
          · exact ⟨by xnormt; exact h14, by xnormt; exact h15, by xnormt; exact hsp, rfl, hal, hkept, hargs, hacc⟩
          · refine sat_close_body (ConLecheX86.F2.Prove.Cap16.RecInv.afterR gh k0 (.recInfo v mI rP isK []) st' img' vi' [] [] gh.e.ews)
              ⟨hinv', ?_, ?_, ?_⟩ ?_
            · show _ = _
              xnormt
              simpa [ConLecheX86.F2.Prove.Cap16.Top.ScanAt, ConLecheX86.F2.Prove.Cap16.RecInv.afterR] using hscan
            · refine ⟨?_, ?_, ?_, ?_, k0, _, hc, ho⟩
              · xnormt; simpa [ConLecheX86.F2.Prove.Cap16.RecInv.afterR] using hrbx
              · xnormt; simpa [ConLecheX86.F2.Prove.Cap16.RecInv.afterR] using hrbp
              · xnormt; simpa [ConLecheX86.F2.Prove.Cap16.RecInv.afterR] using hr13
              · simp [ConLecheX86.F2.Prove.Cap16.RecInv.afterR, Cut.kinds, hk6]
            · simpa [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, ConLecheX86.F2.Prove.Cap16.RecInv.afterR] using hva'
            · simp only [hsp, h14, h15] at hm
              first
                | exact Satisfies.mono (ret_memR x R ra t gh _ _ _ img' vi' hE' rfl rfl hlim (by omega)) hm
                | exact Satisfies.mono (entails_trans (by xent)
                    (ret_memR x R ra t gh _ _ _ img' vi' hE' rfl rfl hlim (by omega))) hm
          · show _ < _
            simp only [ConLecheX86.F2.Prove.Cap16.Top.Cut.meas, ConLecheX86.F2.Prove.Cap16.Top.bytesLeft]
            omega
      ·
        obtain ⟨hr2, hr6⟩ := rules_len hf (by omega)
        have hRL := (rules_eq gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i) hr2).2
        have hrsp : 0 < rs.length := by omega
        have hE : EnvCells t.regs.r14.toBitVec gh.e =
            (((t.regs.r14.toBitVec + 1248#64) ↦₆₄ gh.e.eb) ∗
              (RuleCells ((rA x gh).eb + BitVec.ofNat 64 (8 * (rA x gh).off)) (rA x gh).rs ∗
                EnvHoleB t.regs.r14.toBitVec gh.e (2 * pOf gh.e.ews gh.i) (4 * nOf gh.e.ews gh.i))) := by
          simp only [rA]
          rw [split_rules _ gh.e _ _ hr2, sepConj_emp]
        have hwr : WrOK ((rA x gh).eb + BitVec.ofNat 64 (8 * (rA x gh).off))
            (16 * (rA x gh).rs.length + 0) := by
          simp only [rA]
          rw [hRL]
          refine WrOK.within hWE ?_
          rw [BitVec.add_comm gh.e.eb, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
          have := Nat.mod_le (8 * pOf gh.e.ews gh.i) (2 ^ 64)
          omega
        have hlive := rules_live hEB hinv hc ho hr2
        xcallHe hC.rules with (rA x gh) (frame := Fr)
        case Fr =>
          exact FrR x R ra t
              (EnvHoleB t.regs.r14.toBitVec gh.e (2 * pOf gh.e.ews gh.i) (4 * nOf gh.e.ews gh.i))
        case hd => omega
        case hmem =>
          simp only [rulesC, if_neg hHF, sepConj_emp, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [memRegion_zero, SepProp.emp_sepConj]
          xnormt
          rw [hsp, h14, h15, ← hv36, ← hv32]
          first
            | exact entails_trans (read_in x R ra t gh s.regs.rbx.toBitVec hrbx h5)
                (call_memR x R ra t gh _ _ hE hlim (by omega))
            | exact entails_trans (read_in x R ra t gh s.regs.rbx.toBitVec hrbx h5)
                (entails_trans (call_memR x R ra t gh _ _ hE hlim (by omega)) (by xent))
        case hal =>
          xnormt
          rw [hsp, h40]; omega
        case hdf => xnormt; exact hdf
        case hargs =>
          simp only [rulesC, if_neg hHF, sepConj_emp, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          xnormt
          refine ⟨?_, hp0, hp32, ?_, ?_, hinv.imgok, hinv.vok, hinv.imgok.wf2, ⟨hBR.sb_lt, hsrc⟩, hinv.litres,
            hinv.scratch, hinv.src_agree, ?_, ?_, ?_, hfl32.1, hfl32.2, ⟨hfit.1, ?_⟩, hinv.pads⟩
          · first
              | exact (toNat_zext v36).trans hp36
              | exact hp36
              | (simp only [BitVec.toNat_setWidth]; rw [Nat.mod_eq_of_lt (by omega)]; exact hp36)
          · first
              | exact ((toNat_zext v32).trans hn32).trans hRL.symm
              | exact hn32.trans hRL.symm
              | (simp only [BitVec.toNat_setWidth]; rw [Nat.mod_eq_of_lt (by omega), hn32]; exact hRL.symm)
          · first
              | (exact rdx_end _ _ _ _ _ hrbp hs32 hrbx)
          · show gh.img.limit ≤ x.sb
            rw [hlim]; exact hZ.below_scratch
          · intro u hu hsb
            rcases List.mem_append.mp hu with hu | hu
            · have h := hlive u hu hsb
              exact ⟨top_of_some hZ.wf h, h⟩
            · simp at hu
          · show (rulesAt gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i)).length < 2 ^ 32
            rw [hRL]; exact hnl32
          · show x.lo.toNat + needRules ≤ _
            rw [hsp, h48, h40]
            simp only [needRules, needFire, needKid]; omega
        case hacc =>
          simp only [rulesC, if_neg hHF, sepConj_emp, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          xnormt
          rw [hsp, h14, h15]
          exact ⟨hsaZ, hvacc, hwr, hSA48, hscr⟩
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
          · have e : (FrR x R ra t
                (EnvHoleB t.regs.r14.toBitVec gh.e (2 * pOf gh.e.ews gh.i) (4 * nOf gh.e.ews gh.i))) =
                ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Saved t ∗
                  (EnvHoleB t.regs.r14.toBitVec gh.e (2 * pOf gh.e.ews gh.i) (4 * nOf gh.e.ews gh.i) ∗
                    PromoTopCell t.regs.r14.toBitVec x.P ∗
                    ((t.regs.r14.toBitVec + BitVec.ofNat 64 O_PROMO_LIMIT) ↦₆₄ BitVec.ofNat 64 x.pl) ∗
                    ScanCell t.regs.r14.toBitVec x.e x.ss)) ∗ R := by
              simp only [FrR]; ac_rfl
            rw [e, ← sepConj_assoc] at hm'
            exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm'
        case hret =>
          intro s' _
          simp only [rulesC, if_neg hHF, sepConj_emp]
          refine wpS_open5 (fun st' img' vi' rs' fi' hφ => ?_)
          obtain ⟨hpl, hnf, hfo', hfe, hn', hok', hvok', hva', hgr', hlr', hsc', hsa', hdecl', hnw', hcz', hpz'⟩ := hφ
          have hn : rs'.length = nOf gh.e.ews gh.i := hn'.trans hRL
          have hpl' : PromotedList x.sb x.st gh.st st'
              (ruleHs (rulesAt gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i))) (ruleHs rs') := by
            have h := hpl
            simp only [List.append_nil] at h
            exact h
          have hinv' := rec_inv_rules hP hEB hinv hc ho hrsp hwk hn hnf hfo' hpl' hok' hvok' hgr' hlr' hsc'
            hsa' hdecl' hnw' hcz' hpz'
          have hrr : (rulesRun rs').length = 4 * nOf gh.e.ews gh.i := by rw [length_rulesRun, hn]
          obtain ⟨hsz, hkd'⟩ := size_kind_out gh.e.ews gh.i (2 * pOf gh.e.ews gh.i) (rulesRun rs')
            (by omega) (by omega)
          have hE' : (((t.regs.r14.toBitVec + 1248#64) ↦₆₄ gh.e.eb) ∗
              (RuleCells ((rA x gh).eb + BitVec.ofNat 64 (8 * (rA x gh).off)) rs' ∗
                EnvHoleB t.regs.r14.toBitVec gh.e (2 * pOf gh.e.ews gh.i) (4 * nOf gh.e.ews gh.i))) =
              EnvCells t.regs.r14.toBitVec (ConLecheX86.F2.Prove.Cap16.RecInv.afterR gh k0 (.recInfo v mI rP isK rs) st' img' vi'
                (ruleHs (rulesAt gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i))) (ruleHs rs')
                (setHalves gh.e.ews (2 * pOf gh.e.ews gh.i) (rulesRun rs'))).e := by
            show _ = EnvCells t.regs.r14.toBitVec (gh.e.setHalves (2 * pOf gh.e.ews gh.i) (rulesRun rs'))
            simp only [rA]
            rw [← fill_rules _ gh.e _ _ hr2 rs' hn, sepConj_emp]
          xrun hk
          xcut Cut.next
          · exact ⟨by xnormt; exact h14, by xnormt; exact h15, by xnormt; exact hsp, rfl, hal, hkept, hargs, hacc⟩
          · refine sat_close_body (ConLecheX86.F2.Prove.Cap16.RecInv.afterR gh k0 (.recInfo v mI rP isK rs) st' img' vi'
                (ruleHs (rulesAt gh.e.ews (pOf gh.e.ews gh.i) (nOf gh.e.ews gh.i))) (ruleHs rs')
                (setHalves gh.e.ews (2 * pOf gh.e.ews gh.i) (rulesRun rs')))
              ⟨hinv', ?_, ?_, ?_⟩ ?_
            · show _ = _
              xnormt
              simpa [ConLecheX86.F2.Prove.Cap16.Top.ScanAt, ConLecheX86.F2.Prove.Cap16.RecInv.afterR] using hscan
            · refine ⟨?_, ?_, ?_, ?_, k0, _, hc, ho⟩
              · xnormt; simpa [ConLecheX86.F2.Prove.Cap16.RecInv.afterR] using hrbx
              · xnormt; simp only [ConLecheX86.F2.Prove.Cap16.RecInv.afterR]; rw [hsz]; exact hrbp
              · xnormt; simp only [ConLecheX86.F2.Prove.Cap16.RecInv.afterR]; rw [hkd']; exact hr13
              · simp only [ConLecheX86.F2.Prove.Cap16.RecInv.afterR]; rw [hkd', hk6]; simp [Cut.kinds]
            · simpa [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, ConLecheX86.F2.Prove.Cap16.RecInv.afterR] using hva'
            · simp only [hsp, h14, h15] at hm
              first
                | exact Satisfies.mono (ret_memR x R ra t gh _ _ _ img' vi' hE' rfl rfl hlim (by omega)) hm
                | exact Satisfies.mono (entails_trans (by xent)
                    (ret_memR x R ra t gh _ _ _ img' vi' hE' rfl rfl hlim (by omega))) hm
          · show _ < _
            simp only [ConLecheX86.F2.Prove.Cap16.Top.Cut.meas, ConLecheX86.F2.Prove.Cap16.Top.bytesLeft]
            omega

end ConLecheX86.F2.Prove.Cap16.RecRegion118
