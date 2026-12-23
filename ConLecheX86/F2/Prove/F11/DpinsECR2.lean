import ConLecheX86.F2.Prove.F11.DpinsR2
import ConLecheX86.F2.Prove.F11.DpinsECCuts
import ConLecheX86.F2.Prove.F11.Code.IbTargetPins
import ConLecheX86.F2.Prove.F11.DpinsCallees
import ConLecheX86.F2.Prove.F11.DpinsCuts
import ConLecheX86.F2.Prove.F11.DpinsSpec
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.LpsEq
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenLemmas
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DpinsR2
import ConLecheX86.Prove.F11.DpinsCuts
import ConLecheX86.Prove.F11.Nest.EForm

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F1.Decl (BlockAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)

namespace ConLecheX86.F2.Prove.F11.Pins.EC
open_if_ns ConLecheX86.Prove.F11.Pins.EC
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Pins

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.Code.IbTargetPins (code)

variable [XHost] (T : TierI)

set_option maxHeartbeats 4000000 in
theorem r_wantE {k : Nat} (hk : XInfixAt code k) {nd : Nat} (H : Hyps T nd) (a : IArgs T PinsA)
    (R : SepProp) (ra : Int64) (t : MachineData) (w : W) (g : G T) (i : Nat) (acc : List Handle) :
    (cutsE T nd a R ra t).Region ((pinsEC T nd).Outcome 0 a R ra t) (.want w g i acc) := by
  xenter hk
  obtain ⟨hpre, henv⟩ := hpre
  change g.x.env = a.x.env at henv
  simp only [pre] at hpre
  obtain ⟨hcom, hst12, hr12, hbp, hik, hlvl, hmap, hholds⟩ := hpre
  have hcom' := hcom
  obtain ⟨htsp, hbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hwok, hwacc, hrep, hgeo, hka,
    hext, hφ, hext_pk, hrt, hroom, hlists⟩ := hcom'
  have harea : StackArea a.lo t.regs.rsp.toBitVec := by rw [← hs0]; exact hacc.2.2.2
  have hneed : a.lo.toNat + (nd + 80) ≤ t.regs.rsp.toBitVec.toNat := by rw [← hs0]; exact hargs.2.2.2.2.2.2.1
  have hnd := H.hnd
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) (by omega)
  have hts : t.regs.rsp.toBitVec - BitVec.ofNat 64 72 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  rw [hts] at hsr hsw
  have hk32 : a.a.p.k < 2 ^ 32 := by
    have h1 : (lo32 a.a.hdr 0).toNat = a.a.p.k := hwok.2.1
    have := (lo32 a.a.hdr 0).isLt; omega
  have hrdh : RdOK s.regs.rbx.toBitVec 72 := by rw [hbx]; exact hwacc.1
  have hhl : a.a.hdr.length = 9 := hwok.1
  have hNR : (lo32 a.a.hdr 1).toNat = a.a.p.recs.length := hwok.2.2.2.1
  have hKk : (lo32 a.a.hdr 0).toNat = a.a.p.k := hwok.2.1
  have hk0 : (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0)).toNat = a.a.p.k := by
    rw [BitVec.ushiftRight_zero]; exact hKk
  have hbp32 : (BitVec.setWidth 32 s.regs.rbp.toBitVec).toNat = i := by
    rw [BitVec.toNat_setWidth, hbp]; exact Nat.mod_eq_of_lt (by omega)
  simp only [mem]
  by_cases hik' : i < a.a.p.k
  · have hMs := hwok.2.2.2.2.2.2.1
    have hj5 : 5 * i < w.mw.length := by rw [hMs.1]; omega
    have ejm : shMembers a.a.hdr + BitVec.ofNat 64 (8 * (5 * i)) = s.regs.r12.toBitVec := by
      rw [hr12, show 8 * (5 * i) = 40 * i by omega]
    have hrdm : RdOK s.regs.r12.toBitVec 8 := by
      have := R2.rd_at hwacc.2.1 (8 * (5 * i)) 8 (by rw [hMs.1]; omega) (by omega)
      rwa [ejm] at this
    have hname : (BitVec.setWidth 32 (w.mw.getD (5 * i) 0#64)).toNat = (a.a.p.members[i]).cvT.name := by
      have h1 := hMs.2 i hik'
      simp only [lo32, BlockShape.memberNames] at h1
      rw [h1, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by exact hik')]
      rfl
    refine R2.wpS_memC_get T (a := a) (w := w) (R := R) (ra := ra) (t := t) (g := g) (o24 := some g.L)
      (o32 := none) (ob := none) (r := s.regs.rsp.toBitVec)
      (R3.ent_two (ROPlain.wcells _ _) (R2.wcells_hdr a.a w) (R2.wcells_ms a.a w _ hj5)) ?_
    rw [← hbx, ejm, R3.memC_list]
    simp only [R3.MemCL, FrameM, Slot24, Slot32, SlotB]
    rw [memRegion_split s.regs.rsp.toBitVec 4 12 (by decide)]
    xrun hk
    ·
      rw [R2.rec_cell]
      have hφt : a.φ ≤ fuelTop := hargs.2.2.2.2.1
      have hsp72 : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
        have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
          rw [htsp, BitVec.toNat_add]; rfl
        have := s.regs.rsp.toBitVec.isLt; have := t.regs.rsp.toBitVec.isLt; omega
      r2callKF2 H.his with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, ⟨s.regs.rsp.toBitVec, "rec"⟩⟩ :
        KArgs T.V StrA) (frame := F1)
      case hmem =>
        simp only [ConLecheX86.F2.Prove.F7.KAt]
        xent
      case h14 => show s.regs.r14.toBitVec = a.S; rw [h14]; exact hS
      case h15 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
      case hregs => exact ⟨rfl, by rw [strBytes_rec]; rfl⟩
      case hrep => exact hrep
      case hn => show g.φ ≤ fuelTop; omega
      case htop => show g.φ ≤ fuelTop; omega
      case hlo => exact hargs.2.2.2.2.2.1
      case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hacc => exact hka
      case hxacc =>
        show RdOK s.regs.rsp.toBitVec (strBytes "rec").length
        rw [strBytes_rec]
        exact hsr.within (by rw [BitVec.sub_self]; simp)
      case harea =>
        have := harea.below (n := 80) (by omega)
        rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
          at this
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
      case hdf => exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · simp only [← sepConj_assoc] at hm'; exact R2.sat_any hm'
      case hret =>
        intro s1 v σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
        simp only [ConLecheX86.F2.Prove.F7.KAt]
        xrun hk
        have hlive0 : (a.σ.store.decodeN (a.a.p.members[i]).cvT.name).isSome :=
          hargs.2.2.1.2 _ (List.getElem_mem hik')
        r2callKF2 H.hns with (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim,
          ⟨(a.a.p.members[i]).cvT.name, v⟩⟩ : KArgs T.V NS) (frame := F2)
        case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
        case h14 => show s.regs.r14.toBitVec = a.S; rw [h14]; exact hS
        case h15 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
        case hregs =>
          refine ⟨?_, ?_, ConLecheX86.Link.isSome_decodeN_ext hext1
            (ConLecheX86.Link.isSome_decodeN_ext hext hlive0), hres1.2⟩
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 (w.mw.getD (5 * i) 0#64))).toNat = _
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hname]
          · exact hres1.1
        case hrep => exact hrep1
        case hn => show φ1 ≤ fuelTop; have : φ1 ≤ g.φ := hφ1; omega
        case htop => show φ1 ≤ fuelTop; have : φ1 ≤ g.φ := hφ1; omega
        case hlo => exact hargs.2.2.2.2.2.1
        case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
        case hacc => exact ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo1
        case hxacc => trivial
        case harea =>
          have := harea.below (n := 80) (by omega)
          rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
            at this
        case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
          · rw [F7.callEntry_r14]; exact h14
          · rw [F7.callEntry_r15]; exact h15
          · simp only [← sepConj_assoc] at hm'; exact R2.sat_any hm'
        case hret =>
          intro s2 v2 σ2 x2 φ2 hM2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
          simp only [ConLecheX86.F2.Prove.F7.KAt]
          have hwL : WrOK g.L (4 * g.lv.length) := R2.list_wr hacc.2.1.2.2.2 hlists hroom.le2
          have hb : s.regs.rbp.toBitVec.toNat < g.lv.length := by omega
          xrun hk
          xcut (.want w (⟨σ2, x2, φ2, g.top, g.L,
            g.lv.set s.regs.rbp.toBitVec.toNat (BitVec.setWidth 32 s2.regs.rax.toBitVec)⟩ : G T) (i + 1) (acc ++ [v2]))
          · refine ⟨?_, (kgeom_env hgeo2).trans ((kgeom_env hgeo1).trans henv)⟩
            have hmk : a.a.p.members.length = a.a.p.k := rfl
            have hacl : acc.length = i := by rw [mapM_ok_length _ _ hmap, List.length_take]; omega
            have hg2 : genName T (a.a.p.members[i]).cvT.name "rec" g.σ = .ok (v2, σ2) := genName_ok T hM1 hM2
            have hax2 : s2.regs.rax.toBitVec.toNat = v2 := hres2.1
            have hv32 : v2 < 2 ^ 32 := R2.lt32_of_decodeN hrep2.1.wf hres2.2
            have hgeo12 := ConLecheX86.F2.Prove.F7.KGeom.trans hgeo1 hgeo2
            refine ⟨⟨htsp, hbx, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16,
              hwok, hwacc, hrep2, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo12), ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo12,
              (hext.trans hext1).trans hext2, ?_,
              ConLecheX86.F2.Prove.F7.KPadsKept.trans (hext.trans hext1) hext2
                (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk) hext2_pk,
              hrt, hroom, ?_⟩, hst12, ?_, ?_, by omega, ?_, ?_, ?_⟩
            · show φ2 ≤ a.φ
              have : φ2 ≤ φ1 := hφ2
              have : φ1 ≤ g.φ := hφ1
              omega
            · show ListsOK a.rt g.L (g.lv.set _ _) g.top
              unfold ListsOK; rw [List.length_set]; exact hlists
            · show s.regs.r12.toBitVec + 40#64 = shMembers a.a.hdr + BitVec.ofNat 64 (40 * (i + 1))
              rw [hr12, BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 40 * i + 40 = 40 * (i + 1) by omega]
            · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec + 1#32)).toNat = i + 1
              rw [BitVec.toNat_setWidth, BitVec.toNat_add, hbp32]
              simp only [BitVec.toNat_ofNat]
              omega
            · show (g.lv.set _ _).length = _
              rw [List.length_set]; exact hlvl
            · exact mapM_take_succ (fun ms => genName T ms.cvT.name "rec") a.a.p.members i hik' hmap hg2
            · intro j hj
              show ((g.lv.set s.regs.rbp.toBitVec.toNat (BitVec.setWidth 32 s2.regs.rax.toBitVec)).getD j 0#32).toNat =
                (acc ++ [v2]).getD j 0
              rw [hbp]
              rcases Nat.lt_or_ge j i with hji | hji
              · have h1 : (g.lv.set i (BitVec.setWidth 32 s2.regs.rax.toBitVec)).getD j 0#32 = g.lv.getD j 0#32 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
                have h2 : (acc ++ [v2]).getD j 0 = acc.getD j 0 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
                rw [h1, h2]; exact hholds j hji
              · rw [show j = i by omega]
                have h1 : (g.lv.set i (BitVec.setWidth 32 s2.regs.rax.toBitVec)).getD i 0#32 =
                    BitVec.setWidth 32 s2.regs.rax.toBitVec := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
                have h2 : (acc ++ [v2]).getD i 0 = v2 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hacl, Nat.sub_self]
                  rfl
                rw [h1, h2, BitVec.toNat_setWidth, hax2]
                exact Nat.mod_eq_of_lt hv32
          · simp only [mem]
            refine Satisfies.drop_left (P := (s.regs.rbx.toBitVec ↦₆₄ᵣ* a.a.hdr ∗
              s.regs.r12.toBitVec ↦₆₄ᵣ w.mw.getD (5 * i) 0#64)) (Satisfies.mono ?_ hm)
            rw [R3.memC_list]
            simp only [R3.MemCL, FrameM, Slot24, Slot32, SlotB, List.length_set]
            rw [memRegion_split s.regs.rsp.toBitVec 4 12 (by decide)]
            refine entails_trans (Q := (((s.regs.rsp.toBitVec ↦ₛ strBytes "rec") ∗
              ((s.regs.rsp.toBitVec + 3#64) ↦ₛ [0#8])) ∗ _)) (by xent) ?_
            refine entails_trans (sepConj_mono_left (R2.buf4 _)) ?_
            xent
          · simp only [meas]; omega
    ·
      exfalso
      have hge : (BitVec.setWidth 32 s.regs.rbp.toBitVec).ult (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0)) =
          false := by assumption
      simp only [BitVec.ult, decide_eq_false_iff_not] at hge
      omega
  ·
    have hik2 : i = a.a.p.k := by omega
    refine R2.wpS_memC_get T (a := a) (w := w) (R := R) (ra := ra) (t := t) (g := g) (o24 := some g.L)
      (o32 := none) (ob := none) (r := s.regs.rsp.toBitVec) (R2.wcells_hdr a.a w) ?_
    rw [← hbx]
    simp only [MemC, FrameM, Slot24, Slot32, SlotB]
    rw [memRegion_split s.regs.rsp.toBitVec 4 12 (by decide)]
    xrun hk
    ·
      exfalso
      have hlt : (BitVec.setWidth 32 s.regs.rbp.toBitVec).ult (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0)) =
          true := by assumption
      simp only [BitVec.ult, decide_eq_true_eq] at hlt
      omega
    · xcut (.ownn w g acc 0)
      · refine ⟨?_, henv⟩
        have hmk : a.a.p.members.length = a.a.p.k := rfl
        have hacc : acc.length = i := by
          rw [mapM_ok_length _ _ hmap, List.length_take]; omega
        refine ⟨R2.com_regs T hcom rfl rfl rfl rfl rfl hkept, ⟨⟨hst12, ?_⟩, by omega, hlvl, ?_⟩, ⟨?_, ?_, Nat.zero_le _⟩,
          ?_, ?_⟩
        · rw [List.take_of_length_le (by omega)] at hmap
          exact hmap
        · rw [← hik2]; exact hholds
        · show BitVec.setWidth 64 (a.a.hdr.getD (64 / 8) 0#64 >>> (8 * (64 % 8))) = _
          simp
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD (8 / 8) 0#64 >>> (8 * (8 % 8))))).toNat = _
          simp only [Nat.reduceDiv, Nat.reduceMod, Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.toNat_setWidth]
          rw [Nat.mod_eq_of_lt (by have := (lo32 a.a.hdr 1).isLt; simp only [lo32] at this; omega)]
          simpa [lo32] using hNR
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD (0 / 8) 0#64 >>> (8 * (0 % 8))))).toNat = _
          simp only [Nat.reduceDiv, Nat.reduceMod, Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.toNat_setWidth]
          rw [Nat.mod_eq_of_lt (by have := (lo32 a.a.hdr 0).isLt; simp only [lo32] at this; omega)]
          simpa [lo32] using hKk
        · show (0#64 : BitVec 64).toNat = _
          simp
      · simp only [mem, MemC, FrameM, Slot24, Slot32, SlotB]
        rw [memRegion_split s.regs.rsp.toBitVec 4 12 (by decide)]
        exact hm.drop_left
      · simp only [meas, stg]; omega

theorem r_ownnE {k : Nat} (hk : XInfixAt code k) {nd : Nat} (H : Hyps T nd) (a : IArgs T PinsA)
    (R : SepProp) (ra : Int64) (t : MachineData) (w : W) (g : G T) (want : List Handle) (c : Nat) :
    (cutsE T nd a R ra t).Region ((pinsEC T nd).Outcome 0 a R ra t) (.ownn w g want c) := by
  xenter hk
  obtain ⟨hpre, henv⟩ := hpre
  change g.x.env = a.x.env at henv
  simp only [pre] at hpre
  obtain ⟨hcom, hwant, ⟨hrsi, hrcx, hc⟩, hdx, hax⟩ := hpre
  have hcom' := hcom
  obtain ⟨htsp, hbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hwok, hwacc, hrep, hgeo, hka,
    hext, hφ, hext_pk, hrt, hroom, hlists⟩ := hcom'
  have harea : StackArea a.lo t.regs.rsp.toBitVec := by rw [← hs0]; exact hacc.2.2.2
  have hneed : a.lo.toNat + (nd + 80) ≤ t.regs.rsp.toBitVec.toNat := by rw [← hs0]; exact hargs.2.2.2.2.2.2.1
  have hnd := H.hnd
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) (by omega)
  have hts : t.regs.rsp.toBitVec - BitVec.ofNat 64 72 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  rw [hts] at hsr hsw
  have hnr32 : a.a.p.recs.length < 2 ^ 32 := by
    have h1 : (lo32 a.a.hdr 1).toNat = a.a.p.recs.length := hwok.2.2.2.1
    have := (lo32 a.a.hdr 1).isLt; omega
  have hk32 : a.a.p.k < 2 ^ 32 := by
    have h1 : (lo32 a.a.hdr 0).toNat = a.a.p.k := hwok.2.1
    have := (lo32 a.a.hdr 0).isLt; omega
  have hcx32 : (BitVec.setWidth 32 s.regs.rcx.toBitVec).toNat = a.a.p.recs.length - c := by
    rw [BitVec.toNat_setWidth, hrcx]; exact Nat.mod_eq_of_lt (by omega)
  have hdx32 : (BitVec.setWidth 32 s.regs.rdx.toBitVec).toNat = a.a.p.k := by
    rw [BitVec.toNat_setWidth, hdx]; exact Nat.mod_eq_of_lt hk32
  have hcnt : ((a.a.p.recs.take c).filter fun rc => decide (rc.tgt < a.a.p.k)).length ≤ c := by
    refine Nat.le_trans (List.length_filter_le _ _) ?_; rw [List.length_take]; omega
  have hax32 : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat =
      ((a.a.p.recs.take c).filter fun rc => decide (rc.tgt < a.a.p.k)).length := by
    rw [BitVec.toNat_setWidth, hax]; exact Nat.mod_eq_of_lt (by omega)
  simp only [mem, MemC, FrameM, Slot24, Slot32, SlotB]
  xrun hk
  ·
    have hnz : (BitVec.setWidth 32 s.regs.rcx.toBitVec == 0#32) = false := by assumption
    have hcn : c < a.a.p.recs.length := by
      have h1 : BitVec.setWidth 32 s.regs.rcx.toBitVec ≠ 0#32 := by simpa using hnz
      have h2 : (BitVec.setWidth 32 s.regs.rcx.toBitVec).toNat ≠ 0 := fun h => h1 (BitVec.eq_of_toNat_eq h)
      omega
    have hrwl : w.rw.length = 6 * a.a.p.recs.length := hwok.2.2.2.2.2.2.2.2.1.1
    have hj : 6 * c + 2 < w.rw.length := by omega
    have ea : shRecs a.a.hdr + BitVec.ofNat 64 (8 * (6 * c + 2)) = s.regs.rsi.toBitVec + 16#64 := by
      rw [hrsi, BitVec.add_assoc]; congr 1; rw [BitVec.ofNat_add_ofNat]; congr 1; omega
    have hrd : RdOK (s.regs.rsi.toBitVec + 16#64) 8 := by
      have := R2.rd_at hwacc.2.2.2.1 (8 * (6 * c + 2)) 8 (by omega) (by omega)
      rwa [ea] at this
    have htgt : (BitVec.setWidth 32 (w.rw.getD (6 * c + 2) 0#64)).toNat = (a.a.p.recs[c]).tgt :=
      hwok.2.2.2.2.2.2.2.2.2.1.2 c hcn
    refine R2.wpS_memC_get T (a := a) (w := w) (R := R) (ra := ra) (t := t) (g := g) (o24 := some g.L)
      (o32 := none) (ob := none) (r := s.regs.rsp.toBitVec) (R2.wcells_rs a.a w _ hj) ?_
    rw [ea]
    simp only [MemC, FrameM, Slot24, Slot32, SlotB]
    xrun hk
    ·
      have hge : (BitVec.setWidth 32 (w.rw.getD (6 * c + 2) 0#64)).ult (BitVec.setWidth 32 s.regs.rdx.toBitVec) =
          false := by assumption
      have hge' : ¬ (a.a.p.recs[c]).tgt < a.a.p.k := by
        simp only [BitVec.ult, decide_eq_false_iff_not] at hge; rw [htgt, hdx32] at hge; exact hge
      xcut (.ownn w g want (c + 1))
      · refine ⟨?_, henv⟩
        refine ⟨R2.com_regs T hcom rfl rfl rfl rfl rfl hkept, hwant, ⟨?_, ?_, by omega⟩, hdx, ?_⟩
        · show s.regs.rsi.toBitVec + 48#64 = _
          rw [hrsi, BitVec.add_assoc]; congr 1; rw [BitVec.ofNat_add_ofNat]; congr 1
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec - 1#32)).toNat = _
          rw [BitVec.toNat_setWidth, BitVec.toNat_sub, hcx32]
          simp only [BitVec.toNat_ofNat]
          omega
        · show s.regs.rax.toBitVec.toNat = _
          rw [R2.count_succ _ _ _ hcn]; simp only [hge', ↓reduceIte, Nat.add_zero]; exact hax
      · simp only [mem, MemC, FrameM, Slot24, Slot32, SlotB]
        exact hm.drop_left
      · simp only [meas]; omega
    ·
      have hlt : (BitVec.setWidth 32 (w.rw.getD (6 * c + 2) 0#64)).ult (BitVec.setWidth 32 s.regs.rdx.toBitVec) =
          true := by assumption
      have hlt' : (a.a.p.recs[c]).tgt < a.a.p.k := by
        simp only [BitVec.ult, decide_eq_true_eq] at hlt; rw [htgt, hdx32] at hlt; exact hlt
      xcut (.ownn w g want (c + 1))
      · refine ⟨?_, henv⟩
        refine ⟨R2.com_regs T hcom rfl rfl rfl rfl rfl hkept, hwant, ⟨?_, ?_, by omega⟩, hdx, ?_⟩
        · show s.regs.rsi.toBitVec + 48#64 = _
          rw [hrsi, BitVec.add_assoc]; congr 1; rw [BitVec.ofNat_add_ofNat]; congr 1
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec - 1#32)).toNat = _
          rw [BitVec.toNat_setWidth, BitVec.toNat_sub, hcx32]
          simp only [BitVec.toNat_ofNat]
          omega
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec + 1#32)).toNat = _
          rw [R2.count_succ _ _ _ hcn]; simp only [hlt', ↓reduceIte]
          rw [BitVec.toNat_setWidth, BitVec.toNat_add, hax32]
          simp only [BitVec.toNat_ofNat]
          omega
      · simp only [mem, MemC, FrameM, Slot24, Slot32, SlotB]
        exact hm.drop_left
      · simp only [meas]; omega

  ·
    xend
    have := hm
    simp only [← sepConj_assoc] at this
    exact outE_end T ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 hdf hkept (R2.sat_any this)
  ·
    have hz : BitVec.setWidth 32 s.regs.rcx.toBitVec = 0#32 := by assumption
    have heq : BitVec.setWidth 32 s.regs.rax.toBitVec = BitVec.setWidth 32 s.regs.rdx.toBitVec := by assumption
    have hcN : c = a.a.p.recs.length := by
      have : (BitVec.setWidth 32 s.regs.rcx.toBitVec).toNat = 0 := by rw [hz]; rfl
      omega
    have hown : (ownR a.a.p).length = a.a.p.k := by
      have h1 := congrArg BitVec.toNat heq
      rw [hax32, hdx32, hcN, List.take_length] at h1
      exact h1
    xcut (.wantall w g want 0)
    · refine ⟨?_, henv⟩
      refine ⟨R2.com_regs T hcom rfl rfl rfl rfl rfl hkept, hwant, hown, rfl, hdx, rfl, Nat.zero_le _,
        fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩
    · simp only [mem, MemC, FrameM, Slot24, Slot32, SlotB]
      exact hm
    · have hb : a.a.p.k * (a.a.p.recs.length + 2) ≤ 2 ^ 32 * (2 ^ 32 + 2) :=
        Nat.mul_le_mul (by omega) (by omega)
      simp only [meas, stg, Nat.sub_zero]; omega
end ConLecheX86.F2.Prove.F11.Pins.EC
