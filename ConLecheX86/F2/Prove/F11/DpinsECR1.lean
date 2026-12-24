import ConLecheX86.F2.Prove.F11.DpinsR1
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
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenLemmas
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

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

theorem r_entryE {k : Nat} (hk : XInfixAt code k) {nd : Nat} (H : Hyps T nd) (a : IArgs T PinsA)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsE T nd a R ra t).Region ((pinsEC T nd).Outcome 0 a R ra t) (.entry) := by
  xenter hk
  obtain ⟨hpre, -⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hlive⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have hnd := H.hnd
  have hneed' : a.lo.toNat + (nd + 80) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h72 : a.lo.toNat + 72 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) h72
  refine wpS_conseq (M' := fun m => ∃ w : W, (W.ok a.a w ∧ W.acc a.a w) ∧
    m ⊨ (W.cells a.a w ∗ ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (KCells T.V a.S a.B a.x ∗
      KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
      (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
      (memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
      (memRegion (s.regs.rsp.toBitVec - 36#64) 4 ∗ (memRegion (s.regs.rsp.toBitVec - 40#64) 4 ∗
      (memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec - 56#64) 8 ∗
      (memRegion (s.regs.rsp.toBitVec - 72#64) 16 ∗
        memRegion a.lo ((s.regs.rsp.toBitVec - 72#64).toNat - a.lo.toNat)))))))))) ∗ R)))) ?_ ?_
  · intro m hm
    dsimp only [mem] at hm
    simp only [pinsC, pinsSig] at hm
    delta ibC MachineData.noMem at hm
    dsimp only at hm
    rw [← hsp, frame72 h72, memRegion_zero, emp_sepConj] at hm
    have hm2 : m ⊨ pinsCells a.a ∗ ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (KCells T.V a.S a.B a.x ∗
      KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
      (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
      (memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
      (memRegion (s.regs.rsp.toBitVec - 36#64) 4 ∗ (memRegion (s.regs.rsp.toBitVec - 40#64) 4 ∗
      (memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec - 56#64) 8 ∗
      (memRegion (s.regs.rsp.toBitVec - 72#64) 16 ∗
        memRegion a.lo ((s.regs.rsp.toBitVec - 72#64).toNat - a.lo.toNat)))))))))) ∗ R)) := by
      xsep hm
    have hm3 := Satisfies.mono (sepConj_mono_left (pinsCells_open a.a)) hm2
    rw [sepExists_sepConj_left] at hm3
    obtain ⟨h, ⟨w, hw⟩, hmt⟩ := hm3
    dsimp only at hw
    rw [sepConj_assoc, pure_sepConj] at hw
    exact ⟨w, hw.1, h, hw.2, hmt⟩
  refine wpS_exists (fun w => ?_)
  by_cases hw : W.ok a.a w ∧ W.acc a.a w
  case neg => exact fun m h => absurd h.1 hw
  refine wpS_conseq (fun m h => h.2) ?_
  obtain ⟨hok, hwacc⟩ := hw
  have hhl : a.a.hdr.length = 9 := hok.1
  have hhl8 : 8 < a.a.hdr.length := by rw [hhl]; decide
  have hw944 : WrOK (s.regs.r14.toBitVec + 944#64) 8 := by rw [h14]; exact hra.2.1
  have hrh : RdOK s.regs.rdi.toBitVec (8 * 9) := by rw [hdi]; exact hwacc.1
  unfold W.cells IbRoom
  rw [← hdi, ← h14]
  xrun hk
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  xcut (.lps w 0)
  · refine ⟨?_, trivial⟩
    have hNR : (lo32 a.a.hdr 1).toNat = a.a.p.recs.length := hok.2.2.2.1
    have hnr32 : (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64)).toNat < 2 ^ 64 :=
      Nat.lt_trans (BitVec.isLt _) (by decide)
    refine ⟨⟨?_, hdi, h14', h15', hdf, hkept, by rw [← h14']; exact h14, by rw [← h15']; exact h15,
      ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal, hok, hwacc, hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka,
      ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩, Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom,
      ⟨Nat.le_refl _, by simp [ConLecheX86.F2.Prove.F11.Pins.G.init], a.rt.isLt⟩⟩, ⟨?_, ?_, Nat.zero_le _⟩, fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩
    · rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show a.a.hdr.getD 8 0#64 = a.a.hdr.getD 8 0#64 + BitVec.ofNat 64 (48 * 0)
      simp
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64 >>> 0))).toNat = _
      rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hnr32, Nat.sub_zero]; exact hNR
  · unfold mem MemC FrameM Slot32 Slot24 SlotB ConLecheX86.F2.Prove.F11.Pins.G.init Lists W.cells IbRoom
    simp only [W32, ConLecheX86.Prove.Store.pointsToWords32_nil, Nat.sub_self, List.length_nil, Nat.mul_zero,
      memRegion_zero, emp_sepConj, sepConj_emp]
    rw [hbx, hbp, h12, h13, hdi, h14] at hm
    xnormt
    xsep hm
  · show stg 16 + (a.a.p.recs.length - 0) < 2 ^ 90
    have hNR : (lo32 a.a.hdr 1).toNat = a.a.p.recs.length := hok.2.2.2.1
    have := (lo32 a.a.hdr 1).isLt
    simp only [stg]; lia

set_option maxHeartbeats 4000000 in
theorem r_lpsE {k : Nat} (hk : XInfixAt code k) {nd : Nat} (H : Hyps T nd) (a : IArgs T PinsA)
    (R : SepProp) (ra : Int64) (t : MachineData) (w : W) (i : Nat) :
    (cutsE T nd a R ra t).Region ((pinsEC T nd).Outcome 0 a R ra t) (.lps w i) := by
  xenter hk
  obtain ⟨hpre, -⟩ := hpre
  obtain ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hok, hwacc, hrep, hgeo, hka,
    hext, hφ, hext_pk, hrt, hroom, hlists⟩, ⟨hr12, hrbp, hi⟩, hpins⟩ := hpre
  have hhl : a.a.hdr.length = 9 := hok.1
  have hhl8 : 8 < a.a.hdr.length := by rw [hhl]; decide
  have hNR : (lo32 a.a.hdr 1).toNat = a.a.p.recs.length := hok.2.2.2.1
  have hrh : RdOK s.regs.rbx.toBitVec (8 * 9) := by rw [hrbx]; exact hwacc.1
  by_cases hiN : i < a.a.p.recs.length
  · have hl6 : w.rw.length = 6 * a.a.p.recs.length := hok.2.2.2.2.2.2.2.2.1.1
    have h6i : 6 * i + 3 < w.rw.length := by lia
    refine wpS_conseq (M' := fun m => ∃ vs : List (BitVec 32),
        (vs.map BitVec.toNat = (a.a.p.recs[i]).cvR.lps ∧ (a.a.p.recs[i]).cvR.lps.length < 2 ^ 32 ∧
          RdOK (w.rw.getD (6 * i + 3) 0#64) (4 * ((a.a.p.recs[i]).cvR.lps.length + 1))) ∧
        m ⊨ (((shRecs a.a.hdr + BitVec.ofNat 64 (8 * (6 * i + 3))) ↦₆₄ᵣ w.rw.getD (6 * i + 3) 0#64) ∗
          ((w.rw.getD (6 * i + 3) 0#64 ↦₃₂ᵣ* (BitVec.ofNat 32 (a.a.p.recs[i]).cvR.lps.length :: vs)) ∗
          (shLps a.a.hdr ↦₃₂ᵣ* (BitVec.ofNat 32 a.a.p.lps.length :: w.vl)))) ∗
          MemC T a w R ra t (ConLecheX86.F2.Prove.F11.Pins.G.init T a) none none none s.regs.rsp.toBitVec) ?_ ?_
    · intro m hm
      dsimp only [mem] at hm
      have h1 := R1.sat_get0 T (hs := R1.ro_pair (ROPlain.wcells _ _)
        (R1.tr (R1.wc_rs a.a w) (words64RO_one _ _ (6 * i + 3) h6i))
        (R1.ro_pair (ROPlain.wcells _ _) (R1.tr (R1.wc_rsLps a.a w) (rsLps_get w.rw a.a.p.recs i hiN hl6))
          (R1.wc_shl a.a w))) hm
      unfold LpsRO at h1
      obtain ⟨h, ⟨vs, hh⟩, hmt⟩ := Satisfies.mono R1.shuffle h1
      obtain ⟨hφv, h3⟩ := R1.sat_pure_front ⟨h, hh, hmt⟩
      exact ⟨vs, hφv, h3⟩
    refine wpS_exists (fun vs => ?_)
    by_cases hvs : vs.map BitVec.toNat = (a.a.p.recs[i]).cvR.lps ∧ (a.a.p.recs[i]).cvR.lps.length < 2 ^ 32 ∧
          RdOK (w.rw.getD (6 * i + 3) 0#64) (4 * ((a.a.p.recs[i]).cvR.lps.length + 1))
    case neg => exact fun m h => absurd h.1 hvs
    refine wpS_conseq (fun m h => h.2) ?_
    obtain ⟨hvl, hlen32, hvrd⟩ := hvs
    have haddr : shRecs a.a.hdr + BitVec.ofNat 64 (8 * (6 * i + 3)) = s.regs.r12.toBitVec + 24#64 := by
      rw [hr12]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have hrs8 : RdOK (s.regs.r12.toBitVec + 24#64) 8 := by
      rw [← haddr]; exact hwacc.2.2.2.1.sub _ 8 (by lia)
    have hrv0 : RdOK (w.rw.getD (6 * i + 3) 0#64) 4 := hvrd.within (by simp; lia)
    have hrl0 : RdOK (shLps a.a.hdr) 4 := hwacc.2.2.2.2.1.within (by simp; lia)
    have hlv : w.vl.length = a.a.p.lps.length := by
      rw [← hok.2.2.2.2.2.2.2.2.2.2.1, List.length_map]
    have hvsl : vs.length = (a.a.p.recs[i]).cvR.lps.length := by rw [← hvl, List.length_map]
    have hneed : a.lo.toNat + (nd + 80) ≤ t.regs.rsp.toBitVec.toNat := by rw [← hs0]; exact hargs.2.2.2.2.2.2.1
    have hs72 : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 72 := by
      have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
        rw [htsp, BitVec.toNat_add]; rfl
      have := t.regs.rsp.toBitVec.isLt
      have : a.lo.toNat + (nd + 80) ≤ t.regs.rsp.toBitVec.toNat := hneed
      lia
    have h8 : a.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
    rw [haddr, pointsToWords32RO_cons, pointsToWords32RO_cons]
    unfold MemC W.cells
    rw [← hrbx, memRegion_split_below (n := 8) h8]
    have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
    have harea : StackArea a.lo t.regs.rsp.toBitVec := by rw [← hs0]; exact hacc.2.2.2
    obtain ⟨hsr80, hsw80⟩ := harea.guard (slack := 80) (by lia)
    have ht80 : t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 := by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [ht80] at hsr80 hsw80
    xrun hk
    ·
      xend
      refine outE_end T ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 hdf hkept ?_
      have h0 := R1.front hm
      (have h0 := h0; repeat (first | with_reducible exact h0 | replace h0 := R1.absorb h0))
    ·
      rename_i hlg _ hnz
      rcases vs with _ | ⟨e, vs'⟩
      · exfalso
        simp only [List.length_nil] at hvsl
        rw [← hvsl] at hnz; simp at hnz
      · have hl1 : vs'.length + 1 = (a.a.p.recs[i]).cvR.lps.length := by
          have h := hvsl; simp only [List.length_cons] at h; exact h
        have hrv4 : RdOK (w.rw.getD (6 * i + 3) 0#64 + 4#64) 4 := hvrd.sub 4 4 (by lia)
        have hv8 : w.rw.getD (6 * i + 3) 0#64 + 4#64 + 4#64 = w.rw.getD (6 * i + 3) 0#64 + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [pointsToWords32RO_cons, hv8]
        xrun hk
        · xend
          refine outE_end T ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 hdf hkept ?_
          have h0 := R1.front hm
          (have h0 := h0; repeat (first | with_reducible exact h0 | replace h0 := R1.absorb h0))
        · rename_i heq
          have he : e.toNat = a.a.p.elim := by rw [heq, BitVec.ushiftRight_zero]; exact hok.2.2.2.2.1
          have hl32 : a.a.p.lps.length < 2 ^ 32 := hok.2.2.2.2.2.2.2.2.2.2.2.1
          xcallHe H.hlps with (⟨w.rw.getD (6 * i + 3) 0#64 + 8#64, shLps a.a.hdr + 4#64, vs', w.vl⟩ :
            ConLecheX86.Prove.F9.LpsEq.Args) (frame := F)
          case hd => decide
          case hmem =>
            simp only [ConLecheX86.Prove.F9.LpsEq.lpsEqC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            rw [memRegion_zero]
            xent
          case hal => exact hal0
          case hdf => exact hdf
          case hargs =>
            simp only [ConLecheX86.Prove.F9.LpsEq.lpsEqC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            refine ⟨trivial, ?_, trivial, R1.sw_ofNat hlv hl32, by lia, by lia⟩
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
            lia
          case hacc =>
            simp only [ConLecheX86.Prove.F9.LpsEq.lpsEqC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            exact ⟨hvrd.sub 8 (4 * vs'.length) (by lia),
              hwacc.2.2.2.2.1.sub 4 _ (by lia)⟩
          case hstk =>
            show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
            exact ⟨hsr80.within (by simp), hsw80.within (by simp)⟩
          case hend =>
            intro ra' a' s' hends _
            exact absurd hends (by simp [ConLecheX86.Prove.F9.LpsEq.lpsEqC])
          case hret =>
            intro s' hres
            simp only [ConLecheX86.Prove.F9.LpsEq.lpsEqC, afterCall, MachineData.noMem] at hres
            obtain ⟨hrax, -⟩ := hres
            simp only [ConLecheX86.Prove.F9.LpsEq.lpsEqC]
            xrun hk
            · xend
              refine outE_end T ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept ?_
              have h0 := R1.front hm
              (have h0 := h0; repeat (first | with_reducible exact h0 | replace h0 := R1.absorb h0))
            · rename_i hne
              have hveq : vs' = w.vl := by
                by_cases hc : vs' = w.vl
                · exact hc
                · rw [if_neg hc] at hrax; rw [hrax] at hne; simp at hne
              have hnr32 := (lo32 a.a.hdr 1).isLt
              xcut (.lps w (i + 1))
              · refine ⟨?_, trivial⟩
                refine ⟨⟨htsp, hrbx, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hok, hwacc, hrep,
                  hgeo, hka, hext, hφ, hext_pk, hrt, hroom, hlists⟩, ⟨?_, ?_, by lia⟩, ?_⟩
                · show s.regs.r12.toBitVec + 48#64 = _
                  rw [hr12]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
                · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec - 1#32)).toNat = _
                  rw [R1.dec32 hrbp (by lia) (by lia)]; lia
                · intro j hj hji
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hji with h | h
                  · exact hpins j hj h
                  · subst h
                    have hlgT : a.a.p.large = true := by
                      rw [← hok.2.2.2.2.2.1]; exact R1.and1_ne (by simpa using hlg)
                    show _ = _
                    rw [hlgT, if_pos rfl, ← hvl, List.map_cons, hveq, hok.2.2.2.2.2.2.2.2.2.2.1, he]
              · have hm1 := SepProp.Satisfies.drop_mid (SepProp.Satisfies.drop_mid hm)
                dsimp only [mem]
                unfold MemC W.cells
                rw [← hrbx, memRegion_split_below (n := 8) h8]
                xsep hm1
              · show stg 16 + (a.a.p.recs.length - (i + 1)) < stg 16 + (a.a.p.recs.length - i)
                lia
    · exfalso
      rename_i hz
      have h1 : s.regs.rbp.toBitVec.toNat < 2 ^ 32 := by
        have := (lo32 a.a.hdr 1).isLt; lia
      have h2 : (BitVec.setWidth 32 s.regs.rbp.toBitVec).toNat = s.regs.rbp.toBitVec.toNat := by
        simp only [BitVec.toNat_setWidth]; lia
      rw [hz, BitVec.toNat_ofNat] at h2; lia
    ·
      rename_i hnl
      xcallHe H.hlps with (⟨w.rw.getD (6 * i + 3) 0#64 + 4#64, shLps a.a.hdr + 4#64, vs, w.vl⟩ :
        ConLecheX86.Prove.F9.LpsEq.Args) (frame := F)
      case hd => decide
      case hmem =>
        simp only [ConLecheX86.Prove.F9.LpsEq.lpsEqC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [memRegion_zero]
        xent
      case hal => exact hal0
      case hdf => exact hdf
      case hargs =>
        simp only [ConLecheX86.Prove.F9.LpsEq.lpsEqC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        have hl32 : a.a.p.lps.length < 2 ^ 32 := hok.2.2.2.2.2.2.2.2.2.2.2.1
        exact ⟨trivial, R1.sw_ofNat hvsl hlen32, trivial, R1.sw_ofNat hlv hl32, by lia, by lia⟩
      case hacc =>
        simp only [ConLecheX86.Prove.F9.LpsEq.lpsEqC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hvrd.sub 4 _ (by lia), hwacc.2.2.2.2.1.sub 4 _ (by lia)⟩
      case hstk =>
        show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
        exact ⟨hsr80.within (by simp), hsw80.within (by simp)⟩
      case hend =>
        intro ra' a' s' hends _
        exact absurd hends (by simp [ConLecheX86.Prove.F9.LpsEq.lpsEqC])
      case hret =>
        intro s' hres
        simp only [ConLecheX86.Prove.F9.LpsEq.lpsEqC, afterCall, MachineData.noMem] at hres
        obtain ⟨hrax, -⟩ := hres
        simp only [ConLecheX86.Prove.F9.LpsEq.lpsEqC]
        xrun hk
        · xend
          refine outE_end T ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept ?_
          have h0 := R1.front hm
          (have h0 := h0; repeat (first | with_reducible exact h0 | replace h0 := R1.absorb h0))
        · rename_i hne
          have hveq : vs = w.vl := by
            by_cases hc : vs = w.vl
            · exact hc
            · rw [if_neg hc] at hrax; rw [hrax] at hne; simp at hne
          have hnr32 := (lo32 a.a.hdr 1).isLt
          xcut (.lps w (i + 1))
          · refine ⟨?_, trivial⟩
            refine ⟨⟨htsp, hrbx, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hok, hwacc, hrep, hgeo,
              hka, hext, hφ, hext_pk, hrt, hroom, hlists⟩, ⟨?_, ?_, by lia⟩, ?_⟩
            · show s.regs.r12.toBitVec + 48#64 = _
              rw [hr12]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
            · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec - 1#32)).toNat = _
              rw [R1.dec32 hrbp (by lia) (by lia)]; lia
            · intro j hj hji
              rcases Nat.lt_succ_iff_lt_or_eq.mp hji with h | h
              · exact hpins j hj h
              · subst h
                have hlg : a.a.p.large = false := by
                  rw [← hok.2.2.2.2.2.1]; exact R1.and1_zero (by simpa using hnl)
                show _ = _
                rw [hlg, if_neg (by simp), ← hvl, hveq, hok.2.2.2.2.2.2.2.2.2.2.1]
          · have hm1 := SepProp.Satisfies.drop_mid (SepProp.Satisfies.drop_mid hm)
            dsimp only [mem]
            unfold MemC W.cells
            rw [← hrbx, memRegion_split_below (n := 8) h8]
            xsep hm1
          · show stg 16 + (a.a.p.recs.length - (i + 1)) < stg 16 + (a.a.p.recs.length - i)
            lia
  · have hiN' : i = a.a.p.recs.length := by lia
    dsimp only [mem]
    unfold MemC W.cells
    rw [← hrbx]
    xrun hk
    · exfalso
      rename_i hne
      have h0 : s.regs.rbp.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hrbp]; simp; lia)
      rw [h0] at hne; simp at hne
    · have hnr32 : (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64)).toNat < 2 ^ 64 :=
        Nat.lt_trans (BitVec.isLt _) (by decide)
      xcut (.res w 0)
      · refine ⟨?_, trivial⟩
        refine ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hok, hwacc, hrep, hgeo,
          hka, hext, hφ, hext_pk, hrt, hroom, hlists⟩, ⟨?_, ?_, Nat.zero_le _⟩,
          lpsOk_of _ (fun j hj => hpins j hj (hiN' ▸ hj)), fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩
        · show a.a.hdr.getD 8 0#64 = a.a.hdr.getD 8 0#64 + BitVec.ofNat 64 (48 * 0)
          simp
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64 >>> 0))).toNat = _
          rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hnr32, Nat.sub_zero]; exact hNR
      · dsimp only [mem]
        unfold MemC W.cells
        rw [← hrbx]
        xsep hm
      · show stg 15 + (a.a.p.recs.length - 0) < stg 16 + (a.a.p.recs.length - i)
        have := (lo32 a.a.hdr 1).isLt
        simp only [stg]; lia

end ConLecheX86.F2.Prove.F11.Pins.EC
