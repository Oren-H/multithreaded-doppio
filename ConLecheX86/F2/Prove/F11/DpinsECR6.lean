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
import ConLecheX86.Prove.F11.DpinsR6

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

theorem r_auxallE {k : Nat} (hk : XInfixAt code k) {nd : Nat} (H : Hyps T nd) (a : IArgs T PinsA)
    (R : SepProp) (ra : Int64) (t : MachineData) (w : W) (g : G T) (wantAux : List Handle) (n0 : Handle) (j : Nat) :
    (cutsE T nd a R ra t).Region ((pinsEC T nd).Outcome 0 a R ra t) (.auxall w g wantAux n0 j) := by
  xenter hk
  obtain ⟨hpre, henv⟩ := hpre
  change g.x.env = a.x.env at henv
  obtain ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, hex, hal, hwok, hwacc, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom,
    hlok⟩, haux, hrdi, hrdx, hr13, hr8, hjle, hprev⟩ := hpre
  simp only [mem, MemC, FrameM, W.cells, Lists, Slot24, Slot32, SlotB] at hmem ⊢
  obtain ⟨hst5, hwl, hlvl, hlh, hn0, hown, hka2⟩ := id haux
  have hnR : a.a.p.recs.length < 2 ^ 32 := by
    have := (lo32 a.a.hdr 1).isLt; rw [← hwok.2.2.2.1]; exact this
  have hA32 : (auxR a.a.p).length < 2 ^ 32 := by
    have := List.length_filter_le (fun rc => !(rc.tgt < a.a.p.k)) a.a.p.recs; omega
  have hhl : a.a.hdr.length = 9 := hwok.1
  have hrdH : RdOK s.regs.rbx.toBitVec 72 := by rw [hrbx]; exact hwacc.1
  have hcx0 : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64 >>> 0))).toNat =
      a.a.p.recs.length - 0 := by
    rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
    exact hwok.2.2.2.1
  have hsi0 : a.a.hdr.getD 8 0#64 = shRecs a.a.hdr + BitVec.ofNat 64 (48 * 0) := by simp
  rw [← hrbx]
  have E0 := fun (_ : Unit) => (⟨⟨henv, htsp, hrbx, h14, h15, hdf, hS, hB, hal⟩, ⟨hφ, hrt, hrdi, hrdx, hr8, hn0,
      hsi0⟩⟩ :
      (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
  clear henv htsp hrbx h14 h15 hdf hS hB hal hφ hrt hrdi hrdx hr8 hn0 hsi0
  xrun hk
  all_goals refine match E0 () with
    | ⟨⟨henv, htsp, hrbx, h14, h15, hdf, hS, hB, hal⟩, ⟨hφ, hrt, hrdi, hrdx, hr8, hn0, hsi0⟩⟩ => ?_
  case ht.h.h =>
    rename_i hge
    have hjA : j = (auxR a.a.p).length := by
      rw [R6.ult32 (by omega) (by omega), hr8, hr13] at hge; simp only [decide_eq_false_iff_not] at hge; omega
    xcut (.gaall w g wantAux n0 0)
    · refine ⟨?_, henv⟩
      refine ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, hex, hal, hwok, hwacc, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom,
        hlok⟩, haux, ?_, hrdi, hrdx, hr13, ⟨hsi0, hcx0, Nat.zero_le _⟩, fun c' _ h => absurd h (Nat.not_lt_zero _)⟩
      intro n hn
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hn
      have := hprev i (by omega)
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
    · rw [hrbx] at hm
      simp only [mem, MemC, FrameM, W.cells, Lists, Slot24, Slot32, SlotB]
      xsep hm
    · simp only [meas, stg, Nat.sub_zero]
      rw [hjA, Nat.sub_self, Nat.zero_mul]
      have := Nat.mul_le_mul (Nat.le_of_lt hnR) (show (auxR a.a.p).length + 2 ≤ 2 ^ 32 + 2 by omega)
      omega
  case h.hf =>
    rename_i hlt
    have hjlt : j < (auxR a.a.p).length := by
      rw [R6.ult32 (by omega) (by omega), hr8, hr13] at hlt; simpa using hlt
    have hq : s.regs.r8.toBitVec.toNat < g.lv.length := by omega
    obtain ⟨s0, hs0, -, ⟨-, ⟨-, -, -, hwr⟩, -, -⟩⟩ := id hex
    have hrdL : RdOK s.regs.rdi.toBitVec (4 * g.lv.length) := by
      rw [hrdi]; exact R6.rdList hwr hlok.1 hlok.2.1 hroom.le2
    rw [← hrdi, R6.w32_cellB _ s.regs.r8.toBitVec g.lv hq]
    have E1 := fun (_ : Unit) => (⟨⟨henv, htsp, hrbx, h14, h15, hdf, hS, hB, hal⟩, ⟨hφ, hrt, hrdi, hrdx, hr8, hn0,
        hsi0, hlt, hs0⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
    clear henv htsp hrbx h14 h15 hdf hS hB hal hφ hrt hrdi hrdx hr8 hn0 hsi0 hlt hs0
    xrun hk
    all_goals refine match E1 () with
      | ⟨⟨henv, htsp, hrbx, h14, h15, hdf, hS, hB, hal⟩, ⟨hφ, hrt, hrdi, hrdx, hr8, hn0, hsi0, hlt, hs0⟩⟩ => ?_
    xcut (.auxscan w g wantAux n0 j 0)
    · refine ⟨?_, henv⟩
      refine ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, hex, hal, hwok, hwacc, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom,
        hlok⟩, haux, hrdi, hrdx, hr13, hr8, hjlt, hprev, ?_, ⟨hsi0, hcx0, Nat.zero_le _⟩⟩
      show (BitVec.setWidth 64 (g.lv.getD s.regs.r8.toBitVec.toNat 0#32)).toNat = _
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hr8]
      exact hlh j hjlt
    · rw [← R6.w32_cellB _ s.regs.r8.toBitVec g.lv hq, hrdi, hrbx] at hm
      simp only [mem, MemC, FrameM, W.cells, Lists, Slot24, Slot32, SlotB]
      xsep hm
    · simp only [meas]; omega

set_option maxHeartbeats 1000000 in
theorem r_auxscanE {k : Nat} (hk : XInfixAt code k) {nd : Nat} (H : Hyps T nd) (a : IArgs T PinsA)
    (R : SepProp) (ra : Int64) (t : MachineData) (w : W) (g : G T) (wantAux : List Handle) (n0 : Handle) (j c : Nat) :
    (cutsE T nd a R ra t).Region ((pinsEC T nd).Outcome 0 a R ra t) (.auxscan w g wantAux n0 j c) := by
  xenter hk
  obtain ⟨hpre, henv⟩ := hpre
  change g.x.env = a.x.env at henv
  obtain ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, hex, hal, hwok, hwacc, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom,
    hlok⟩, haux, hrdi, hrdx, hr13, hr8, hjlt, hprev, hrax, ⟨hrsi, hrcx, hcle⟩⟩ := hpre
  simp only [mem, MemC, FrameM, W.cells, Lists, Slot24, Slot32, SlotB] at hmem ⊢
  obtain ⟨hst5, hwl, hlvl, hlh, hn0, hown, hka2⟩ := id haux
  have hnR : a.a.p.recs.length < 2 ^ 32 := by
    have := (lo32 a.a.hdr 1).isLt; rw [← hwok.2.2.2.1]; exact this
  have hA32 : (auxR a.a.p).length < 2 ^ 32 := by
    have := List.length_filter_le (fun rc => !(rc.tgt < a.a.p.k)) a.a.p.recs; omega
  have hrwl : w.rw.length = 6 * a.a.p.recs.length := hwok.2.2.2.2.2.2.2.2.1.1
  have E2 := fun (_ : Unit) => (⟨⟨henv, htsp, hrbx, h14, h15, hdf, hS, hB, hal⟩, ⟨hφ, hrt, hrdi, hrdx, hr8, hrax,
      hrsi, hn0⟩⟩ :
      (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
  clear henv htsp hrbx h14 h15 hdf hS hB hal hφ hrt hrdi hrdx hr8 hrax hrsi hn0
  xrun hk
  all_goals refine match E2 () with
    | ⟨⟨henv, htsp, hrbx, h14, h15, hdf, hS, hB, hal⟩, ⟨hφ, hrt, hrdi, hrdx, hr8, hrax, hrsi, hn0⟩⟩ => ?_
  case ht =>
    xend
    exact outE_end T ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 hdf hkept (R6.drop7 hm)
  case h.hf =>
    rename_i hnz
    have hc : c < a.a.p.recs.length := by
      rcases Nat.lt_or_ge c a.a.p.recs.length with h | h
      · exact h
      · exfalso; apply beq_eq_false_iff_ne.1 hnz; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, hrcx]; simp only [BitVec.toNat_ofNat]; omega
    have h6c : 6 * c ≤ w.rw.length := by omega
    have hrdS : RdOK s.regs.rsi.toBitVec 48 := by
      have := hwacc.2.2.2.1
      rw [hrsi]
      refine RdOK.within this ?_
      rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega
    have hdl : 6 ≤ (w.rw.drop (6 * c)).length := by rw [List.length_drop]; omega
    rw [← rs_join (shRecs a.a.hdr) w.rw c h6c, ← hrsi]
    have hk32 : a.a.p.k < 2 ^ 32 := by have := (lo32 a.a.hdr 0).isLt; rw [← hwok.2.1]; exact this
    have htg : ((w.rw.drop (6 * c)).getD 2 0#64 >>> 0).setWidth 32 = lo32 w.rw (6 * c + 2) := by
      rw [BitVec.ushiftRight_zero, getD_drop']
    have hnm : ((w.rw.drop (6 * c)).getD 0 0#64 >>> 0).setWidth 32 = lo32 w.rw (6 * c) := by
      rw [BitVec.ushiftRight_zero, getD_drop', Nat.add_zero]
    have htgt : (lo32 w.rw (6 * c + 2)).toNat = (a.a.p.recs[c]).tgt := hwok.2.2.2.2.2.2.2.2.2.1.2 c hc
    have hname : (lo32 w.rw (6 * c)).toNat = (a.a.p.recs[c]).cvR.name := hwok.2.2.2.2.2.2.2.2.1.2 c hc
    have hdx32 : (BitVec.setWidth 32 s.regs.rdx.toBitVec).toNat = a.a.p.k := by
      rw [BitVec.toNat_setWidth, hrdx, Nat.mod_eq_of_lt hk32]
    have hj32 : j < 2 ^ 32 := by omega
    have hrax32 : s.regs.rax.toBitVec.toNat < 2 ^ 32 := by
      rw [hrax, ← hlh j (by omega)]; exact (g.lv.getD j 0#32).isLt
    have hcs : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec - 1#32)).toNat =
        a.a.p.recs.length - (c + 1) := by
      rw [R6.dec32 hrcx (by omega) (by omega)]; omega
    have E3 := fun (_ : Unit) => (⟨⟨henv, htsp, hrbx, h14, h15, hdf, hS, hB, hal⟩, ⟨hφ, hrt, hrdi, hrdx, hr8, hrax,
        hrsi, hn0, hnz⟩, ⟨hk32, htg, hnm, htgt, hname, hdx32, hj32, hrax32⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
    clear henv htsp hrbx h14 h15 hdf hS hB hal hφ hrt hrdi hrdx hr8 hrax hrsi hn0 hnz hk32 htg hnm htgt hname hdx32
      hj32 hrax32
    xrun hk
    all_goals refine match E3 () with
      | ⟨⟨henv, htsp, hrbx, h14, h15, hdf, hS, hB, hal⟩, ⟨hφ, hrt, hrdi, hrdx, hr8, hrax, hrsi, hn0, hnz⟩, ⟨hk32, htg,
        hnm, htgt, hname, hdx32, hj32, hrax32⟩⟩ => ?_
    case ht.h.h =>
      xcut (.auxscan w g wantAux n0 j (c + 1))
      · refine ⟨?_, henv⟩
        exact ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, hex, hal, hwok, hwacc, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom,
          hlok⟩, haux, hrdi, hrdx, hr13, hr8, hjlt, hprev, hrax,
          ⟨by show s.regs.rsi.toBitVec + 48#64 = _; rw [hrsi, R6.rsi_step], hcs, by omega⟩⟩
      · rw [hrsi, rs_join _ _ _ h6c] at hm
        simp only [mem, MemC, FrameM, W.cells, Lists, Slot24, Slot32, SlotB]
        xsep hm
      · simp only [meas]; omega
    case ht.h =>
      rename_i hge heq
      xcut (.auxall w g wantAux n0 (j + 1))
      · refine ⟨?_, henv⟩
        refine ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, hex, hal, hwok, hwacc, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom,
          hlok⟩, haux, hrdi, hrdx, hr13, R6.inc32 hr8 (by omega), by omega, ?_⟩
        intro j' hj'
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj') with h | h
        · exact hprev j' h
        · subst h
          rw [htg] at hge
          rw [hnm] at heq
          have hnt : ¬ (a.a.p.recs[c]).tgt < a.a.p.k := by
            rw [← htgt, ← hdx32]
            simp only [BitVec.ult, decide_eq_false_iff_not] at hge
            exact hge
          have h1 := congrArg BitVec.toNat heq
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hrax32, hrax, hname] at h1
          rw [h1]
          exact List.mem_map.2 ⟨a.a.p.recs[c], List.mem_filter.2 ⟨List.getElem_mem hc, by simp [hnt]⟩, rfl⟩
      · rw [hrsi, rs_join _ _ _ h6c] at hm
        simp only [mem, MemC, FrameM, W.cells, Lists, Slot24, Slot32, SlotB]
        xsep hm
      · simp only [meas]
        rw [R6.mul_step (A := a.a.p.recs.length + 2) hjlt]; omega
    case h.hf.h.hf.h.h =>
      xcut (.auxscan w g wantAux n0 j (c + 1))
      · refine ⟨?_, henv⟩
        exact ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, hex, hal, hwok, hwacc, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom,
          hlok⟩, haux, hrdi, hrdx, hr13, hr8, hjlt, hprev, hrax,
          ⟨by show s.regs.rsi.toBitVec + 48#64 = _; rw [hrsi, R6.rsi_step], hcs, by omega⟩⟩
      · rw [hrsi, rs_join _ _ _ h6c] at hm
        simp only [mem, MemC, FrameM, W.cells, Lists, Slot24, Slot32, SlotB]
        xsep hm
      · simp only [meas]; omega

set_option maxHeartbeats 1000000 in
theorem r_gaallE {k : Nat} (hk : XInfixAt code k) {nd : Nat} (H : Hyps T nd) (a : IArgs T PinsA)
    (R : SepProp) (ra : Int64) (t : MachineData) (w : W) (g : G T) (wantAux : List Handle) (n0 : Handle) (c : Nat) :
    (cutsE T nd a R ra t).Region ((pinsEC T nd).Outcome 0 a R ra t) (.gaall w g wantAux n0 c) := by
  xenter hk
  obtain ⟨hpre, henv⟩ := hpre
  change g.x.env = a.x.env at henv
  obtain ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, hex, hal, hwok, hwacc, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom,
    hlok⟩, haux, hall, hrdi, hrdx, hr13, ⟨hrsi, hrcx, hcle⟩, hprev⟩ := hpre
  simp only [mem, MemC, FrameM, W.cells, Lists, Slot24, Slot32, SlotB] at hmem ⊢
  obtain ⟨hst5, hwl, hlvl, hlh, hn0, hown, hka2⟩ := id haux
  have hnR : a.a.p.recs.length < 2 ^ 32 := by
    have := (lo32 a.a.hdr 1).isLt; rw [← hwok.2.2.2.1]; exact this
  have hA32 : (auxR a.a.p).length < 2 ^ 32 := by
    have := List.length_filter_le (fun rc => !(rc.tgt < a.a.p.k)) a.a.p.recs; omega
  have hrwl : w.rw.length = 6 * a.a.p.recs.length := hwok.2.2.2.2.2.2.2.2.1.1
  have hhl : a.a.hdr.length = 9 := hwok.1
  have hrdH : RdOK s.regs.rbx.toBitVec 72 := by rw [hrbx]; exact hwacc.1
  rw [← hrbx]
  have E4 := fun (_ : Unit) => (⟨⟨henv, htsp, hrbx, h14, h15, hdf, hS, hB, hal⟩, ⟨hφ, hrt, hrdi, hrdx, hrsi, hn0⟩⟩ :
      (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
  clear henv htsp hrbx h14 h15 hdf hS hB hal hφ hrt hrdi hrdx hrsi hn0
  xrun hk
  all_goals refine match E4 () with
    | ⟨⟨henv, htsp, hrbx, h14, h15, hdf, hS, hB, hal⟩, ⟨hφ, hrt, hrdi, hrdx, hrsi, hn0⟩⟩ => ?_
  case h.hf =>
    rename_i hnz
    have hc : c < a.a.p.recs.length := by
      rcases Nat.lt_or_ge c a.a.p.recs.length with h | h
      · exact h
      · exfalso; apply beq_eq_false_iff_ne.1 hnz; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, hrcx]; simp only [BitVec.toNat_ofNat]; omega
    have h6c : 6 * c ≤ w.rw.length := by omega
    have hrdS : RdOK s.regs.rsi.toBitVec 48 := by
      have := hwacc.2.2.2.1
      rw [hrsi]
      refine RdOK.within this ?_
      rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega
    have hdl : 6 ≤ (w.rw.drop (6 * c)).length := by rw [List.length_drop]; omega
    rw [← rs_join (shRecs a.a.hdr) w.rw c h6c, ← hrsi]
    have hk32 : a.a.p.k < 2 ^ 32 := by have := (lo32 a.a.hdr 0).isLt; rw [← hwok.2.1]; exact this
    have htg : ((w.rw.drop (6 * c)).getD 2 0#64 >>> 0).setWidth 32 = lo32 w.rw (6 * c + 2) := by
      rw [BitVec.ushiftRight_zero, getD_drop']
    have hnm : ((w.rw.drop (6 * c)).getD 0 0#64 >>> 0).setWidth 32 = lo32 w.rw (6 * c) := by
      rw [BitVec.ushiftRight_zero, getD_drop', Nat.add_zero]
    have htgt : (lo32 w.rw (6 * c + 2)).toNat = (a.a.p.recs[c]).tgt := hwok.2.2.2.2.2.2.2.2.2.1.2 c hc
    have hname : (lo32 w.rw (6 * c)).toNat = (a.a.p.recs[c]).cvR.name := hwok.2.2.2.2.2.2.2.2.1.2 c hc
    have hdx32 : (BitVec.setWidth 32 s.regs.rdx.toBitVec).toNat = a.a.p.k := by
      rw [BitVec.toNat_setWidth, hrdx, Nat.mod_eq_of_lt hk32]
    have hcs : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec - 1#32)).toNat =
        a.a.p.recs.length - (c + 1) := by
      rw [R6.dec32 hrcx (by omega) (by omega)]; omega
    have E5 := fun (_ : Unit) => (⟨⟨henv, htsp, hrbx, h14, h15, hdf, hS, hB, hal⟩, ⟨hφ, hrt, hrdi, hrdx, hrsi, hn0,
        hnz, hk32, htg⟩, ⟨hnm, htgt, hname, hdx32⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _))
    clear henv htsp hrbx h14 h15 hdf hS hB hal hφ hrt hrdi hrdx hrsi hn0 hnz hk32 htg hnm htgt hname hdx32
    xrun hk
    all_goals refine match E5 () with
      | ⟨⟨henv, htsp, hrbx, h14, h15, hdf, hS, hB, hal⟩, ⟨hφ, hrt, hrdi, hrdx, hrsi, hn0, hnz, hk32, htg⟩, ⟨hnm, htgt,
        hname, hdx32⟩⟩ => ?_
    case ht.h.h =>
      rename_i hlt
      xcut (.gaall w g wantAux n0 (c + 1))
      · refine ⟨?_, henv⟩
        refine ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, hex, hal, hwok, hwacc, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom,
          hlok⟩, haux, hall, hrdi, hrdx, hr13,
          ⟨by show s.regs.rsi.toBitVec + 48#64 = _; rw [hrsi, R6.rsi_step], hcs, by omega⟩, ?_⟩
        intro c' hc' hlt' hnt
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt') with h | h
        · exact hprev c' hc' h hnt
        · subst h
          exfalso; apply hnt
          rw [← htgt, ← hdx32]
          rw [htg] at hlt
          simp only [BitVec.ult, decide_eq_true_eq] at hlt
          exact hlt
      · rw [hrsi, rs_join _ _ _ h6c, hrbx] at hm
        simp only [mem, MemC, FrameM, W.cells, Lists, Slot24, Slot32, SlotB]
        xsep hm
      · simp only [meas]
        rw [R6.mul_step (A := (auxR a.a.p).length + 2) hc]; omega
    case h.hf.h.h =>
      rename_i hge _
      have hnt : ¬ (a.a.p.recs[c]).tgt < a.a.p.k := by
        rw [← htgt, ← hdx32]
        rw [htg] at hge
        simp only [BitVec.ult, decide_eq_false_iff_not] at hge
        exact hge
      xcut (.gascan w g wantAux n0 c 0)
      · refine ⟨?_, henv⟩
        refine ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, hex, hal, hwok, hwacc, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom,
          hlok⟩, haux, hall, hrdi, hrdx, hr13, ⟨hrsi, hrcx, hcle⟩, hprev, hc, hnt, ?_, rfl, Nat.zero_le _⟩
        show (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (6 * c) w.rw).getD 0 0#64 >>> 0))).toNat = _
        rw [hnm, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
        exact hname
      · rw [hrsi, rs_join _ _ _ h6c, hrbx] at hm
        simp only [mem, MemC, FrameM, W.cells, Lists, Slot24, Slot32, SlotB]
        xsep hm
      · simp only [meas]; omega
  case ht.h.h =>
    rename_i hz0 _ _
    have hcN : c = a.a.p.recs.length := by
      have h1 := congrArg BitVec.toNat hz0
      rw [BitVec.toNat_setWidth, hrcx] at h1
      simp only [BitVec.toNat_ofNat] at h1
      omega
    have hnd := H.hnd
    obtain ⟨s0, hs0, hargs0, hacc0⟩ := id hex
    obtain ⟨-, -, -, -, -, -, hneed, -⟩ := id hargs0
    obtain ⟨-, hra0, -, harea⟩ := id hacc0
    have hneed' : a.lo.toNat + (nd + 80) ≤ t.regs.rsp.toBitVec.toNat := by rw [← hs0]; exact hneed
    rw [hs0] at harea
    have hrspN : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
      have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
        rw [htsp, BitVec.toNat_add]; rfl
      have := t.regs.rsp.toBitVec.isLt
      have := s.regs.rsp.toBitVec.isLt
      omega
    have h8 : a.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
    rw [memRegion_split_below (n := 8) h8]
    have hrdi4 : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64 >>> 0)) <<< 2).toNat =
        4 * a.a.p.recs.length := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.ushiftRight_zero]
      have hw := hwok.2.2.2.1
      simp only [ShNR, lo32, BitVec.toNat_setWidth] at hw
      rw [Nat.mod_eq_of_lt (a := (a.a.hdr.getD 1 0#64).toNat % 2 ^ 32) (by omega), hw, Nat.shiftLeft_eq]
      omega
    have hstk : StackAt 0 (s.regs.rsp.toBitVec - 8#64) := by
      have h80 : StackAt 80 t.regs.rsp.toBitVec := harea.guard (slack := 80) (by omega)
      have e2 : s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 0 - (t.regs.rsp.toBitVec - BitVec.ofNat 64 80) =
          0#64 := by rw [htsp]; bv_omega
      exact ⟨h80.1.within (by rw [e2, BitVec.toNat_zero]; omega), h80.2.within (by rw [e2, BitVec.toNat_zero]; omega)⟩
    xcallHe H.hal with (⟨a.rb, g.top, a.rl⟩ : AllocArgs) (frame := F1)
    case hd => decide
    case hmem =>
      simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, h14, hS, show s.regs.rsp.toBitVec - (8 : BitVec 64) = s.regs.rsp.toBitVec - 8#64 from rfl]
      xent
    case hal =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => exact hdf
    case hargs => exact hroom
    case hacc =>
      simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h14, hS]; exact IbRoomAcc.mono hra0 hrt hroom.le2
    case hstk => exact hstk
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · exact any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm')))))
    case hret =>
      intro s' hres
      simp only [ibAllocC, afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hres ⊢
      refine R6.wpS_pure3 fun ⟨hfit, hrax⟩ => ?_
      rw [hrdi4] at hfit ⊢
      have hal8 := hroom.al_top
      have hall8 := hroom.al_lim
      have hrl := a.rl.isLt
      have hle2 := hroom.le2
      have hkk : g.top.toNat + round8 (4 * a.a.p.recs.length) < 2 ^ 64 := by unfold round8; omega
      have hfit8 : g.top.toNat + round8 (4 * a.a.p.recs.length) ≤ a.rl.toNat := by unfold round8; omega
      have htop' : (g.top + BitVec.ofNat 64 (round8 (4 * a.a.p.recs.length))).toNat =
          g.top.toNat + round8 (4 * a.a.p.recs.length) := by
        have hr8 : round8 (4 * a.a.p.recs.length) < 2 ^ 64 := by omega
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr8, Nat.mod_eq_of_lt hkk]
      refine wpS_conseq (M' := fun m => ∃ lv' : List (BitVec 32), lv'.length = a.a.p.recs.length ∧
        m ⊨ MemC T a w R ra t ⟨g.σ, g.x, g.φ, g.top + BitVec.ofNat 64 (round8 (4 * a.a.p.recs.length)), g.top, lv'⟩
          (some g.L) (some (BitVec.ofNat 32 n0)) none s.regs.rsp.toBitVec) ?_ ?_
      · intro m hm
        rw [h14, hS, hrbx, show s.regs.rsp.toBitVec - (8 : BitVec 64) = s.regs.rsp.toBitVec - 8#64 from rfl,
          memRegion_zero, emp_sepConj] at hm
        have hm2 : m ⊨ FrameM t ra a.rt (some g.L) (some (BitVec.ofNat 32 n0)) none s.regs.rsp.toBitVec ∗
            KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗
            IbRoom a.S a.rb (g.top + BitVec.ofNat 64 (round8 (4 * a.a.p.recs.length))) a.rl ∗ W.cells a.a w ∗
            (Lists a.rt g.L g.lv g.top ∗ memRegion g.top (round8 (4 * a.a.p.recs.length))) ∗
            (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
              memRegion a.lo (s.regs.rsp.toBitVec.toNat - 8 - a.lo.toNat)) ∗ R := by
          simp only [FrameM, W.cells, Lists, Slot24, Slot32, SlotB]
          xsep hm
        rw [← memRegion_split_below h8] at hm2
        have hm3 := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_right (sepConj_mono_left (lists_alloc _ hlok hkk))))))) hm2
        have hm4 := Satisfies.mono R6.ex_mid6 hm3
        obtain ⟨h, ⟨lv', hv⟩, hk'⟩ := hm4
        dsimp only at hv
        rw [pure_sepConj] at hv
        exact ⟨lv', hv.1, h, hv.2, hk'⟩
      refine wpS_exists fun lv' => ?_
      by_cases hlv : lv'.length = a.a.p.recs.length
      case neg => exact fun m h => absurd h.1 hlv
      refine wpS_conseq (fun m h => h.2) ?_
      simp only [MemC, FrameM, W.cells, Lists, Slot24, Slot32, SlotB]
      rw [← hrbx]
      have E6 := fun (_ : Unit) => (⟨⟨henv, htsp, hrbx, h14, h15, hdf, hS, hB, hal⟩, ⟨hφ, hrt, hrdi, hrdx, hrsi, hn0,
          hz0, hnd, hs0⟩, ⟨hneed, hneed', hrspN, h8, hrax, hal8, hall8, hrl, hle2⟩⟩ :
          (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
          _))
      clear henv htsp hrbx h14 h15 hdf hS hB hal hφ hrt hrdi hrdx hrsi hn0 hz0 hnd hs0 hneed hneed' hrspN h8 hrax hal8
        hall8 hrl hle2
      xrun hk
      all_goals refine match E6 () with
        | ⟨⟨henv, htsp, hrbx, h14, h15, hdf, hS, hB, hal⟩, ⟨hφ, hrt, hrdi, hrdx, hrsi, hn0, hz0, hnd, hs0⟩, ⟨hneed,
          hneed', hrspN, h8, hrax, hal8, hall8, hrl, hle2⟩⟩ => ?_
      have hchk2 : ∀ n ∈ (auxR a.a.p).map (·.cvR.name), n ∈ wantAux := by
        intro n hn
        obtain ⟨rc, hrc, rfl⟩ := List.mem_map.1 hn
        obtain ⟨hrc1, hrc2⟩ := List.mem_filter.1 hrc
        obtain ⟨c', hc', rfl⟩ := List.getElem_of_mem hrc1
        exact hprev c' hc' (by omega) (by simpa using hrc2)
      have hcx : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64 >>> 0))).toNat =
          a.a.p.recs.length := by
        rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
        exact hwok.2.2.2.1
      have hsi0 : a.a.hdr.getD 8 0#64 = shRecs a.a.hdr + BitVec.ofNat 64 (48 * 0) := by simp
      xcut (.nd w ⟨g.σ, g.x, g.φ, g.top + BitVec.ofNat 64 (round8 (4 * a.a.p.recs.length)), g.top, lv'⟩
        wantAux n0 g.L 0)
      · refine ⟨?_, henv⟩
        refine ⟨⟨htsp, hrbx, h14, h15, rfl, hkept, hS, hB, hex, hal, hwok, hwacc, hrep, hgeo, hka, hext, hφ, hext_pk,
          by show a.rt.toNat ≤ _; rw [htop']; omega,
          ⟨by show a.rb.toNat ≤ _; rw [htop']; have := hroom.le1; omega, by show _ ≤ a.rl.toNat; rw [htop']; exact hfit8,
            by show _ % 8 = 0; rw [htop']; unfold round8; omega, hroom.al_lim⟩,
          ⟨hrt, by show g.top.toNat + 4 * lv'.length ≤ _; rw [htop', hlv]; unfold round8; omega, by show _ < _; rw [htop']; exact hkk⟩⟩,
          hst5, ⟨hall, hchk2⟩, hn0, hrax, hsi0, hcx, rfl, Nat.zero_le _, hlv,
          fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      · rw [hrbx] at hm
        simp only [mem, MemC, FrameM, W.cells, Lists, Slot24, Slot32, SlotB]
        xsep hm
      · simp only [meas, stg]; omega

theorem r_gascanE {k : Nat} (hk : XInfixAt code k) {nd : Nat} (H : Hyps T nd) (a : IArgs T PinsA)
    (R : SepProp) (ra : Int64) (t : MachineData) (w : W) (g : G T) (wantAux : List Handle) (n0 : Handle) (c q : Nat) :
    (cutsE T nd a R ra t).Region ((pinsEC T nd).Outcome 0 a R ra t) (.gascan w g wantAux n0 c q) := by
  xenter hk
  obtain ⟨hpre, henv⟩ := hpre
  change g.x.env = a.x.env at henv
  obtain ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, hex, hal, hwok, hwacc, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom,
    hlok⟩, haux, hall, hrdi, hrdx, hr13, ⟨hrsi, hrcx, hcle⟩, hprev, hc, hntgt, hrax, hr8, hqle⟩ := hpre
  simp only [mem, MemC, FrameM, W.cells, Lists, Slot24, Slot32, SlotB] at hmem ⊢
  obtain ⟨hst5, hwl, hlvl, hlh, hn0, hown, hka2⟩ := id haux
  have hnR : a.a.p.recs.length < 2 ^ 32 := by
    have := (lo32 a.a.hdr 1).isLt; rw [← hwok.2.2.2.1]; exact this
  have hq32 : q < 2 ^ 32 := by have := List.length_filter_le (fun rc => !(rc.tgt < a.a.p.k)) a.a.p.recs; omega
  have E7 := fun (_ : Unit) => (⟨⟨henv, htsp, hrbx, h14, h15, hdf, hS, hB, hal⟩, ⟨hφ, hrt, hrdi, hrdx, hrsi, hntgt,
      hrax, hr8, hn0, hq32⟩⟩ :
      (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
  clear henv htsp hrbx h14 h15 hdf hS hB hal hφ hrt hrdi hrdx hrsi hntgt hrax hr8 hn0 hq32
  xrun hk
  all_goals refine match E7 () with
    | ⟨⟨henv, htsp, hrbx, h14, h15, hdf, hS, hB, hal⟩, ⟨hφ, hrt, hrdi, hrdx, hrsi, hntgt, hrax, hr8, hn0, hq32⟩⟩ => ?_
  case ht =>
    rename_i hge
    xend
    exact outE_end T ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 hdf hkept (R6.drop7 hm)
  case h.hf =>
    rename_i hlt
    have hA32' : (auxR a.a.p).length < 2 ^ 32 := by
      have := List.length_filter_le (fun rc => !(rc.tgt < a.a.p.k)) a.a.p.recs; omega
    have hqlt : q < (auxR a.a.p).length := by
      rw [R6.ult32 (by omega) (by omega), hr8, hr13] at hlt; simpa using hlt
    have hq : s.regs.r8.toBitVec.toNat < g.lv.length := by omega
    obtain ⟨s0, hs0, -, ⟨-, ⟨-, -, -, hwr⟩, -, -⟩⟩ := id hex
    have hrdL : RdOK s.regs.rdi.toBitVec (4 * g.lv.length) := by
      rw [hrdi]; exact R6.rdList hwr hlok.1 hlok.2.1 hroom.le2
    rw [← hrdi, R6.w32_cellB _ s.regs.r8.toBitVec g.lv hq]
    have hA32 : (auxR a.a.p).length < 2 ^ 32 := by
      have := List.length_filter_le (fun rc => !(rc.tgt < a.a.p.k)) a.a.p.recs; omega
    have E8 := fun (_ : Unit) => (⟨⟨henv, htsp, hrbx, h14, h15, hdf, hS, hB, hal⟩, ⟨hφ, hrt, hrdi, hrdx, hrsi, hntgt,
        hrax, hr8, hn0⟩, ⟨hq32, hlt, hs0⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _))
    clear henv htsp hrbx h14 h15 hdf hS hB hal hφ hrt hrdi hrdx hrsi hntgt hrax hr8 hn0 hq32 hlt hs0
    xrun hk
    all_goals refine match E8 () with
      | ⟨⟨henv, htsp, hrbx, h14, h15, hdf, hS, hB, hal⟩, ⟨hφ, hrt, hrdi, hrdx, hrsi, hntgt, hrax, hr8, hn0⟩, ⟨hq32,
        hlt, hs0⟩⟩ => ?_
    case h.hf.h =>
      rename_i hne
      xcut (.gascan w g wantAux n0 c (q + 1))
      · refine ⟨?_, henv⟩
        exact ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, hex, hal, hwok, hwacc, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom,
          hlok⟩, ⟨hst5, hwl, hlvl, hlh, hn0, hown, hka2⟩, hall, hrdi, hrdx, hr13, ⟨hrsi, hrcx, hcle⟩, hprev, hc, hntgt,
          hrax, R6.inc32 hr8 (by omega), by omega⟩
      · rw [← R6.w32_cellB _ s.regs.r8.toBitVec g.lv hq, hrdi] at hm
        simp only [mem, MemC, FrameM, W.cells, Lists, Slot24, Slot32, SlotB]
        xsep hm
      · simp only [meas]; omega
    case ht.h.h =>
      rename_i heq
      xcut (.gaall w g wantAux n0 (c + 1))
      · refine ⟨?_, henv⟩
        refine ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, hex, hal, hwok, hwacc, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom,
          hlok⟩, ⟨hst5, hwl, hlvl, hlh, hn0, hown, hka2⟩, hall, hrdi, hrdx, hr13, ⟨?_, ?_, by omega⟩, ?_⟩
        · show s.regs.rsi.toBitVec + 48#64 = _
          rw [hrsi, R6.rsi_step]
        · rw [R6.dec32 hrcx (by omega) (by omega)]; omega
        · intro c' hc' hlt' hnt
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt') with h | h
          · exact hprev c' hc' h hnt
          · subst h
            have hnm : (lo32 w.rw (6 * c')).toNat = (a.a.p.recs[c']).cvR.name := hwok.2.2.2.2.2.2.2.2.1.2 c' hc'
            have hn32 : (a.a.p.recs[c']).cvR.name < 2 ^ 32 := by rw [← hnm]; exact (lo32 w.rw (6 * c')).isLt
            have h1 := congrArg BitVec.toNat heq
            rw [BitVec.toNat_setWidth, hrax, Nat.mod_eq_of_lt hn32] at h1
            have h2 := hlh q hqlt
            rw [hr8] at h1
            rw [h1, h2]
            exact R6.getD_mem_of (by omega)
      · rw [← R6.w32_cellB _ s.regs.r8.toBitVec g.lv hq, hrdi] at hm
        simp only [mem, MemC, FrameM, W.cells, Lists, Slot24, Slot32, SlotB]
        xsep hm
      · simp only [meas]
        rw [R6.mul_step (A := (auxR a.a.p).length + 2) hc]; omega

end ConLecheX86.F2.Prove.F11.Pins.EC
