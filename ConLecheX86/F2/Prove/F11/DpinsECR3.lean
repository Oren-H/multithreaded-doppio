import ConLecheX86.F2.Prove.F11.DpinsR3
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
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DpinsR3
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

open ConLecheX86.F2.Prove.F11.Pins.R3

theorem r_wantallE {k : Nat} (hk : XInfixAt code k) {nd : Nat} (H : Hyps T nd) (a : IArgs T PinsA)
    (R : SepProp) (ra : Int64) (t : MachineData) (w : W) (g : G T) (want : List Handle) (j : Nat) :
    (cutsE T nd a R ra t).Region ((pinsEC T nd).Outcome 0 a R ra t) (.wantall w g want j) := by
  xenter hk
  obtain ⟨hpre, henv⟩ := hpre
  change g.x.env = a.x.env at henv
  obtain ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, hs0e, hal, hwok, hwacc, hrep, hgeo, hka,
    hext, hφ, hext_pk, hrt, hroom, hlok⟩, hwant, hown, hdi, hdx, hr8, hj, hprev⟩ := hpre
  have hhl : a.a.hdr.length = shWords := hwok.1
  have hlvl : g.lv.length = a.a.p.k := hwant.2.2.1
  have hwr : WrOK a.rt (a.rl.toNat - a.rt.toNat) := by
    obtain ⟨s0, -, -, hacc⟩ := hs0e; exact hacc.2.1.2.2.2
  have hk32 : a.a.p.k < 2 ^ 32 := by have := hwok.2.1; unfold ShK at this; rw [← this]; exact BitVec.isLt _
  have hrdL : RdOK s.regs.rdi.toBitVec (4 * g.lv.length) := by
    rw [hdi]; exact ConLecheX86.Prove.F11.Pins.R3.list_rd hwr hlok hroom.le2
  have hrdH : RdOK s.regs.rbx.toBitVec 72 := by rw [hrbx]; exact hwacc.1
  refine ConLecheX86.Prove.F11.Pins.R3.wpS_mem (M' := Satisfies ((((s.regs.rbx.toBitVec + 64#64) ↦₆₄ᵣ a.a.hdr.getD 8 0#64) ∗
      ((s.regs.rbx.toBitVec + 8#64) ↦₆₄ᵣ a.a.hdr.getD 1 0#64)) ∗
      (X86WP.Heap.pointsToWords32 s.regs.rdi.toBitVec g.lv ∗
        MemCL T a w R ra t g (some g.L) none none s.regs.rsp.toBitVec))) (fun m hm => ?_) ?_
  · have h1 := memC_ro T (ConLecheX86.Prove.F11.Pins.R3.hdr_cells a.a w hhl _ hrbx) hm
    rw [ConLecheX86.F2.Prove.F11.Pins.R3.memC_list] at h1
    have e : X86WP.Heap.pointsToWords32 g.L g.lv = X86WP.Heap.pointsToWords32 s.regs.rdi.toBitVec g.lv := by
      rw [hdi]
    rw [e] at h1; exact h1
  xrun hk
  ·
    rename_i hlt
    have hjk : j < a.a.p.k := by
      have h1 : (BitVec.setWidth 32 s.regs.r8.toBitVec).toNat < (BitVec.setWidth 32 s.regs.rdx.toBitVec).toNat := by
        simpa [BitVec.ult] using hlt
      simp only [BitVec.toNat_setWidth] at h1
      rw [Nat.mod_eq_of_lt (by omega : s.regs.r8.toBitVec.toNat < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : s.regs.rdx.toBitVec.toNat < 2 ^ 32)] at h1
      omega
    have hb : s.regs.r8.toBitVec.toNat < g.lv.length := by omega
    xrun hk
    xcut (.wantscan w g want j 0)
    · refine ⟨?_, henv⟩
      dsimp only [pre]
      refine ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, hs0e, hal, hwok, hwacc, hrep, hgeo, hka, hext, hφ, hext_pk, hrt,
        hroom, hlok⟩, hwant, hown, hdi, hdx, hr8, hjk, hprev, ?_, ?_, ?_, Nat.zero_le _⟩
      · show (BitVec.setWidth 64 (g.lv.getD s.regs.r8.toBitVec.toNat 0#32)).toNat = want.getD j 0
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hr8]
        exact hwant.2.2.2 j hjk
      · show a.a.hdr.getD 8 0#64 = shRecs a.a.hdr + BitVec.ofNat 64 (48 * 0)
        simp [shRecs]
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64))).toNat = a.a.p.recs.length - 0
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), Nat.sub_zero]
        exact hwok.2.2.2.1
    · exact memC_back T hdi hm
    · simp only [meas]; omega
  ·
    rename_i hge
    have hjk : j = a.a.p.k := by
      have h1 : ¬ (BitVec.setWidth 32 s.regs.r8.toBitVec).toNat < (BitVec.setWidth 32 s.regs.rdx.toBitVec).toNat := by
        simpa [BitVec.ult] using hge
      simp only [BitVec.toNat_setWidth] at h1
      rw [Nat.mod_eq_of_lt (by omega : s.regs.r8.toBitVec.toNat < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : s.regs.rdx.toBitVec.toNat < 2 ^ 32)] at h1
      omega
    have hnr : a.a.p.recs.length < 2 ^ 32 := by
      have := hwok.2.2.2.1; unfold ShNR at this; rw [← this]; exact BitVec.isLt _
    xcut (.gotall w g want 0)
    · refine ⟨?_, henv⟩
      dsimp only [pre]
      refine ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, hs0e, hal, hwok, hwacc, hrep, hgeo, hka, hext, hφ, hext_pk, hrt,
        hroom, hlok⟩, hwant, hown, ?_, hdi, hdx, ⟨?_, ?_, Nat.zero_le _⟩, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
      · intro n hn
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hn
        have := hprev i (by rw [hjk, ← hwant.2.1]; exact hi)
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
      · show a.a.hdr.getD 8 0#64 = shRecs a.a.hdr + BitVec.ofNat 64 (48 * 0)
        simp [shRecs]
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64))).toNat = a.a.p.recs.length - 0
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), Nat.sub_zero]
        exact hwok.2.2.2.1
    · exact memC_back T hdi hm
    · simp only [meas, stg, Nat.sub_zero]
      have : a.a.p.recs.length * (a.a.p.k + 2) ≤ 2 ^ 32 * (2 ^ 32 + 2) := Nat.mul_le_mul (by omega) (by omega)
      omega

theorem r_wantscanE {k : Nat} (hk : XInfixAt code k) {nd : Nat} (H : Hyps T nd) (a : IArgs T PinsA)
    (R : SepProp) (ra : Int64) (t : MachineData) (w : W) (g : G T) (want : List Handle) (j c : Nat) :
    (cutsE T nd a R ra t).Region ((pinsEC T nd).Outcome 0 a R ra t) (.wantscan w g want j c) := by
  xenter hk
  obtain ⟨hpre, henv⟩ := hpre
  change g.x.env = a.x.env at henv
  obtain ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, hs0e, hal, hwok, hwacc, hrep, hgeo, hka,
    hext, hφ, hext_pk, hrt, hroom, hlok⟩, hwant, hown, hdi, hdx, hr8, hj, hprev, hax, hrsi, hcx, hc⟩ := hpre
  obtain ⟨hhl, hK, hNC, hNR, hEl, hLg, hMs, hCs, hRN, hRT, -⟩ := id hwok
  have hrwl : w.rw.length = 6 * a.a.p.recs.length := hRN.1
  by_cases hcn : c < a.a.p.recs.length
  · have hrdR : RdOK s.regs.rsi.toBitVec 48 := by
      rw [hrsi]; exact hwacc.2.2.2.1.sub (48 * c) 48 (by omega)
    refine ConLecheX86.Prove.F11.Pins.R3.wpS_mem (M' := Satisfies (((s.regs.rsi.toBitVec ↦₆₄ᵣ w.rw.getD (6 * c) 0#64) ∗
        ((s.regs.rsi.toBitVec + 16#64) ↦₆₄ᵣ w.rw.getD (6 * c + 2) 0#64)) ∗
        MemC T a w R ra t g (some g.L) none none s.regs.rsp.toBitVec)) (fun m hm => ?_) ?_
    · rw [hrsi]; exact memC_ro T (ConLecheX86.Prove.F11.Pins.R3.rs_cells a.a w c (by omega)) hm
    have hnr : a.a.p.recs.length < 2 ^ 32 := by
      have := hwok.2.2.2.1; unfold ShNR at this; rw [← this]; exact BitVec.isLt _
    have hk32 : a.a.p.k < 2 ^ 32 := by have := hwok.2.1; unfold ShK at this; rw [← this]; exact BitVec.isLt _
    have hrc : s.regs.rcx.toBitVec.toNat ≠ 0 := by omega
    xrun hk
    ·
      rename_i hz
      exfalso
      have : (BitVec.setWidth 32 s.regs.rcx.toBitVec).toNat = 0 := by rw [hz]; rfl
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)] at this
      exact hrc this
    ·
      rename_i hne hge
      xcut (.wantscan w g want j (c + 1))
      · refine ⟨?_, henv⟩
        dsimp only [pre]
        exact ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, hs0e, hal, hwok, hwacc, hrep, hgeo, hka, hext, hφ, hext_pk, hrt,
          hroom, hlok⟩, hwant, hown, hdi, hdx, hr8, hj, hprev, hax, scan_next T hrsi hcx hcn hnr⟩
      · exact ConLecheX86.Prove.F11.Pins.R3.memC_drop (hm : m ⊨ _ ∗ MemC T a w R ra t g (some g.L) none none s.regs.rsp.toBitVec)
      · simp only [meas]; omega
    ·
      rename_i hne hlt heq
      have htgt : (a.a.p.recs[c]).tgt < a.a.p.k := by
        have h1 : (BitVec.setWidth 32 (w.rw.getD (6 * c + 2) 0#64)).toNat <
            (BitVec.setWidth 32 s.regs.rdx.toBitVec).toNat := by simpa [BitVec.ult] using hlt
        rw [show (BitVec.setWidth 32 (w.rw.getD (6 * c + 2) 0#64)).toNat = (a.a.p.recs[c]).tgt from hRT.2 c hcn,
          BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)] at h1
        omega
      have hname : want.getD j 0 = (a.a.p.recs[c]).cvR.name := by
        have h1 := congrArg BitVec.toNat heq
        rw [show (BitVec.setWidth 32 (w.rw.getD (6 * c) 0#64)).toNat = (a.a.p.recs[c]).cvR.name from hRN.2 c hcn,
          BitVec.toNat_setWidth] at h1
        have h2 : want.getD j 0 < 2 ^ 32 := by rw [← hwant.2.2.2 j hj]; exact BitVec.isLt _
        rw [hax, Nat.mod_eq_of_lt h2] at h1
        exact h1
      have hmem' : want.getD j 0 ∈ (ownR a.a.p).map (·.cvR.name) := by
        rw [hname]
        exact List.mem_map_of_mem (List.mem_filter.2 ⟨List.getElem_mem hcn, by simpa using htgt⟩)
      xcut (.wantall w g want (j + 1))
      · refine ⟨?_, henv⟩
        dsimp only [pre]
        refine ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, hs0e, hal, hwok, hwacc, hrep, hgeo, hka, hext, hφ, hext_pk, hrt,
          hroom, hlok⟩, hwant, hown, hdi, hdx, ?_, by omega, ?_⟩
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec + 1#32)).toNat = j + 1
          simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, hr8]
          omega
        · intro j' hj'
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | h
          · exact hprev j' h
          · rw [h]; exact hmem'
      · exact ConLecheX86.Prove.F11.Pins.R3.memC_drop (hm : m ⊨ _ ∗ MemC T a w R ra t g (some g.L) none none s.regs.rsp.toBitVec)
      · simp only [meas]
        have e : (a.a.p.k - j) * (a.a.p.recs.length + 2) =
            (a.a.p.k - (j + 1)) * (a.a.p.recs.length + 2) + (a.a.p.recs.length + 2) := by
          rw [show a.a.p.k - j = (a.a.p.k - (j + 1)) + 1 by omega, Nat.succ_mul]
        omega
    ·
      xcut (.wantscan w g want j (c + 1))
      · refine ⟨?_, henv⟩
        dsimp only [pre]
        exact ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, hs0e, hal, hwok, hwacc, hrep, hgeo, hka, hext, hφ, hext_pk, hrt,
          hroom, hlok⟩, hwant, hown, hdi, hdx, hr8, hj, hprev, hax, scan_next T hrsi hcx hcn hnr⟩
      · exact ConLecheX86.Prove.F11.Pins.R3.memC_drop (hm : m ⊨ _ ∗ MemC T a w R ra t g (some g.L) none none s.regs.rsp.toBitVec)
      · simp only [meas]; omega
  ·
    have hrc0 : s.regs.rcx.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hcx]; simp; omega)
    xrun hk
    · xend
      exact outE_end T ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 hdf hkept
        (memC_any T (hm : m ⊨ MemC T a w R ra t g (some g.L) none none s.regs.rsp.toBitVec))
    all_goals (rename_i hne; rw [hrc0] at hne; exact absurd hne (by decide))

end ConLecheX86.F2.Prove.F11.Pins.EC
