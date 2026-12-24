import ConLecheX86.F2.Prove.F11.DpinsR4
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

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

set_option maxHeartbeats 8000000 in
theorem r_gotallE {k : Nat} (hk : XInfixAt code k) {nd : Nat} (H : Hyps T nd) (a : IArgs T PinsA)
    (R : SepProp) (ra : Int64) (t : MachineData) (w : W) (g : G T) (want : List Handle) (c : Nat) :
    (cutsE T nd a R ra t).Region ((pinsEC T nd).Outcome 0 a R ra t) (.gotall w g want c) := by
  xenter hk
  obtain ⟨hpre, henv⟩ := hpre
  change g.x.env = a.x.env at henv
  obtain ⟨hcom, hwant, hown, hwin, hdi, hdx, ⟨hsi, hcx, hcle⟩, hgot⟩ := hpre
  obtain ⟨htsp, hbx, h14, h15, hdf, hkept, hS, hB, hs0, hal, hwok, hwacc, hrep, hgeo, hka, hext, hφ, hext_pk, hrt,
    hroom, hlok⟩ := hcom
  obtain ⟨hhl, hK, hNC, hNR, hEl, hLg, hMs, hCs, hRn, hRt, hvl, hvl32, hsb, hblk, hbt, hbb⟩ := id hwok
  obtain ⟨hst3, hwl, hlvl, hlh⟩ := id hwant
  have hk32 : a.a.p.k < 2 ^ 32 := by rw [← hK]; exact (lo32 _ _).isLt
  have hn32 : a.a.p.recs.length < 2 ^ 32 := by rw [← hNR]; exact (lo32 _ _).isLt
  obtain ⟨s0, hs0sp, ⟨-, -, -, -, hφt, hlim, hneed0, -⟩, ⟨-, hra0, -, harea0⟩⟩ := id hs0
  have hwr := hra0.2.2.2
  have hneed : a.lo.toNat + (nd + 80) ≤ t.regs.rsp.toBitVec.toNat := by rw [← hs0sp]; exact hneed0
  have harea : StackArea a.lo t.regs.rsp.toBitVec := by rw [← hs0sp]; exact harea0
  have hs72 : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 72 := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    lia
  have harea8 : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 80) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  obtain ⟨hsr80, hsw80⟩ := harea.guard (slack := 72) (by lia)
  have ht72 : t.regs.rsp.toBitVec - BitVec.ofNat 64 72 = s.regs.rsp.toBitVec := by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [ht72] at hsr80 hsw80
  obtain ⟨hsr88, hsw88⟩ := harea.guard (slack := 80) (by lia)
  have ht80 : t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 := by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [ht80] at hsr88 hsw88
  obtain ⟨hrdH, hrdM, -, hrdR, -, -⟩ := id hwacc
  simp only [mem, MemC, FrameM, Slot24, Slot32, SlotB]
  have E0 := fun (_ : Unit) => (⟨⟨henv, hdi, hdx, hsi, htsp, hbx, h14, h15, hdf⟩, ⟨hS, hB, hal, hφ, hrt, hvl, hsb,
      hk32, hs0sp⟩, ⟨hφt, hlim, hneed0, hneed, hs72, ht72, ht80⟩⟩ :
      (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
  clear henv hdi hdx hsi htsp hbx h14 h15 hdf hS hB hal hφ hrt hvl hsb hk32 hs0sp hφt hlim hneed0 hneed hs72 ht72 ht80
  xrun hk
  all_goals refine match E0 () with
    | ⟨⟨henv, hdi, hdx, hsi, htsp, hbx, h14, h15, hdf⟩, ⟨hS, hB, hal, hφ, hrt, hvl, hsb, hk32, hs0sp⟩, ⟨hφt, hlim,
      hneed0, hneed, hs72, ht72, ht80⟩⟩ => ?_
  case h.hf =>
    rename_i hnz
    have hcn : c < a.a.p.recs.length := by
      have : (BitVec.setWidth 32 s.regs.rcx.toBitVec).toNat ≠ 0 := by
        intro h0; simp only [beq_eq_false_iff_ne, ne_eq] at hnz
        exact hnz (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
      rw [BitVec.toNat_setWidth, hcx] at this
      lia
    have hrl : w.rw.length = 6 * a.a.p.recs.length := hRn.1
    have hrdS : RdOK s.regs.rsi.toBitVec 48 := by
      rw [hsi]; exact hrdR.sub _ _ (by rw [hrl]; lia)
    have e2 : shRecs a.a.hdr + BitVec.ofNat 64 (8 * (6 * c + 2)) = s.regs.rsi.toBitVec + 16#64 := by
      rw [hsi, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have e0 : shRecs a.a.hdr + BitVec.ofNat 64 (8 * (6 * c)) = s.regs.rsi.toBitVec := by
      rw [hsi, show 8 * (6 * c) = 48 * c by lia]
    have hX : W.cells a.a w ⊢ (((s.regs.rsi.toBitVec + 16#64) ↦₆₄ᵣ w.rw.getD (6 * c + 2) 0#64) ∗
        (s.regs.rsi.toBitVec ↦₆₄ᵣ w.rw.getD (6 * c) 0#64)) ∗ anyHeap :=
      entails_trans (R4.wc_rs a.a w) (entails_trans (sepConj_mono_left (R4.ro_two
        (ROPlain.pointsToWords64RO _ _) (R4.one_at (by lia) e2) (R4.one_at (by lia) e0)))
        (by rw [sepConj_assoc]; exact sepConj_mono_right (entails_anyHeap _)))
    refine wpS_conseq (fun m hm => R4.ro_front (ROPlain.wcells _ _) hX hm) ?_
    have htg := hRt.2 c hcn
    have hnm := hRn.2 c hcn
    have hdx32 : (BitVec.setWidth 32 s.regs.rdx.toBitVec).toNat = a.a.p.k := by
      rw [BitVec.toNat_setWidth, hdx]; lia
    have E1 := fun (_ : Unit) => (⟨⟨henv, hdi, hdx, hsi, htsp, hbx, h14, h15, hdf⟩, ⟨hS, hB, hal, hφ, hrt, hvl, hsb,
        hk32, hs0sp⟩, ⟨hφt, hlim, hneed0, hneed, hs72, ht72, ht80, hnz, e2, e0⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
        ∧ _))
    clear henv hdi hdx hsi htsp hbx h14 h15 hdf hS hB hal hφ hrt hvl hsb hk32 hs0sp hφt hlim hneed0 hneed hs72 ht72
      ht80 hnz e2 e0
    xrun hk
    all_goals refine match E1 () with
      | ⟨⟨henv, hdi, hdx, hsi, htsp, hbx, h14, h15, hdf⟩, ⟨hS, hB, hal, hφ, hrt, hvl, hsb, hk32, hs0sp⟩, ⟨hφt, hlim,
        hneed0, hneed, hs72, ht72, ht80, hnz, e2, e0⟩⟩ => ?_
    case h.hf.h.h =>
      rename_i hlt _
      have htk : (a.a.p.recs[c]).tgt < a.a.p.k := by
        simp only [BitVec.ult, decide_eq_true_eq] at hlt
        rw [hdx32] at hlt; rw [← htg]; exact hlt
      xcut (.gotscan w g want c 0)
      · refine ⟨?_, henv⟩
        refine ⟨⟨htsp, hbx, h14, h15, hdf, hkept, hS, hB, hs0, hal, hwok, hwacc, hrep, hgeo, hka, hext, hφ, hext_pk, hrt,
          hroom, hlok⟩, hwant, hown, hwin, hdi, hdx, ⟨hsi, hcx, hcle⟩, hgot, hcn, htk, ?_, rfl, Nat.zero_le _⟩
        show (BitVec.setWidth 64 (BitVec.setWidth 32 (w.rw.getD (6 * c) 0#64))).toNat = _
        rw [← hnm, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
      · have hm' := SepProp.Satisfies.drop_left hm
        simp only [mem, MemC, FrameM, Slot24, Slot32, SlotB]
        xsep hm'
      · show meas T a _ < meas T a _
        simp only [meas]
        lia
    case ht.h.h =>
      rename_i hge
      have htk : ¬ (a.a.p.recs[c]).tgt < a.a.p.k := by
        simp only [BitVec.ult, decide_eq_false_iff_not] at hge
        rw [hdx32] at hge; rw [← htg]; exact hge
      xcut (.gotall w g want (c + 1))
      · refine ⟨?_, henv⟩
        refine ⟨⟨htsp, hbx, h14, h15, hdf, hkept, hS, hB, hs0, hal, hwok, hwacc, hrep, hgeo, hka, hext, hφ, hext_pk, hrt,
          hroom, hlok⟩, hwant, hown, hwin, hdi, hdx, ⟨?_, ?_, by lia⟩, ?_⟩
        · show s.regs.rsi.toBitVec + 48#64 = _
          rw [hsi, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec - 1#32)).toNat = _
          simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, hcx]
          lia
        · intro c' hc' hlt' htg'
          rcases Nat.lt_succ_iff_lt_or_eq.1 hlt' with h | h
          · exact hgot c' hc' h htg'
          · subst h; exact absurd htg' htk
      · have hm' := SepProp.Satisfies.drop_left hm
        simp only [mem, MemC, FrameM, Slot24, Slot32, SlotB]
        xsep hm'
      · show meas T a _ < meas T a _
        simp only [meas]
        rw [show a.a.p.recs.length - c = (a.a.p.recs.length - (c + 1)) + 1 by lia, Nat.add_mul]
        lia
  case ht =>
    rename_i hz
    have hcN : c = a.a.p.recs.length := by
      have := congrArg BitVec.toNat hz
      rw [BitVec.toNat_setWidth, hcx] at this
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
      lia
    have hhl9 : a.a.hdr.length = 9 := hhl
    have eh0 : a.a.pa + BitVec.ofNat 64 (8 * 0) = s.regs.rbx.toBitVec := by rw [hbx]; simp
    have eh1 : a.a.pa + BitVec.ofNat 64 (8 * 1) = s.regs.rbx.toBitVec + 8#64 := by rw [hbx]
    have eh6 : a.a.pa + BitVec.ofNat 64 (8 * 6) = s.regs.rbx.toBitVec + 48#64 := by rw [hbx]
    have hrdB : RdOK s.regs.rbx.toBitVec 72 := by rw [hbx]; exact hrdH
    by_cases hk0 : a.a.p.k = 0
    · have hXh : W.cells a.a w ⊢ ((s.regs.rbx.toBitVec ↦₆₄ᵣ a.a.hdr.getD 0 0#64) ∗
          ((s.regs.rbx.toBitVec + 8#64) ↦₆₄ᵣ a.a.hdr.getD 1 0#64)) ∗ anyHeap :=
        entails_trans (R4.wc_hdr a.a w) (entails_trans (sepConj_mono_left (R4.ro_two
          (ROPlain.pointsToWords64RO _ _) (R4.one_at (by lia) eh0) (R4.one_at (by lia) eh1)))
          (by rw [sepConj_assoc]; exact sepConj_mono_right (entails_anyHeap _)))
      refine wpS_conseq (fun m hm => R4.ro_front (ROPlain.wcells _ _) hXh hm) ?_
      have E2 := fun (_ : Unit) => (⟨⟨henv, hdi, hdx, hsi, htsp, hbx, h14, h15, hdf⟩, ⟨hS, hB, hal, hφ, hrt, hvl, hsb,
          hk32, hs0sp⟩, ⟨hφt, hlim, hneed0, hneed, hs72, ht72, ht80, hz, eh0⟩, ⟨eh1, eh6, hk0⟩⟩ :
          (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
          _) ∧ (_ ∧ _ ∧ _))
      clear henv hdi hdx hsi htsp hbx h14 h15 hdf hS hB hal hφ hrt hvl hsb hk32 hs0sp hφt hlim hneed0 hneed hs72 ht72
        ht80 hz eh0 eh1 eh6 hk0
      xstep 4
      all_goals refine match E2 () with
        | ⟨⟨henv, hdi, hdx, hsi, htsp, hbx, h14, h15, hdf⟩, ⟨hS, hB, hal, hφ, hrt, hvl, hsb, hk32, hs0sp⟩, ⟨hφt, hlim,
          hneed0, hneed, hs72, ht72, ht80, hz, eh0⟩, ⟨eh1, eh6, hk0⟩⟩ => ?_
      case ht =>
        rename_i hne
        exfalso
        have hK' : (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64)).toNat = a.a.p.k := hK
        have h0 : BitVec.setWidth 32 (a.a.hdr.getD 0 0#64) = 0#32 :=
          BitVec.eq_of_toNat_eq (by rw [hK', hk0]; rfl)
        rw [h0] at hne; simp at hne
      case h.h.hf =>
        r4callKF2 H.hna with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, ()⟩ : KArgs T.V Unit) (frame := F1)
        case hmem =>
          simp only [ConLecheX86.F2.Prove.F7.KAt]
          xent
        case h14 => show s.regs.r14.toBitVec = a.S; rw [h14]; exact hS
        case h15 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
        case hregs => trivial
        case hrep => exact hrep
        case hn => exact Nat.le_trans hφ hφt
        case htop => exact Nat.le_trans hφ hφt
        case hlo => exact hlim
        case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
        case hacc => exact hka
        case hxacc => trivial
        case harea => exact harea8
        case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept (R4.toEnd2 (by xent) hm')))
          · rw [F7.callEntry_r14]; exact h14
          · rw [F7.callEntry_r15]; exact h15
        case hret =>
          intro s1 v σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
          simp only [ConLecheX86.F2.Prove.F7.KAt]
          have E3 := fun (_ : Unit) => (⟨⟨henv, hdi, hdx, hsi, htsp, hbx, h14, h15, hdf⟩, ⟨hS, hB, hal, hφ, hrt, hvl,
              hsb, hk32, hs0sp⟩, ⟨hφt, hlim, hneed0, hneed, hs72, ht72, ht80, hz, eh0⟩, ⟨eh1, eh6, hk0⟩⟩ :
              (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
              _ ∧ _) ∧ (_ ∧ _ ∧ _))
          clear henv hdi hdx hsi htsp hbx h14 h15 hdf hS hB hal hφ hrt hvl hsb hk32 hs0sp hφt hlim hneed0 hneed hs72
            ht72 ht80 hz eh0 eh1 eh6 hk0
          xrun hk
          all_goals refine match E3 () with
            | ⟨⟨henv, hdi, hdx, hsi, htsp, hbx, h14, h15, hdf⟩, ⟨hS, hB, hal, hφ, hrt, hvl, hsb, hk32, hs0sp⟩, ⟨hφt,
              hlim, hneed0, hneed, hs72, ht72, ht80, hz, eh0⟩, ⟨eh1, eh6, hk0⟩⟩ => ?_
          have h8 : a.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
          rw [memRegion_split_below (n := 8) h8]
          xcallHe H.hal with (⟨a.rb, g.top, a.rl⟩ : AllocArgs) (frame := F2)
          case hd => decide
          case hmem =>
            simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            rw [memRegion_zero, h14, hS]
            xent
          case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
          case hdf => first | rfl | exact hdf
          case hargs => exact hroom
          case hacc =>
            simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
            rw [h14, hS]; exact hra0.mono hrt hroom.le2
          case hstk =>
            show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
            exact ⟨hsr88.within (by simp), hsw88.within (by simp)⟩
          case hend =>
            intro ra' a' s' hends hm'
            refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hends ?_ ?_ hkept (R4.toEnd2 (by xent) hm')))
            · rw [F7.callEntry_r14]; exact h14
            · rw [F7.callEntry_r15]; exact h15
          case hret =>
            intro s3 hres3
            simp only [ibAllocC, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hres3 ⊢
            obtain ⟨hrax3, -⟩ := hres3
            refine R4.wpS_pure3 fun hp3 => ?_
            have hfit := hp3.1
            have hK0 : (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64)).toNat = a.a.p.k := hK
            have hNR0 : (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64)).toNat = a.a.p.recs.length := hNR
            have hkA : a.a.p.k + (auxR a.a.p).length = a.a.p.recs.length := by
              have := R4.own_aux a.a.p; lia
            have hd : (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64) - BitVec.setWidth 32 (a.a.hdr.getD 0 0#64)).toNat =
                (auxR a.a.p).length := by
              rw [R4.sub32 (by lia), hK0, hNR0]; lia
            have hr13 := R4.ext64 (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64) - BitVec.setWidth 32 (a.a.hdr.getD 0 0#64))
            rw [hd] at hr13
            have hN := R4.shl2 (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64) - BitVec.setWidth 32 (a.a.hdr.getD 0 0#64))
            rw [hd] at hN
            rw [hN] at hfit ⊢
            have hrl := a.rl.isLt
            have hr8le : round8 (4 * (auxR a.a.p).length) ≤ a.rl.toNat - g.top.toNat := by
              have h1 := hroom.al_top; have h2 := hroom.al_lim; have h3 := hroom.le2
              unfold round8; lia
            have hr8m : round8 (4 * (auxR a.a.p).length) % 8 = 0 := by unfold round8; lia
            have hr8ge : 4 * (auxR a.a.p).length ≤ round8 (4 * (auxR a.a.p).length) := by unfold round8; lia
            have htop' : (g.top + BitVec.ofNat 64 (round8 (4 * (auxR a.a.p).length))).toNat =
                g.top.toNat + round8 (4 * (auxR a.a.p).length) := by
              have h3 := hroom.le2
              rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
            have hL := lists_alloc (auxR a.a.p).length hlok (by have h3 := hroom.le2; lia)
            refine R4.wpS_alloc hL fun lv' hlv' => ?_
            have E4 := fun (_ : Unit) => (⟨⟨henv, hdi, hdx, hsi, htsp, hbx, h14, h15, hdf⟩, ⟨hS, hB, hal, hφ, hrt,
                hvl, hsb, hk32, hs0sp⟩, ⟨hφt, hlim, hneed0, hneed, hs72, ht72, ht80, hz, eh0⟩, ⟨eh1, eh6, hk0⟩⟩ :
                (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
                ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _))
            clear henv hdi hdx hsi htsp hbx h14 h15 hdf hS hB hal hφ hrt hvl hsb hk32 hs0sp hφt hlim hneed0 hneed hs72
              ht72 ht80 hz eh0 eh1 eh6 hk0
            xrun hk
            all_goals refine match E4 () with
              | ⟨⟨henv, hdi, hdx, hsi, htsp, hbx, h14, h15, hdf⟩, ⟨hS, hB, hal, hφ, hrt, hvl, hsb, hk32, hs0sp⟩, ⟨hφt,
                hlim, hneed0, hneed, hs72, ht72, ht80, hz, eh0⟩, ⟨eh1, eh6, hk0⟩⟩ => ?_
            obtain ⟨hv1, hd1⟩ := id hres1
            have hv1' : s1.regs.rax.toBitVec.toNat = v := hv1
            have hc32 : BitVec.setWidth 32 s1.regs.rax.toBitVec = BitVec.ofNat 32 v := by
              apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hv1']
            have hmem0 : a.a.p.members = [] := List.length_eq_zero_iff.mp hk0
            xcut (.mk w ⟨σ1, x1, φ1, g.top + BitVec.ofNat 64 (round8 (4 * (auxR a.a.p).length)), g.top, lv'⟩
              want g.σ v σ1 0 [])
            · refine ⟨?_, (kgeom_env hgeo1).trans henv⟩
              refine ⟨⟨htsp, hbx, h14, h15, ?_, hkept, hS, hB, hs0, hal, hwok, hwacc, hrep1,
                ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1), ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo1,
                ⟨fun h e he => hext1.nodes h e (hext.nodes h e he), Nat.le_trans hext.top hext1.top,
                  hext1.cap.trans hext.cap, hext1.ctx.trans hext.ctx⟩, Nat.le_trans hφ1 hφ,
                ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk, ?_, ?_, ?_⟩,
                ⟨hst3, ⟨?_, hwin, ?_⟩, ?_, hd1⟩, R4.lt32_of_decodeN hrep1.1.wf hd1, hd1, hown, hkA, hr13, rfl,
                Nat.zero_le _, hlv', rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
              · first | rfl | exact hdf
              · show a.rt.toNat ≤ (g.top + _).toNat
                rw [htop']; lia
              · have h1 := hroom.le1; have h2 := hroom.al_top; have h3 := hroom.le2
                exact ⟨by rw [htop']; lia, by rw [htop']; lia, by rw [htop']; lia, hroom.al_lim⟩
              · refine ⟨hrt, ?_, ?_⟩
                · show g.top.toNat + 4 * lv'.length ≤ (g.top + _).toNat
                  rw [htop', hlv']; lia
                · exact (g.top + _).isLt
              · rw [List.length_map, hown, hwl]
              · intro n hn
                obtain ⟨rc, hrc, rfl⟩ := List.mem_map.mp hn
                obtain ⟨hrc1, hrc2⟩ := List.mem_filter.mp hrc
                obtain ⟨c', hc', hget⟩ := List.getElem_of_mem hrc1
                subst hget
                exact hgot c' hc' (by lia) (by simpa using hrc2)
              · show (match a.a.p.members with
                  | [] => @internNNodeF2 RState T.I .anonymous
                  | ms :: _ => pure ms.cvT.name) g.σ = .ok (v, σ1)
                rw [hmem0]; exact mkNAnon_ok T hM1
            · rw [hrax3, hc32, h14, hS] at hm
              simp only [mem, MemC, FrameM, Slot24, Slot32, SlotB]
              rw [memRegion_split_below (n := 8) h8]
              xsep hm
            · show meas T a _ < meas T a _
              simp only [meas, stg]; lia
    ·
      obtain ⟨s0', -, ⟨-, -, ⟨-, hlive⟩, -⟩, -⟩ := id hs0
      obtain ⟨m0, ms', hmem1⟩ : ∃ m0 ms', a.a.p.members = m0 :: ms' := by
        cases h : a.a.p.members with
        | nil => exact absurd (by simp [BlockShape.k, h]) hk0
        | cons m0 ms' => exact ⟨m0, ms', rfl⟩
      have hmwl : 0 < w.mw.length := by rw [hMs.1]; lia
      have hrdM8 : RdOK (a.a.hdr.getD 6 0#64) 8 := by
        refine hrdM.within ?_
        show (a.a.hdr.getD 6 0#64 - a.a.hdr.getD 6 0#64).toNat + 8 ≤ 8 * w.mw.length
        rw [BitVec.sub_self, BitVec.toNat_zero]; lia
      have em0 : shMembers a.a.hdr + BitVec.ofNat 64 (8 * 0) = a.a.hdr.getD 6 0#64 := by simp
      have hXh : W.cells a.a w ⊢ ((s.regs.rbx.toBitVec ↦₆₄ᵣ a.a.hdr.getD 0 0#64) ∗
          ((s.regs.rbx.toBitVec + 8#64) ↦₆₄ᵣ a.a.hdr.getD 1 0#64)) ∗ anyHeap :=
        entails_trans (R4.wc_hdr a.a w) (entails_trans (sepConj_mono_left (R4.ro_two
          (ROPlain.pointsToWords64RO _ _) (R4.one_at (by lia) eh0) (R4.one_at (by lia) eh1)))
          (by rw [sepConj_assoc]; exact sepConj_mono_right (entails_anyHeap _)))
      have hX6 : W.cells a.a w ⊢ ((s.regs.rbx.toBitVec + 48#64) ↦₆₄ᵣ a.a.hdr.getD 6 0#64) ∗ anyHeap :=
        entails_trans (R4.wc_hdr a.a w) (entails_trans (sepConj_mono_left (R4.one_at (by lia) eh6))
          (by rw [sepConj_assoc]; exact sepConj_mono_right (entails_anyHeap _)))
      have hXm : W.cells a.a w ⊢ ((a.a.hdr.getD 6 0#64) ↦₆₄ᵣ w.mw.getD 0 0#64) ∗ anyHeap :=
        entails_trans (R4.wc_ms a.a w) (entails_trans (sepConj_mono_left (R4.one_at (j := 0) hmwl em0))
          (by rw [sepConj_assoc]; exact sepConj_mono_right (entails_anyHeap _)))
      have hX4 := R4.ro_two (ROPlain.wcells _ _) hXh (R4.ro_two (ROPlain.wcells _ _) hX6 hXm)
      refine wpS_conseq (fun m hm => R4.ro_front (ROPlain.wcells _ _) hX4 hm) ?_
      have E5 := fun (_ : Unit) => (⟨⟨henv, hdi, hdx, hsi, htsp, hbx, h14, h15, hdf⟩, ⟨hS, hB, hal, hφ, hrt, hvl, hsb,
          hk32, hs0sp⟩, ⟨hφt, hlim, hneed0, hneed, hs72, ht72, ht80, hz, eh0⟩, ⟨eh1, eh6, hk0, hmem1, em0⟩⟩ :
          (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
          _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _))
      clear henv hdi hdx hsi htsp hbx h14 h15 hdf hS hB hal hφ hrt hvl hsb hk32 hs0sp hφt hlim hneed0 hneed hs72 ht72
        ht80 hz eh0 eh1 eh6 hk0 hmem1 em0
      xrun hk
      all_goals refine match E5 () with
        | ⟨⟨henv, hdi, hdx, hsi, htsp, hbx, h14, h15, hdf⟩, ⟨hS, hB, hal, hφ, hrt, hvl, hsb, hk32, hs0sp⟩, ⟨hφt, hlim,
          hneed0, hneed, hs72, ht72, ht80, hz, eh0⟩, ⟨eh1, eh6, hk0, hmem1, em0⟩⟩ => ?_
      case h.h.hf =>
        rename_i h0
        exfalso
        have hK' : (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64)).toNat = a.a.p.k := hK
        have := congrArg BitVec.toNat h0
        rw [hK'] at this
        exact hk0 (by simpa using this)
      case ht.h.h.h.h.h.h.h =>
        have hdn : (g.σ.store.decodeN m0.cvT.name).isSome :=
          ConLecheX86.Link.isSome_decodeN_ext hext (hlive m0 (by rw [hmem1]; exact List.mem_cons_self))
        have hc32 : BitVec.setWidth 32 (w.mw.getD 0 0#64) = BitVec.ofNat 32 m0.cvT.name := by
          have h1 : (lo32 w.mw (5 * 0)).toNat = a.a.p.memberNames.getD 0 0 := hMs.2 0 (by lia)
          have h2 : a.a.p.memberNames.getD 0 0 = m0.cvT.name := by simp [BlockShape.memberNames, hmem1]
          have h1' : (BitVec.setWidth 32 (w.mw.getD 0 0#64)).toNat = m0.cvT.name := by rw [← h2]; exact h1
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, h1', Nat.mod_eq_of_lt (by rw [← h1']; exact BitVec.isLt _)]
        refine wpS_conseq (fun m hm => R4.drop2 hm) ?_
        have h8 : a.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
        rw [memRegion_split_below (n := 8) h8]
        xcallHe H.hal with (⟨a.rb, g.top, a.rl⟩ : AllocArgs) (frame := F3)
        case hd => decide
        case hmem =>
          simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [memRegion_zero, h14, hS]
          xent
        case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
        case hdf => first | rfl | exact hdf
        case hargs => exact hroom
        case hacc =>
          simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [h14, hS]; exact hra0.mono hrt hroom.le2
        case hstk =>
          show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
          exact ⟨hsr88.within (by simp), hsw88.within (by simp)⟩
        case hend =>
          intro ra' a' s' hends hm'
          refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hends ?_ ?_ hkept (R4.toEnd2 (by xent) hm')))
          · rw [F7.callEntry_r14]; exact h14
          · rw [F7.callEntry_r15]; exact h15
        case hret =>
          intro s3 hres3
          simp only [ibAllocC, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hres3 ⊢
          obtain ⟨hrax3, -⟩ := hres3
          refine R4.wpS_pure3 fun hp3 => ?_
          have hfit := hp3.1
          have hK0 : (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64)).toNat = a.a.p.k := hK
          have hNR0 : (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64)).toNat = a.a.p.recs.length := hNR
          have hkA : a.a.p.k + (auxR a.a.p).length = a.a.p.recs.length := by
            have := R4.own_aux a.a.p; lia
          have hd : (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64) - BitVec.setWidth 32 (a.a.hdr.getD 0 0#64)).toNat =
              (auxR a.a.p).length := by
            rw [R4.sub32 (by lia), hK0, hNR0]; lia
          have hr13 := R4.ext64 (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64) - BitVec.setWidth 32 (a.a.hdr.getD 0 0#64))
          rw [hd] at hr13
          have hN := R4.shl2 (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64) - BitVec.setWidth 32 (a.a.hdr.getD 0 0#64))
          rw [hd] at hN
          rw [hN] at hfit ⊢
          have hrl := a.rl.isLt
          have hr8le : round8 (4 * (auxR a.a.p).length) ≤ a.rl.toNat - g.top.toNat := by
            have h1 := hroom.al_top; have h2 := hroom.al_lim; have h3 := hroom.le2
            unfold round8; lia
          have hr8m : round8 (4 * (auxR a.a.p).length) % 8 = 0 := by unfold round8; lia
          have hr8ge : 4 * (auxR a.a.p).length ≤ round8 (4 * (auxR a.a.p).length) := by unfold round8; lia
          have htop' : (g.top + BitVec.ofNat 64 (round8 (4 * (auxR a.a.p).length))).toNat =
              g.top.toNat + round8 (4 * (auxR a.a.p).length) := by
            have h3 := hroom.le2
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
          have hL := lists_alloc (auxR a.a.p).length hlok (by have h3 := hroom.le2; lia)
          refine R4.wpS_alloc2 (Rest := ?Rest) ?hM hL ?hk
          case hM => xent
          case hk =>
            intro lv' hlv'
            have E6 := fun (_ : Unit) => (⟨⟨henv, hdi, hdx, hsi, htsp, hbx, h14, h15, hdf⟩, ⟨hS, hB, hal, hφ, hrt,
                hvl, hsb, hk32, hs0sp⟩, ⟨hφt, hlim, hneed0, hneed, hs72, ht72, ht80, hz, eh0⟩, ⟨eh1, eh6, hk0, hmem1,
                em0⟩⟩ :
                (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
                ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _))
            clear henv hdi hdx hsi htsp hbx h14 h15 hdf hS hB hal hφ hrt hvl hsb hk32 hs0sp hφt hlim hneed0 hneed hs72
              ht72 ht80 hz eh0 eh1 eh6 hk0 hmem1 em0
            xrun hk
            all_goals refine match E6 () with
              | ⟨⟨henv, hdi, hdx, hsi, htsp, hbx, h14, h15, hdf⟩, ⟨hS, hB, hal, hφ, hrt, hvl, hsb, hk32, hs0sp⟩, ⟨hφt,
                hlim, hneed0, hneed, hs72, ht72, ht80, hz, eh0⟩, ⟨eh1, eh6, hk0, hmem1, em0⟩⟩ => ?_
            xcut (.mk w ⟨g.σ, g.x, g.φ, g.top + BitVec.ofNat 64 (round8 (4 * (auxR a.a.p).length)), g.top, lv'⟩
              want g.σ m0.cvT.name g.σ 0 [])
            · refine ⟨?_, henv⟩
              refine ⟨⟨htsp, hbx, h14, h15, ?_, hkept, hS, hB, hs0, hal, hwok, hwacc, hrep, hgeo, hka, hext, hφ, hext_pk,
                ?_, ?_, ?_⟩, ⟨hst3, ⟨?_, hwin, ?_⟩, ?_, hdn⟩, R4.lt32_of_decodeN hrep.1.wf hdn, hdn, hown, hkA, hr13,
                rfl, Nat.zero_le _, hlv', rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
              · first | rfl | exact hdf
              · show a.rt.toNat ≤ (g.top + _).toNat
                rw [htop']; lia
              · have h1 := hroom.le1; have h2 := hroom.al_top; have h3 := hroom.le2
                exact ⟨by rw [htop']; lia, by rw [htop']; lia, by rw [htop']; lia, hroom.al_lim⟩
              · refine ⟨hrt, ?_, ?_⟩
                · show g.top.toNat + 4 * lv'.length ≤ (g.top + _).toNat
                  rw [htop', hlv']; lia
                · exact (g.top + _).isLt
              · rw [List.length_map, hown, hwl]
              · intro n hn
                obtain ⟨rc, hrc, rfl⟩ := List.mem_map.mp hn
                obtain ⟨hrc1, hrc2⟩ := List.mem_filter.mp hrc
                obtain ⟨c', hc', hget⟩ := List.getElem_of_mem hrc1
                subst hget
                exact hgot c' hc' (by lia) (by simpa using hrc2)
              · show (match a.a.p.members with
                  | [] => @internNNodeF2 RState T.I .anonymous
                  | ms :: _ => pure ms.cvT.name) g.σ = .ok (m0.cvT.name, g.σ)
                rw [hmem1]; rfl
            · rw [hrax3, hc32, h14, hS] at hm
              simp only [mem, MemC, FrameM, Slot24, Slot32, SlotB]
              rw [memRegion_split_below (n := 8) h8]
              xsep hm
            · show meas T a _ < meas T a _
              simp only [meas, stg]; lia

theorem r_gotscanE {k : Nat} (hk : XInfixAt code k) {nd : Nat} (H : Hyps T nd) (a : IArgs T PinsA)
    (R : SepProp) (ra : Int64) (t : MachineData) (w : W) (g : G T) (want : List Handle) (c q : Nat) :
    (cutsE T nd a R ra t).Region ((pinsEC T nd).Outcome 0 a R ra t) (.gotscan w g want c q) := by
  xenter hk
  obtain ⟨hpre, henv⟩ := hpre
  change g.x.env = a.x.env at henv
  obtain ⟨hcom, hwant, hown, hwin, hdi, hdx, ⟨hsi, hcx, hcle⟩, hgot, hc, htgt, hax, h8, hq⟩ := hpre
  obtain ⟨htsp, hbx, h14, h15, hdf, hkept, hS, hB, hs0, hal, hwok, hwacc, hrep, hgeo, hka, hext, hφ, hext_pk, hrt,
    hroom, hlok⟩ := hcom
  obtain ⟨hhl, hK, hNC, hNR, hEl, hLg, hMs, hCs, hRn, hRt, hvl, hvl32, hsb, hblk, hbt, hbb⟩ := id hwok
  obtain ⟨hst3, hwl, hlvl, hlh⟩ := id hwant
  have hk32 : a.a.p.k < 2 ^ 32 := by rw [← hK]; exact (lo32 _ _).isLt
  have hn32 : a.a.p.recs.length < 2 ^ 32 := by rw [← hNR]; exact (lo32 _ _).isLt
  obtain ⟨s0, -, -, ⟨-, ⟨-, -, -, hwr⟩, -, -⟩⟩ := id hs0
  have hrdL : RdOK s.regs.rdi.toBitVec (4 * g.lv.length) := hdi ▸ R4.listRd hwr hlok hroom.le2
  simp only [mem, MemC, FrameM, Lists, W32, W.cells, Slot24, Slot32, SlotB]
  rw [← hdi]
  have E7 := fun (_ : Unit) => (⟨⟨henv, hdi, hdx, hsi, htgt, hax, h8, hq, htsp⟩, ⟨hbx, h14, h15, hdf, hS, hB, hal, hφ,
      hrt⟩, ⟨hvl, hsb, hk32⟩⟩ :
      (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _))
  clear henv hdi hdx hsi htgt hax h8 hq htsp hbx h14 h15 hdf hS hB hal hφ hrt hvl hsb hk32
  xrun hk
  all_goals refine match E7 () with
    | ⟨⟨henv, hdi, hdx, hsi, htgt, hax, h8, hq, htsp⟩, ⟨hbx, h14, h15, hdf, hS, hB, hal, hφ, hrt⟩, ⟨hvl, hsb,
      hk32⟩⟩ => ?_
  case ht =>
    xend
    exact outE_end T ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 hdf hkept (R4.toEnd (by xent) hm)
  case h.hf =>
    rename_i hlt
    have hqk : q < a.a.p.k := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_setWidth] at hlt
      rw [h8, hdx] at hlt
      rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)] at hlt
      exact hlt
    have h4 : (s.regs.r8.toBitVec * 4#64).toNat = 4 * q := by
      rw [BitVec.toNat_mul, h8]; simp only [BitVec.toNat_ofNat]; lia
    have hoff : BitVec.toNat (s.regs.r8.toBitVec * 4#64) / 4 < g.lv.length := by rw [h4]; lia
    xrun hk
    case h.hf.h =>
      xcut (.gotscan w g want c (q + 1))
      · refine ⟨?_, henv⟩
        refine ⟨⟨htsp, hbx, h14, h15, hdf, hkept, hS, hB, hs0, hal, hwok, hwacc, hrep, hgeo, hka, hext, hφ, hext_pk, hrt,
          hroom, hlok⟩, hwant, hown, hwin, hdi, hdx, ⟨hsi, hcx, hcle⟩, hgot, hc, htgt, hax, ?_, by lia⟩
        show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec + 1#32)).toNat = q + 1
        simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, h8]
        lia
      · rw [hdi] at hm
        simp only [mem, MemC, FrameM, Lists, W32, W.cells, Slot24, Slot32, SlotB]
        xsep hm
      · show meas T a _ < meas T a _
        simp only [meas]
        lia
    case ht.h.h =>
      rename_i heq
      have hnm32 : (a.a.p.recs[c]).cvR.name < 2 ^ 32 := by
        rw [← hRn.2 c hc]; exact (lo32 _ _).isLt
      have hfound : (a.a.p.recs[c]).cvR.name ∈ want := by
        have e1 := congrArg BitVec.toNat heq
        rw [BitVec.toNat_setWidth, hax, Nat.mod_eq_of_lt hnm32, h4, show 4 * q / 4 = q by lia,
          hlh q hqk] at e1
        rw [e1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia)]
        exact List.getElem_mem _
      xcut (.gotall w g want (c + 1))
      · refine ⟨?_, henv⟩
        refine ⟨⟨htsp, hbx, h14, h15, hdf, hkept, hS, hB, hs0, hal, hwok, hwacc, hrep, hgeo, hka, hext, hφ, hext_pk, hrt,
          hroom, hlok⟩, hwant, hown, hwin, hdi, hdx, ⟨?_, ?_, by lia⟩, ?_⟩
        · show s.regs.rsi.toBitVec + 48#64 = _
          rw [hsi, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec - 1#32)).toNat = _
          simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, hcx]
          lia
        · intro c' hc' hlt' htg'
          rcases Nat.lt_succ_iff_lt_or_eq.1 hlt' with h | h
          · exact hgot c' hc' h htg'
          · subst h; exact hfound
      · rw [hdi] at hm
        simp only [mem, MemC, FrameM, Lists, W32, W.cells, Slot24, Slot32, SlotB]
        xsep hm
      · show meas T a _ < meas T a _
        simp only [meas]
        rw [show a.a.p.recs.length - c = (a.a.p.recs.length - (c + 1)) + 1 by lia, Nat.add_mul]
        lia

end ConLecheX86.F2.Prove.F11.Pins.EC
