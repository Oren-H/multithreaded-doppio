import ConLecheX86.F2.Prove.F11.DpinsR7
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

set_option maxHeartbeats 4000000 in
theorem r_ndE {k : Nat} (hk : XInfixAt code k) {nd : Nat} (H : Hyps T nd) (a : IArgs T PinsA)
    (R : SepProp) (ra : Int64) (t : MachineData) (w : W) (g : G T) (wantAux : List Handle) (n0 : Handle) (L2 : BitVec 64) (q : Nat) :
    (cutsE T nd a R ra t).Region ((pinsEC T nd).Outcome 0 a R ra t) (.nd w g wantAux n0 L2 q) := by
  xenter hk
  obtain ⟨hpre, henv⟩ := hpre
  change g.x.env = a.x.env at henv
  obtain ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hwok, hwacc, hrep, hgeo,
    hka, hext, hφ, hext_pk, hrt, hroom, hlok⟩, hst5, hchk4, hn0, hrax, hrsi, hrcx, hr8, hq, hlvl, hholds⟩ := hpre
  obtain ⟨-, -, ⟨-, hlive⟩, hrep0, hφt, hlim, hneed, hroom0⟩ := id hargs
  obtain ⟨hka0, ⟨hra1, hrw944, hra3, hrwroom⟩, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (nd + 80) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs72 : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    lia
  have hts : t.regs.rsp.toBitVec - BitVec.ofNat 64 72 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) (by lia)
  rw [hts] at hsr hsw
  have hnR32 : a.a.p.recs.length < 2 ^ 32 := by
    have := hwok.2.2.2.1; simp only [ShNR] at this; rw [← this]; exact (lo32 a.a.hdr 1).isLt
  have e1 : (BitVec.setWidth 32 s.regs.r8.toBitVec).toNat = q := by
    rw [BitVec.toNat_setWidth, hr8]; exact Nat.mod_eq_of_lt (by lia)
  have e2 : (BitVec.setWidth 32 s.regs.rcx.toBitVec).toNat = a.a.p.recs.length := by
    rw [BitVec.toNat_setWidth, hrcx]; exact Nat.mod_eq_of_lt hnR32
  have hwl : WrOK g.L (4 * g.lv.length) := by
    obtain ⟨l1, l2, l3⟩ := hlok
    have := hrwroom.sub (g.L.toNat - a.rt.toNat) (4 * g.lv.length) (by have := hroom.le2; lia)
    have e : a.rt + BitVec.ofNat 64 (g.L.toNat - a.rt.toNat) = g.L := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have := g.L.isLt; have := a.rt.isLt
      rw [Nat.mod_eq_of_lt (by lia : g.L.toNat - a.rt.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by lia)]; lia
    rwa [e] at this
  by_cases hqlt : q < a.a.p.recs.length
  ·
    have hrwl : w.rw.length = 6 * a.a.p.recs.length := hwok.2.2.2.2.2.2.2.2.1.1
    have h6q : 6 * q < w.rw.length := by lia
    obtain ⟨-, -, -, hrdr, -, -⟩ := id hwacc
    have ea : shRecs a.a.hdr + BitVec.ofNat 64 (8 * (6 * q)) = s.regs.rsi.toBitVec := by
      rw [hrsi]; congr 2; lia
    have hrd1 : RdOK s.regs.rsi.toBitVec 8 := by
      rw [← ea]; exact hrdr.sub _ 8 (by lia)
    rw [← hrax] at hwl
    have hb : s.regs.r8.toBitVec.toNat < g.lv.length := by lia
    simp only [mem, MemC, W.cells, FrameM, Slot32, Slot24, SlotB, Lists, IbRoom]
    rw [WordList.wordsRO_cell (shRecs a.a.hdr) w.rw (6 * q) h6q, ea, R7.w32_eq, ← hrax]
    have E0 := fun (_ : Unit) => (⟨⟨henv, htsp, hrbx, h14, h15, hdf, hS, hB, hs0⟩, ⟨hal, hφ, hrt, hn0, hrax, hrsi,
        hr8, hφt, hlim⟩, ⟨hneed, hneed', hs72, hts, e1, ea⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
    clear henv htsp hrbx h14 h15 hdf hS hB hs0 hal hφ hrt hn0 hrax hrsi hr8 hφt hlim hneed hneed' hs72 hts e1 ea
    xrun hk
    all_goals refine match E0 () with
      | ⟨⟨henv, htsp, hrbx, h14, h15, hdf, hS, hB, hs0⟩, ⟨hal, hφ, hrt, hn0, hrax, hrsi, hr8, hφt, hlim⟩, ⟨hneed,
        hneed', hs72, hts, e1, ea⟩⟩ => ?_
    case ht.h.h =>
      exfalso
      rename_i hge
      simp only [BitVec.ult, decide_eq_false_iff_not, e1, e2] at hge
      exact hge hqlt
    have hv : (BitVec.setWidth 32 (w.rw.getD (6 * q) 0#64)).toNat =
        (a.a.p.recs.map (·.cvR.name)).getD q 0 := by
      have hgm : (a.a.p.recs.map (·.cvR.name)).getD q 0 = (a.a.p.recs[q]).cvR.name := by
        simp [List.getD_eq_getElem?_getD, hqlt]
      rw [hgm]
      exact (hwok.2.2.2.2.2.2.2.2.1.2 q hqlt)
    xcut (.nd w ⟨g.σ, g.x, g.φ, g.top, g.L, g.lv.set q (BitVec.setWidth 32 (w.rw.getD (6 * q) 0#64))⟩
      wantAux n0 L2 (q + 1))
    · refine ⟨?_, henv⟩
      refine ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hwok, hwacc, hrep, hgeo,
        hka, hext, hφ, hext_pk, hrt, hroom, ⟨hlok.1, by rw [List.length_set]; exact hlok.2.1, hlok.2.2⟩⟩, hst5, hchk4,
        hn0, hrax, ?_, hrcx, ?_, by lia, by rw [List.length_set]; exact hlvl,
        R7.holds_set (by lia) hholds hv⟩
      · show s.regs.rsi.toBitVec + 48#64 = _
        rw [hrsi]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec + 1#32)).toNat = q + 1
        rw [BitVec.toNat_setWidth, BitVec.toNat_add, e1]
        simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
    · rw [hr8, hrax, ← R7.w32_eq, ← ea, ← WordList.wordsRO_cell _ _ _ h6q] at hm
      simp only [mem, MemC, W.cells, FrameM, Slot32, Slot24, SlotB, Lists, IbRoom, List.length_set]
      xsep hm
    · show stg 7 + (a.a.p.recs.length - (q + 1)) < stg 7 + (a.a.p.recs.length - q)
      lia
  ·
    have hqn : q = a.a.p.recs.length := by lia
    subst hqn
    have hlo8 : a.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
    have hhl : a.a.hdr.length = 9 := hwok.1
    obtain ⟨hrdp, -, hrdc, -, -, hrdb⟩ := id hwacc
    have hrdp' : RdOK s.regs.rbx.toBitVec 72 := by rw [hrbx]; exact hrdp
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hshb, hblk, hbtop, hbb⟩ := id hwok
    obtain ⟨nT, nC, nR, hnT, hnC, hnR, hbl, hwd, -, hmw, -⟩ := id hblk
    have hmw4 := R7.membersWords_ge a.a.block
    have hbo : w.bo < w.bw.length := by lia
    have eb : w.bb + BitVec.ofNat 64 (8 * w.bo) = a.a.hdr.getD 5 0#64 := hshb.symm
    have hrd5 : RdOK (a.a.hdr.getD 5 0#64) 8 := by rw [← eb]; exact hrdb.sub _ 8 (by lia)
    have hnn' : (lendC nameNodupC (fun x _ => W32 x.p x.vs) (fun x t => StackMem x.lo t)
        (fun x t _ => StackMem x.lo t)).Meets 0 (Kraken.Labels.label! "ib_name_nodup") :=
      meets_lend H.hnn (fun x _ => W32 x.p x.vs) (fun x _ => x.p ↦₃₂ᵣ* x.vs) (fun x t => StackMem x.lo t)
        (fun x t _ => StackMem x.lo t) (fun x _ => Lends.words32 _ _) (fun _ _ => entails_refl _)
        (fun _ _ _ => by
          simp only [nameNodupC]; rw [sepConj_comm]; exact sepConj_mono_right (entails_anyHeap _))
        (fun _ _ _ => X86WP.Heap.SepProp.NoRO.memRegion _ _)
    simp only [mem, MemC, W.cells, FrameM, Slot32, Slot24, SlotB, Lists, IbRoom]
    rw [WordList.wordsRO_cell w.bb w.bw w.bo hbo, eb, ← hrbx, memRegion_split_below (n := 8) hlo8]
    have E1 := fun (_ : Unit) => (⟨⟨henv, htsp, hrbx, h14, h15, hdf, hS, hB, hs0⟩, ⟨hal, hφ, hrt, hn0, hrax, hφt,
        hlim, hneed, hneed'⟩, ⟨hs72, hts, hqlt, hlo8, hshb, hnT, hnC, hnR, hwd⟩, ⟨hmw, eb⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _) ∧ (_ ∧ _))
    clear henv htsp hrbx h14 h15 hdf hS hB hs0 hal hφ hrt hn0 hrax hφt hlim hneed hneed' hs72 hts hqlt hlo8 hshb hnT
      hnC hnR hwd hmw eb
    xstep 3
    rotate_left
    · exfalso
      rename_i hlt
      simp only [BitVec.ult, decide_eq_true_eq, e1, e2] at hlt
      lia
    xrun hk
    all_goals refine match E1 () with
      | ⟨⟨henv, htsp, hrbx, h14, h15, hdf, hS, hB, hs0⟩, ⟨hal, hφ, hrt, hn0, hrax, hφt, hlim, hneed, hneed'⟩, ⟨hs72,
        hts, hqlt, hlo8, hshb, hnT, hnC, hnR, hwd⟩, ⟨hmw, eb⟩⟩ => ?_
    have hal16 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
    have e8 : (s.regs.rsp.toBitVec - 8).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
      rw [BitVec.toNat_sub]; have := s.regs.rsp.toBitVec.isLt
      show (2 ^ 64 - 8 % 2 ^ 64 + s.regs.rsp.toBitVec.toNat) % 2 ^ 64 = _
      lia
    have e80 : t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8 := by
      rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8) := by
      rw [← e80]; exact harea.below (by lia)
    xcallHe hnn' with (⟨g.L, g.lv, a.lo⟩ : NArgs) (frame := F)
    case hd => decide
    case hmem =>
      simp only [lendC, StackMem, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, emp_sepConj, e8]
      xent
    case hal => exact hal16
    case hdf => exact hdf
    case hargs =>
      refine ⟨hrax, ?_, show g.lv.length < 2 ^ 60 by lia, ?_⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat = g.lv.length
        rw [BitVec.toNat_setWidth, e2, hlvl]; exact Nat.mod_eq_of_lt (by lia)
      · show a.lo.toNat + 16 ≤ (s.regs.rsp.toBitVec - 8).toNat
        rw [e8]; have := H.hnd; lia
    case hacc =>
      refine ⟨RdOK.of_wr hwl, harea'⟩
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8)
      exact harea'.guard (by lia)
    case hend =>
      intro _ _ _ h
      exact h.elim
    case hret =>
      intro s' hres
      simp only [lendC, StackMem, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero,
        emp_sepConj]
      rw [e8]
      have hrx : s'.regs.rax.toBitVec.toNat = (nameNodup (g.lv.map BitVec.toNat)).toNat := hres
      have hmap : g.lv.map BitVec.toNat = a.a.p.recs.map (·.cvR.name) := by
        apply List.ext_getElem (by simp [hlvl])
        intro j h1 h2
        have hj1 : j < g.lv.length := by simpa using h1
        have hj2 : j < a.a.p.recs.length := by lia
        have := hholds j hj2
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj1,
          List.getElem?_eq_getElem hj2, Option.map_some, Option.getD_some] at this
        simpa using this
      have E2 := fun (_ : Unit) => (⟨⟨henv, htsp, hrbx, h14, h15, hdf, hS, hB, hs0⟩, ⟨hal, hφ, hrt, hn0, hrax, hφt,
          hlim, hneed, hneed'⟩, ⟨hs72, hts, hqlt, hlo8, hshb, hnT, hnC, hnR, hwd⟩, ⟨hmw, eb, hal16, e8, e80, hrx,
          hmap⟩⟩ :
          (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
          _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
      clear henv htsp hrbx h14 h15 hdf hS hB hs0 hal hφ hrt hn0 hrax hφt hlim hneed hneed' hs72 hts hqlt hlo8 hshb hnT
        hnC hnR hwd hmw eb hal16 e8 e80 hrx hmap
      xstep 22
      all_goals try (show X86WP.wpS _ _ _ _ _; xrun hk)
      all_goals refine match E2 () with
        | ⟨⟨henv, htsp, hrbx, h14, h15, hdf, hS, hB, hs0⟩, ⟨hal, hφ, hrt, hn0, hrax, hφt, hlim, hneed, hneed'⟩, ⟨hs72,
          hts, hqlt, hlo8, hshb, hnT, hnC, hnR, hwd⟩, ⟨hmw, eb, hal16, e8, e80, hrx, hmap⟩⟩ => ?_
      all_goals first
        | (xend
           refine outE_end T ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept ?_
           have h1 := Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm
           repeat (replace h1 := any_absorb h1)
           exact h1)
        | skip
      have hnz : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption
      have hc0 : BitVec.setWidth 32 (BitVec.setWidth 16 (w.bw.getD w.bo 0#64)) =
          BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0) := by assumption
      have hc2 : BitVec.setWidth 32 (BitVec.setWidth 16 (w.bw.getD w.bo 0#64 >>> 32)) =
          BitVec.setWidth 32 (a.a.hdr.getD 1 0#64 >>> 0) := by assumption
      have hc1 : BitVec.setWidth 32 (BitVec.setWidth 16 (w.bw.getD w.bo 0#64 >>> 16)) =
          BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 32) := by assumption
      have hnd : nameNodup (a.a.p.recs.map (·.cvR.name)) = true := by
        rw [← hmap]
        cases hb : nameNodup (g.lv.map BitVec.toNat)
        · exfalso
          rw [hb] at hrx
          have h0 : s'.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hrx)
          rw [h0] at hnz
          exact absurd hnz (by decide)
        · rfl
      have hK := hwok.2.1
      have hNC := hwok.2.2.1
      have hNR := hwok.2.2.2.1
      simp only [ShK, ShNC, ShNR, lo32, hi32, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight] at hK hNC hNR
      have g0 := congrArg BitVec.toNat hc0
      have g1 := congrArg BitVec.toNat hc1
      have g2 := congrArg BitVec.toNat hc2
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at g0 g1 g2 hK hNC hNR
      have hw0 : (w.bw.getD w.bo 0#64).toNat % 2 ^ 16 = a.a.p.k := by lia
      have hw1 : (w.bw.getD w.bo 0#64).toNat / 2 ^ 16 % 2 ^ 16 = a.a.p.numCtors := by lia
      have hw2 : (w.bw.getD w.bo 0#64).toNat / 2 ^ 32 % 2 ^ 16 = a.a.p.recs.length := by lia
      xcut (.ctor w g wantAux n0 L2 0)
      · refine ⟨?_, henv⟩
        refine ⟨⟨htsp, hrbx, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hwok, hwacc, hrep, hgeo,
          hka, hext, hφ, hext_pk, hrt, hroom, hlok⟩, hst5, hchk4, hn0, hnd, hw0, hw1, hw2, ?_, ?_, ?_, ?_, ?_,
          Nat.zero_le _, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
        · show a.a.hdr.getD 7 0#64 = a.a.hdr.getD 7 0#64 + BitVec.ofNat 64 (24 * 0)
          simp
        · rw [← eb]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          lia
        · rfl
        · rfl
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (w.bw.getD w.bo 0#64 >>> 16)))).toNat = _
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          lia
      · simp only [mem, MemC, W.cells, FrameM, Slot32, Slot24, SlotB, Lists, IbRoom]
        rw [WordList.wordsRO_cell w.bb w.bw w.bo hbo, eb, ← hrbx, memRegion_split_below (n := 8) hlo8]
        xsep hm
      · show 6 * 2 ^ 80 + (a.a.p.numCtors - 0) < 7 * 2 ^ 80 + (a.a.p.recs.length - a.a.p.recs.length)
        lia

set_option maxHeartbeats 4000000 in
theorem r_ctorE {k : Nat} (hk : XInfixAt code k) {nd : Nat} (H : Hyps T nd) (a : IArgs T PinsA)
    (R : SepProp) (ra : Int64) (t : MachineData) (w : W) (g : G T) (wantAux : List Handle) (n0 : Handle) (L2 : BitVec 64) (j : Nat) :
    (cutsE T nd a R ra t).Region ((pinsEC T nd).Outcome 0 a R ra t) (.ctor w g wantAux n0 L2 j) := by
  xenter hk
  obtain ⟨hpre, henv⟩ := hpre
  change g.x.env = a.x.env at henv
  obtain ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hwok, hwacc, hrep, hgeo,
    hka, hext, hφ, hext_pk, hrt, hroom, hlok⟩, hst5, hchk4, hn0, hnd, hw0, hw1, hw2, hrdi, hrsi, hr10, hrcx, hr9, hj,
    hnames⟩ := hpre
  obtain ⟨-, -, ⟨-, hlive⟩, hrep0, hφt, hlim, hneed, hroom0⟩ := id hargs
  obtain ⟨hka0, ⟨hra1, hrw944, hra3, hrwroom⟩, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (nd + 80) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs72 : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    lia
  have hts : t.regs.rsp.toBitVec - BitVec.ofNat 64 72 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) (by lia)
  rw [hts] at hsr hsw
  have h14' : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS
  have e944 : a.S + 944#64 = s.regs.r14.toBitVec + 944#64 := by rw [h14']
  rw [e944] at hrw944
  have hnc32 : a.a.p.numCtors < 2 ^ 32 := by
    have := hwok.2.2.1; simp only [ShNC] at this; rw [← this]; exact (hi32 a.a.hdr 0).isLt
  have e1 : (BitVec.setWidth 32 s.regs.rcx.toBitVec).toNat = j := by
    rw [BitVec.toNat_setWidth, hrcx]; exact Nat.mod_eq_of_lt (by lia)
  have e2 : (BitVec.setWidth 32 s.regs.r9.toBitVec).toNat = a.a.p.numCtors := by
    rw [BitVec.toNat_setWidth, hr9]; exact Nat.mod_eq_of_lt hnc32
  by_cases hjlt : j < a.a.p.numCtors
  ·
    have hnc := numCtors_eq a.a.p
    obtain ⟨-, -, -, -, -, -, -, ⟨hcwl, hcs⟩, -, -, -, -, hshb, hblk, hbtop, hbb⟩ := id hwok
    obtain ⟨-, -, hrdc, -, -, hrdb⟩ := id hwacc
    obtain ⟨nT, nC, nR, hnT, hnC, hnR, hbl, hwd, -, hmw, -⟩ := id hblk
    have hmw4 := R7.membersWords_ge a.a.block
    have hw0' := hw0
    have hw1' := hw1
    rw [hwd] at hw0' hw1'
    have eT : nT = a.a.p.k := by lia
    have eC : nC = a.a.p.numCtors := by lia
    have hbj : w.bo + 1 + 4 * (a.a.p.k + j) + 1 < w.bw.length := by lia
    have h3j : 3 * j < w.cw.length := by lia
    have ea1 : shCtors a.a.hdr + BitVec.ofNat 64 (8 * (3 * j)) = s.regs.rdi.toBitVec := by
      rw [hrdi]; congr 2; lia
    have ea2 : w.bb + BitVec.ofNat 64 (8 * (w.bo + 1 + 4 * (a.a.p.k + j) + 1)) = s.regs.rsi.toBitVec + 8#64 := by
      rw [hrsi]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have hrd1 : RdOK s.regs.rdi.toBitVec 8 := by
      rw [← ea1]; exact hrdc.sub _ 8 (by lia)
    have hrd2 : RdOK (s.regs.rsi.toBitVec + 8#64) 8 := by
      rw [← ea2]; exact hrdb.sub _ 8 (by lia)
    simp only [mem, MemC, W.cells, FrameM, Slot32, Slot24, SlotB, Lists, IbRoom]
    rw [WordList.wordsRO_cell (shCtors a.a.hdr) w.cw (3 * j) h3j, WordList.wordsRO_cell w.bb w.bw _ hbj, ea1, ea2]
    have E3 := fun (_ : Unit) => (⟨⟨henv, htsp, hrbx, h14, h15, hdf, hS, hB, hs0⟩, ⟨hal, hφ, hrt, hn0, hnd, hw0, hw1,
        hrdi, hrsi⟩, ⟨hr10, hrcx, hr9, hj, hφt, hlim, hneed, hneed', hs72⟩, ⟨hts, h14', e944, hnc32, e1, e2, hjlt,
        hshb, hnT⟩, ⟨hnC, hnR, hwd, hmw, hw0', hw1', eT, eC, ea1, ea2⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
    clear henv htsp hrbx h14 h15 hdf hS hB hs0 hal hφ hrt hn0 hnd hw0 hw1 hrdi hrsi hr10 hrcx hr9 hj hφt hlim hneed
      hneed' hs72 hts h14' e944 hnc32 e1 e2 hjlt hshb hnT hnC hnR hwd hmw hw0' hw1' eT eC ea1 ea2
    xrun hk
    all_goals refine match E3 () with
      | ⟨⟨henv, htsp, hrbx, h14, h15, hdf, hS, hB, hs0⟩, ⟨hal, hφ, hrt, hn0, hnd, hw0, hw1, hrdi, hrsi⟩, ⟨hr10, hrcx,
        hr9, hj, hφt, hlim, hneed, hneed', hs72⟩, ⟨hts, h14', e944, hnc32, e1, e2, hjlt, hshb, hnT⟩, ⟨hnC, hnR, hwd,
        hmw, hw0', hw1', eT, eC, ea1, ea2⟩⟩ => ?_
    case ht =>
      xend
      refine outE_end T ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 hdf hkept ?_
      have := Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm
      exact any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb this)))))
    case ht.h =>
      exfalso
      rename_i hge
      simp only [BitVec.ult, decide_eq_false_iff_not, e1, e2] at hge
      exact hge hjlt
    rename_i heq
    have hr10' : s.regs.r10.toBitVec = 32#64 := BitVec.eq_of_toNat_eq (by rw [hr10]; rfl)
    have hj1 : j < a.a.p.allCtors.length := by lia
    xcut (.ctor w g wantAux n0 L2 (j + 1))
    · refine ⟨?_, henv⟩
      refine ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hwok, hwacc, hrep, hgeo,
        hka, hext, hφ, hext_pk, hrt, hroom, hlok⟩, hst5, hchk4, hn0, hnd, hw0, hw1, hw2, ?_, ?_, hr10, ?_, hr9, hjlt,
        ?_⟩
      · show s.regs.rdi.toBitVec + 24#64 = _
        rw [hrdi]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      · show s.regs.r10.toBitVec + s.regs.rsi.toBitVec = _
        rw [hr10', hrsi]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec + 1#32)).toNat = j + 1
        rw [BitVec.toNat_setWidth, BitVec.toNat_add, e1]
        simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
      · intro j' hj' hlt'
        rcases Nat.lt_succ_iff_lt_or_eq.1 hlt' with hlt' | rfl
        · exact hnames j' hj' hlt'
        · rw [← (hcs j' hj').1]
          show (BitVec.setWidth 32 (w.cw.getD (3 * j') 0#64)).toNat = _
          rw [heq, BitVec.toNat_setWidth]
    · have eb : s.regs.rsi.toBitVec + 16#64 =
          w.bb + BitVec.ofNat 64 (8 * (w.bo + 1 + 4 * (a.a.p.k + j) + 1)) + 8#64 := by
        rw [ea2]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [eb, ← ea2, ← ea1, ← WordList.wordsRO_cell _ _ _ h3j, ← WordList.wordsRO_cell _ _ _ hbj] at hm
      simp only [mem, MemC, W.cells, FrameM, Slot32, Slot24, SlotB, Lists, IbRoom]
      xsep hm
    · show stg 6 + (a.a.p.numCtors - (j + 1)) < stg 6 + (a.a.p.numCtors - j)
      lia
  · simp only [mem, MemC, W.cells, FrameM, Slot32, Slot24, SlotB, Lists, IbRoom]
    rw [e944]
    have E4 := fun (_ : Unit) => (⟨⟨henv, htsp, hrbx, h14, h15, hdf, hS, hB, hs0⟩, ⟨hal, hφ, hrt, hn0, hnd, hw0, hw1,
        hrdi, hrsi⟩, ⟨hr10, hrcx, hr9, hj, hφt, hlim, hneed, hneed', hs72⟩, ⟨hts, h14', e944, hnc32, e1, e2, hjlt⟩⟩ :
        (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
    clear henv htsp hrbx h14 h15 hdf hS hB hs0 hal hφ hrt hn0 hnd hw0 hw1 hrdi hrsi hr10 hrcx hr9 hj hφt hlim hneed
      hneed' hs72 hts h14' e944 hnc32 e1 e2 hjlt
    xrun hk
    all_goals refine match E4 () with
      | ⟨⟨henv, htsp, hrbx, h14, h15, hdf, hS, hB, hs0⟩, ⟨hal, hφ, hrt, hn0, hnd, hw0, hw1, hrdi, hrsi⟩, ⟨hr10, hrcx,
        hr9, hj, hφt, hlim, hneed, hneed', hs72⟩, ⟨hts, h14', e944, hnc32, e1, e2, hjlt⟩⟩ => ?_
    case h.hf =>
      exfalso
      rename_i hlt
      simp only [BitVec.ult, decide_eq_true_eq, e1, e2] at hlt
      exact hjlt hlt
    case ht =>
      rename_i hge
      have hjn : j = a.a.p.numCtors := by
        simp only [BitVec.ult, decide_eq_false_iff_not, e1, e2] at hge
        lia
      subst hjn
      xend
      have hmod := R7.model_end T hwok hst5 hchk4 hnd hw0 hw1 hw2 hnames
      rw [← e944] at hm
      have hlo : a.lo.toNat + 72 ≤ (s.regs.rsp.toBitVec + 72#64).toNat := by rw [← htsp]; lia
      have hm' := Satisfies.mono (R7.ret_ent t ra L2 (BitVec.ofNat 32 n0) (pinsCells_close a.a w hwok hwacc)
        (lists_close hlok) hrt hroom.le2 hlo) hm
      rw [← htsp] at hm'
      refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T () g.σ g.x g.φ a.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
        ⟨hmod, trivial, hrep, hgeo, hka, hext, hφ, hext_pk, Nat.le_refl _, hroom0⟩ henv hm'
      show s.regs.rsp.toBitVec + 80#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

end ConLecheX86.F2.Prove.F11.Pins.EC
