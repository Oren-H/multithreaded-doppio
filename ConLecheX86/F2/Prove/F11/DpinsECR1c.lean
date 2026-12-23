import ConLecheX86.F2.Prove.F11.DpinsR1c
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
import ConLecheX86.F2.Model2.Copy1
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

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem r_resE {k : Nat} (hk : XInfixAt code k) {nd : Nat} (H : Hyps T nd) (a : IArgs T PinsA)
    (R : SepProp) (ra : Int64) (t : MachineData) (w : W) (i : Nat) :
    (cutsE T nd a R ra t).Region ((pinsEC T nd).Outcome 0 a R ra t) (.res w i) := by
  xenter hk
  obtain ⟨hpre, -⟩ := hpre
  obtain ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, hex, hal, hwok, hwacc, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom,
    hlok⟩, ⟨hr12, hrbp, hile⟩, hlpsok, hprev⟩ := hpre
  simp only [mem, MemC, FrameM, W.cells, Lists, Slot24, Slot32, SlotB, ConLecheX86.F2.Prove.F11.Pins.G.init, ConLecheX86.F2.Prove.F7.KCells] at hmem ⊢
  simp only [ConLecheX86.F2.Prove.F11.Pins.G.init] at hrep hgeo hka hext hφ hext_pk hrt hroom hlok
  have hnR : a.a.p.recs.length < 2 ^ 32 := by
    have := (lo32 a.a.hdr 1).isLt; rw [← hwok.2.2.2.1]; exact this
  have hk32 : a.a.p.k < 2 ^ 32 := by have := (lo32 a.a.hdr 0).isLt; rw [← hwok.2.1]; exact this
  have hrwl : w.rw.length = 6 * a.a.p.recs.length := hwok.2.2.2.2.2.2.2.2.1.1
  have hhl : a.a.hdr.length = 9 := hwok.1
  have hrdH : RdOK s.regs.rbx.toBitVec 72 := by rw [hrbx]; exact hwacc.1
  have hS' : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS
  rw [← hrbx]
  xrun hk
  case h.hf =>
    rename_i hnz
    have hi : i < a.a.p.recs.length := by
      rcases Nat.lt_or_ge i a.a.p.recs.length with h | h
      · exact h
      · exfalso; apply beq_eq_false_iff_ne.1 hnz; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, hrbp]; simp only [BitVec.toNat_ofNat]; omega
    have h6i : 6 * i ≤ w.rw.length := by omega
    have hrdS : RdOK s.regs.r12.toBitVec 48 := by
      have := hwacc.2.2.2.1
      rw [hr12]
      refine RdOK.within this ?_
      rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega
    have hdl : 6 ≤ (w.rw.drop (6 * i)).length := by rw [List.length_drop]; omega
    have hHlen : a.x.hs.length = 4096 := (H.hres a.fe a.σ.store a.x.hs hrep.2.2.2.1).1
    have hH : RdOK (s.regs.r14.toBitVec + 8192#64) 16384 := by
      rw [hS']; have := hka.2.2.2.1; rwa [hHlen] at this
    have hnm : ((w.rw.drop (6 * i)).getD 0 0#64 >>> 0).setWidth 32 = lo32 w.rw (6 * i) := by
      rw [BitVec.ushiftRight_zero, getD_drop', Nat.add_zero]
    have hname : (lo32 w.rw (6 * i)).toNat = (a.a.p.recs[i]).cvR.name := hwok.2.2.2.2.2.2.2.2.1.2 i hi
    have hcs : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec - 1#32)).toNat =
        a.a.p.recs.length - (i + 1) := by
      rw [R6.dec32 hrbp (by omega) (by omega)]; omega
    rw [← rs_join (shRecs a.a.hdr) w.rw i h6i, ← hr12, ← hS', R1c.pullRS]
    refine R1c.wpS_gen fun P0 hP0 => ?_
    xstep 1
    show wpS (R1c.chainA resSlots (F2.Prove.F11.Code.IbTargetPins.b4.drop 76)) _ _ _ _
    refine R1c.wpS_chain _ (lo32 w.rw (6 * i)) (fun j => a.x.hs.getD j 0#32) resSlots _ ?ha ?hrd ?hhit ?hrest
    case ha =>
      rw [← hnm]
      apply BitVec.eq_of_toNat_eq
      simp [Reg64s.get64]
    case hrd =>
      intro j hj
      exact R1c.slot_facts hHlen R1c.pick2 hH j (resSlots_lt j hj)
    case hhit =>
      intro st
      xend
      rw [hP0, ← R1c.pullRS] at hm
      exact outE_end T ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 hdf hkept (R6.drop7 hm)
    case hrest =>
      intro st hne
      have hmiss := resH_miss hne
      rw [R1c.b4_tail]
      xrun hk
      xcut (.res w (i + 1))
      · refine ⟨?_, trivial⟩
        refine ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, hex, hal, hwok, hwacc, hrep, hgeo, hka, hext, hφ, hext_pk, hrt,
          hroom, hlok⟩, ⟨by show s.regs.r12.toBitVec + 48#64 = _; rw [hr12, R6.rsi_step], hcs, by omega⟩, hlpsok, ?_⟩
        intro j hj hji
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hji) with h | h
        · exact hprev j hj h
        · subst h; rw [← hname]; exact hmiss
      · rw [hP0, ← R1c.pullRS, hr12, rs_join _ _ _ h6i, hS', hrbx] at hm
        simp only [mem, MemC, FrameM, W.cells, Lists, Slot24, Slot32, SlotB, ConLecheX86.F2.Prove.F11.Pins.G.init, ConLecheX86.F2.Prove.F7.KCells]
        xsep hm
      · simp only [meas, stg]; omega
  case ht.h.h =>
    rename_i hz _ _
    have hiN : i = a.a.p.recs.length := by
      have h1 := congrArg BitVec.toNat hz
      rw [BitVec.toNat_setWidth, hrbp] at h1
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
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) (by omega)
    have hts : t.regs.rsp.toBitVec - BitVec.ofNat 64 72 = s.regs.rsp.toBitVec := by
      rw [htsp]; exact BitVec.add_sub_cancel _ _
    rw [hts] at hsr hsw
    have h8 : a.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
    rw [memRegion_split_below (n := 8) h8]
    have hrdi4 : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0)) <<< 2).toNat =
        4 * a.a.p.k := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.ushiftRight_zero]
      have hw := hwok.2.1
      simp only [ShK, lo32, BitVec.toNat_setWidth] at hw
      rw [Nat.mod_eq_of_lt (a := (a.a.hdr.getD 0 0#64).toNat % 2 ^ 32) (by omega), hw, Nat.shiftLeft_eq]
      omega
    have hstk : StackAt 0 (s.regs.rsp.toBitVec - 8#64) := by
      have h80 : StackAt 80 t.regs.rsp.toBitVec := harea.guard (slack := 80) (by omega)
      have e2 : s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 0 - (t.regs.rsp.toBitVec - BitVec.ofNat 64 80) =
          0#64 := by rw [htsp]; bv_omega
      exact ⟨h80.1.within (by rw [e2, BitVec.toNat_zero]; omega), h80.2.within (by rw [e2, BitVec.toNat_zero]; omega)⟩
    xcallHe H.hal with (⟨a.rb, a.rt, a.rl⟩ : AllocArgs) (frame := F1)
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
      have hkk : a.rt.toNat + round8 (4 * a.a.p.k) < 2 ^ 64 := by unfold round8; omega
      have hfit8 : a.rt.toNat + round8 (4 * a.a.p.k) ≤ a.rl.toNat := by unfold round8; omega
      have htop' : (a.rt + BitVec.ofNat 64 (round8 (4 * a.a.p.k))).toNat =
          a.rt.toNat + round8 (4 * a.a.p.k) := by
        have hr8 : round8 (4 * a.a.p.k) < 2 ^ 64 := by omega
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr8, Nat.mod_eq_of_lt hkk]
      refine wpS_conseq (M' := fun m => ∃ lv' : List (BitVec 32), lv'.length = a.a.p.k ∧
        m ⊨ MemC T a w R ra t ⟨a.σ, a.x, a.φ, a.rt + BitVec.ofNat 64 (round8 (4 * a.a.p.k)), a.rt, lv'⟩
          none none none s.regs.rsp.toBitVec) ?_ ?_
      · intro m hm
        rw [h14, hS, hrbx, show s.regs.rsp.toBitVec - (8 : BitVec 64) = s.regs.rsp.toBitVec - 8#64 from rfl,
          memRegion_zero, emp_sepConj] at hm
        have hm2 : m ⊨ FrameM t ra a.rt none none none s.regs.rsp.toBitVec ∗
            ConLecheX86.F2.Prove.F7.KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
            IbRoom a.S a.rb (a.rt + BitVec.ofNat 64 (round8 (4 * a.a.p.k))) a.rl ∗ W.cells a.a w ∗
            (Lists a.rt a.rt [] a.rt ∗ memRegion a.rt (round8 (4 * a.a.p.k))) ∗
            (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
              memRegion a.lo (s.regs.rsp.toBitVec.toNat - 8 - a.lo.toNat)) ∗ R := by
          simp only [FrameM, W.cells, Lists, Slot24, Slot32, SlotB, ConLecheX86.F2.Prove.F7.KCells]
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
      by_cases hlv : lv'.length = a.a.p.k
      case neg => exact fun m h => absurd h.1 hlv
      refine wpS_conseq (fun m h => h.2) ?_
      simp only [MemC, FrameM, W.cells, Lists, Slot24, Slot32, SlotB, ConLecheX86.F2.Prove.F7.KCells]
      rw [← hrbx]
      xrun hk
      have hun : @blockRecNamesUnreservedF2 RState T.I a.a.p.recs a.σ = .ok (true, a.σ) := by
        rw [unreserved_hit T hrep.1.wf (fun j hj => (H.hres a.fe a.σ.store a.x.hs hrep.2.2.2.1).2 j hj) a.a.p.recs]
        have hall : (a.a.p.recs.all fun rc => !(resH a.x.hs).contains rc.cvR.name) = true := by
          rw [List.all_eq_true]
          intro rc hrc
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrc
          rw [hprev j hj (by omega)]; rfl
        rw [hall]
      xcut (.want w ⟨a.σ, a.x, a.φ, a.rt + BitVec.ofNat 64 (round8 (4 * a.a.p.k)), a.rt, lv'⟩ 0 [])
      · refine ⟨?_, rfl⟩
        refine ⟨⟨htsp, hrbx, h14, h15, rfl, hkept, hS, hB, hex, hal, hwok, hwacc, hrep, hgeo, hka, hext, hφ, hext_pk,
          by show a.rt.toNat ≤ _; rw [htop']; omega,
          ⟨by show a.rb.toNat ≤ _; rw [htop']; have := hroom.le1; omega, by show _ ≤ a.rl.toNat; rw [htop']; exact hfit8,
            by show _ % 8 = 0; rw [htop']; unfold round8; omega, hroom.al_lim⟩,
          ⟨Nat.le_refl _, by show a.rt.toNat + 4 * lv'.length ≤ _; rw [htop', hlv]; unfold round8; omega,
            by show _ < _; rw [htop']; exact hkk⟩⟩,
          ⟨hlpsok, hun⟩, ?_, ?_, Nat.zero_le _, hlv, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
        · simp
        · simp
      · rw [hrax, hrbx] at hm
        simp only [mem, MemC, FrameM, W.cells, Lists, Slot24, Slot32, SlotB, ConLecheX86.F2.Prove.F7.KCells]
        xsep hm
      · simp only [meas, stg]; omega

end ConLecheX86.F2.Prove.F11.Pins.EC
