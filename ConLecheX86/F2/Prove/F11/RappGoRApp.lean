import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.F11.RappGoRConst
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.RappC
import ConLecheX86.F2.Prove.F11.RappGoCuts
import ConLecheX86.F2.Prove.F11.RappPolicy
import ConLecheX86.F2.Prove.F11.RappsCode
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Prove.Store.MakerTail2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.Rapp.GoM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rapp ConLecheX86.Prove.F11.Rapp.GoM

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.Rapp

open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells Place IsPlace wnWords oWn numW)
open ConLecheX86.F2.Prove.Walk.Wn (keyP)
open ConLecheX86.F2.Prove.Walk.Wn.Key (putK)
open ConLecheX86.Hand.Kept.WkTab (WkAcc WkSt WkOK)

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_app {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RappsCode.code k) (V : Tables2) (dm dd : Nat) (hc : Callees V dm dd)
    (x : PA V) (R : SepProp) (ra : Int64) (t : MachineData) (a b : Nat) :
    (ConLecheX86.F2.Prove.F11.Rapp.GoM.cuts V dm dd x R ra t).Region (RappOut V dm dd x R ra t) (.app a b) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hB⟩, hdi, hv⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hiok, hvok, hrbp, hr12, hus, hr13, hnl, hmemo, hmk, hpl, hlim48, hres⟩ := hB.entry
  obtain ⟨hwS, hvacc, hr56, hwT, hwK⟩ := hB.acc
  have hkn := keyA_node (x := x) (t := t) hB.h32 hmemo.pos hmemo.lt
  have hg := ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.OK.ofA hB.entry hB.acc
  have hgd := hB.guard
  have hdd48 : 48 + dm ≤ dd := by have := hres hgd; lia
  have hd64 := hB.dd64
  have h32 := hB.h32
  have hhd := hB.hd
  have ha := kid_lt hiok.wf hv (c := a) (by simp [Node.kids])
  have hb := kid_lt hiok.wf hv (c := b) (by simp [Node.kids])
  have haccG : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img := by rw [h14, h15]; exact hwS
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hrs, hws⟩ := stack_top hB.stk (n := 24) (by lia)
  rw [ht, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hrs hws
  simp only [Mem3, GCells, PCells, StoreCells2, HotCells, RCells, ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA]
  rw [ht, ← h14, ← h15, ← hbx]
  xnormt
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by
    have := hB.al; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hq : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hstk32 : StackAt (dd - 32) (s.regs.rsp.toBitVec - 8) := by rw [hq]; exact stk_below hB.stk (by lia)
  xrunH hk
  xcallHe (hc.ph32 hdd48) with (⟨x.st, x.img⟩ : PhA) (frame := FP)
  case FP =>
    exact (s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec ∗ (s.regs.rsp.toBitVec + 16#64) ↦₆₄ keyA x t ∗
      (s.regs.rsp.toBitVec + 8#64) ↦₆₄ slotA x t ∗ memRegion s.regs.rsp.toBitVec 4 ∗
      memRegion (s.regs.rsp.toBitVec + 4#64) 4 ∗
      (V.cells s.regs.r14.toBitVec x.vi ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim ∗
        NumCells s.regs.r14.toBitVec x.nst) ∗ HsRO s.regs.rbx.toBitVec x.names) ∗ R
  case hd => lia
  case hmem =>
    simp only [phC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, StoreCells2, HotCells]
    xnormt
    xent
  case hal => exact hal0
  case hdf => exact hdf
  case hargs =>
    simp only [phC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hiok, by rw [hdi]; exact h32, by rw [hdi]; exact hhd⟩
  case hacc =>
    simp only [phC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact haccG
  case hstk => exact hstk32
  case hend => intro ra' a' s' hends _; exact hends.elim
  case hret =>
    intro s2 _
    simp only [phC]
    refine oP fun hφ => ?_
    simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hφ
    obtain ⟨o, hph, hrax⟩ := hφ
    rw [hdi, h13, hr13] at hph
    obtain ⟨hphz, hphb⟩ := ph_word hiok.wf hhd hph
    simp only [StoreCells2, HotCells, callEntry, afterCall, Reg64s.get64, Reg64s.set64]
    xnormt
    rcases o with _ | ⟨c', v'⟩
    ·
      have hz : s2.regs.rax.toBitVec = 0#64 := by
        apply BitVec.eq_of_toNat_eq; rw [hrax]; rfl
      have hA : appHoleS x.names x.us 0 x.n (hOf t) x.st = some (none, x.st) := by rw [appHoleS_eq, hph]
      have hrun : ∀ stp : Store, stp.WF → Ext x.st stp → rapp x.names x.us 0 x.n (hOf t) stp = desc2 (rapp x.names x.us 0 x.n) (binK 5) a b stp := by
        intro stp hwp hx
        rw [rapp_app_d x.names x.us 0 x.n (hx.viewE? hv), appHoleS_rewalk x.names x.us 0 x.n hiok.wf hhd hA hx hwp]
        simp only
        rw [if_pos ha, if_pos hb]
        rfl
      xrun hk
      xcut (.bin 5 a b (ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA x))
      · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, by first | rfl | exact hdf, hkept, hB⟩, UInt64.toBitVec_inj.mp hkn,
          ⟨rfl, ha, hb, Or.inl rfl, hv, hrun⟩, hg⟩
      · simp only [Mem3, GCells, PCells, StoreCells2, HotCells, RCells, ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA]
        rw [ht, ← h14, ← h15, ← hbx]
        xnormt
        xsep hm
    · obtain ⟨hc1, hc32, hv32⟩ := hphb c' v' rfl
      have hnz : ¬ s2.regs.rax.toBitVec = 0#64 := by
        intro h0
        have := congrArg BitVec.toNat h0
        rw [hrax] at this
        simp only [phW, BitVec.toNat_ofNat] at this
        lia
      xrunH hk
      xcallHe (hc.cs32 hdd48) with (⟨x.st, x.img, x.vi, x.names, c', v'⟩ : CsA V) (frame := FC)
      case FC =>
        exact (s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec ∗
          (s.regs.rsp.toBitVec + 16#64) ↦₆₄ keyA x t ∗
          (s.regs.rsp.toBitVec + 8#64) ↦₆₄ slotA x t ∗ memRegion s.regs.rsp.toBitVec 4 ∗
          memRegion (s.regs.rsp.toBitVec + 4#64) 4 ∗
          ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim ∗ NumCells s.regs.r14.toBitVec x.nst) ∗ R
      case hd => lia
      case hmem =>
        simp only [csC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, StoreCells2, HotCells]
        xnormt
        xent
      case hal => exact hal0
      case hdf => first | rfl | exact hdf
      case hargs =>
        simp only [csC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hiok, hvok, hrax, hc32, hv32, by rw [hbp]; exact hrbp, by rw [h12, hr12]; exact hus,
          by rw [h13, hr13]; exact hnl⟩
      case hacc =>
        simp only [csC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨haccG, by rw [h14]; exact hvacc⟩
      case hstk => exact hstk32
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
      case hret =>
        intro s3 _
        simp only [csC]
        refine oE fun o2 => oE fun st2 => oE fun img2 => oE fun vi2 => oP fun hφ => ?_
        simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hφ
        obtain ⟨hcs, hrax3, hok2, hvok2, hvacc2, hgr2⟩ := hφ
        rw [h12, hr12, h13, hr13] at hcs
        rw [h14] at hvacc2
        have hgrw := canonSubS_grows x.names x.us x.n hiok.wf hcs
        have hg2 := ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.OK.after_mk (g := ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA x) hg hgrw.2.1 hok2 hvok2 hvacc2 hgr2
        simp only [StoreCells2, HotCells, callEntry, afterCall, Reg64s.get64, Reg64s.set64]
        xnormt
        rcases canonSubS_cases x.names x.us x.n hiok.wf hcs with ⟨rfl, rfl⟩ | ⟨r, rfl, hgt⟩
        ·
          have hA : appHoleS x.names x.us 0 x.n (hOf t) x.st = some (none, x.st) := by rw [appHoleS_eq, hph]; exact hcs
          have hrun : ∀ stp : Store, stp.WF → Ext x.st stp → rapp x.names x.us 0 x.n (hOf t) stp = desc2 (rapp x.names x.us 0 x.n) (binK 5) a b stp := by
            intro stp hwp hx
            rw [rapp_app_d x.names x.us 0 x.n (hx.viewE? hv), appHoleS_rewalk x.names x.us 0 x.n hiok.wf hhd hA hx hwp]
            simp only
            rw [if_pos ha, if_pos hb]
            rfl
          have hz : s3.regs.rax.toBitVec = 0#64 := by
            apply BitVec.eq_of_toNat_eq; rw [hrax3]; rfl
          have hz32 : (BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = true := by rw [hz]; rfl
          xrun hk
          xcut (.bin 5 a b ⟨x.st, img2, vi2, x.nst⟩)
          · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, by first | rfl | exact hdf, hkept, hB⟩, UInt64.toBitVec_inj.mp hkn,
              ⟨rfl, ha, hb, Or.inl rfl, hv, hrun⟩, hg2⟩
          · simp only [Mem3, GCells, PCells, StoreCells2, HotCells, RCells]
            rw [ht, ← h14, ← h15, ← hbx]
            xnormt
            xsep hm
        ·
          have hfin : rapp x.names x.us 0 x.n (hOf t) x.st = some (r, st2) := by
            rw [rapp_app_d x.names x.us 0 x.n hv, appHoleS_eq, hph]; simp only; rw [hcs]
          have hrb : 1 ≤ r ∧ r < 2 ^ 32 := by
            obtain ⟨_, hn⟩ := live_of_decodeE hgt.2.2
            exact handle_bounds hok2.wf hn
          simp only [Handle] at hrb
          have hnz32 : (BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = false := by
            rw [beq_eq_false_iff_ne]
            intro h0
            have := congrArg BitVec.toNat h0
            rw [BitVec.toNat_setWidth, hrax3] at this
            simp only [Rfv.optH, BitVec.toNat_ofNat] at this
            lia
          have hr3 : s3.regs.rax.toBitVec.toNat = r := hrax3
          xrunH hk
          xcut (.put s3.regs.rax.toBitVec.toNat ⟨st2, img2, vi2, x.nst⟩)
          · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, by first | rfl | exact hdf, hkept, hB⟩,
              by rw [hr3]; exact hfin, rfl, by rw [hr3]; exact hrb.2, hg2⟩
          · simp only [Mem3, GCells, PCells, StoreCells2, HotCells, RCells]
            rw [ht, ← h14, ← h15, ← hbx]
            xnormt
            xsep hm

end ConLecheX86.F2.Prove.F11.Rapp.GoM
