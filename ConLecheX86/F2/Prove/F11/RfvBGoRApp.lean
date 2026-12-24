import ConLecheX86.F2.Prove.F11.RfvBGoArm
import ConLecheX86.F2.Prove.F11.RfvBC
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.RfvGoArm
import ConLecheX86.F2.Prove.F11.RfvGoCuts
import ConLecheX86.F2.Prove.F11.RfvTop

open Kraken.X64

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
namespace ConLecheX86.F2.Prove.F11.RfvB.GoM

open ConLecheX86.F2.Prove.F11.Replace (rfv_app' rfv_grows rfv_lam')
open ConLecheX86.F2.Prove.F11.Rfv.GoM (dec_bounds split48 stack_kid stack_top wpS_openE wpS_pure)

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rfv ConLecheX86.Prove.F11.Rfv.GoM
open_if_ns ConLecheX86.Prove.F11.Replace
open ConLecheX86.F2.Prove.F11.RfvBCode
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.RfvB
variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_app {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RfvBCode.code k) (V : Tables2) (dm dd : Nat) (hc : RfvCallees V dm)
    (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData) (a b a2 : Nat) (st1 : Store) (g : GS V) :
    (cuts V dm dd x R ra t).Region ((goC V dm dd).Outcome dd x R ra t) (.app a b a2 st1 g) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hbx, h12, h14, h15, hdf, hkept⟩, hE, hge⟩, hv, hrun1, hrun2, hrdi, hx2, hd1, hd2, hg⟩ := hpre
  have hd64 := hE.dd64
  have hroom := hE.room hge
  have hl48 := hE.lim48
  have h48 : 48 + dm ≤ dd := by lia
  have hwf := hE.iok.wf2
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hrs, hws⟩ := stack_top hE.stk (n := 48) (by lia)
  rw [ht] at hrs hws
  simp only [Mem5, Pushed5, GCells, RCells, StoreCells, HotCells, WalkCells]
  rw [split48 _ (by lia) hd64, ht, ← h14, ← h15, ← hbx]
  xnormt
  as_aux_lemma =>
    xrun hk
    xcallHe (Contract.Meets.mono_room hc.app (by lia : 0 ≤ dd - 48) (by lia))
      with (⟨g.st, g.img, a2, s.regs.rsi.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := F1)
    case F1 =>
      exact V.cells s.regs.r14.toBitVec g.vi ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
        ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗ ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗
        (x.wbase ↦₆₄* g.ws) ∗ FvRO s.regs.rbx.toBitVec x.F ∗
        ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rdi.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr x t) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ keyOf t) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r13.toBitVec) ∗ R
    case hd => lia
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, StoreCells, HotCells]
      xnormt
      xent
    case hal => have := hE.al; rw [ht] at this; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hg.img, hd1, hd2, hrdi, trivial⟩
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h14, h15]
      exact ConLecheX86.Prove.Store.StoreAcc2.of_geom hE.sacc hg.grow.len hg.grow.tabs hg.grow.keep
    case hstk =>
      show StackAt (dd - 48) (s.regs.rsp.toBitVec - 8)
      exact stack_kid hE.stk (j := 48) (by lia) hd64 (by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    case hend =>
      intro ra' a' s2 hends hm'
      obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
      exact Runs.done (Or.inl (go_end ⟨by rw [ha']; exact GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf',
        kept_trans hkept hk'⟩ hm' (by xaf)))
    case hret =>
      intro s2 _
      refine wpS_openE fun st3 => wpS_openE fun img3 => wpS_pure fun hφ => ?_
      simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hφ
      obtain ⟨hmk, hok3, hgr3⟩ := hφ
      have hx3 : Ext g.st st3 := ConLecheX86.F2.Prove.F11.Replace.RfvAux.internE2_ext hg.img.wf2 hmk
      have hvok3 := hc.keep.app hmk hg.img hok3 hgr3 hg.vok
      have hG3 := GS.OK.after_mk hg hx3 hok3 hvok3 hg.vacc hgr3
      have hrunT : ConLecheX86.F2.Prove.F11.Replace.rfv (fOf x t) (ConLecheX86.F2.Prove.F11.Rfv.GoM.hOf t) x.st = some (s2.regs.rax.toBitVec.toNat, st3) := by
        rw [ConLecheX86.F2.Prove.F11.Replace.rfv_app' hwf hv]; simp only [hrun1, hrun2]; exact hmk
      have hgT := ConLecheX86.F2.Prove.F11.Replace.rfv_grows hwf (hE.fok_at (Ext.refl _)) hE.hdec hrunT
      have hr3 := (dec_bounds hok3 hgT.2.2).2.1
      simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2, callEntry, afterCall, Reg64s.get64, Reg64s.set64, StoreCells, HotCells]
      xnormt
      xrun hk
      xcut (.put s2.regs.rax.toBitVec.toNat ⟨st3, img3, g.vi, g.ws⟩)
      · exact ⟨⟨⟨by dsimp only; first | exact hsp | (rw [hsp]; try ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hbx, h12, h14, h15, rfl, hkept⟩,
          hE, hge⟩, hrunT, rfl, hr3, hG3⟩
      · simp only [Mem5, Pushed5, GCells, RCells, StoreCells, HotCells, WalkCells]
        rw [split48 _ (by lia) hd64, ht, ← h14, ← h15, ← hbx]
        xnormt
        xsep hm

set_option maxHeartbeats 4000000 in
theorem r_lam {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RfvBCode.code k) (V : Tables2) (dm dd : Nat) (hc : RfvCallees V dm)
    (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData) (a b a2 : Nat) (st1 : Store) (g : GS V) :
    (cuts V dm dd x R ra t).Region ((goC V dm dd).Outcome dd x R ra t) (.lam a b a2 st1 g) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hbx, h12, h14, h15, hdf, hkept⟩, hE, hge⟩, hv, hrun1, hrun2, hrdi, hx2, hd1, hd2, hg⟩ := hpre
  have hd64 := hE.dd64
  have hroom := hE.room hge
  have hl48 := hE.lim48
  have h48 : 48 + dm ≤ dd := by lia
  have hwf := hE.iok.wf2
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hrs, hws⟩ := stack_top hE.stk (n := 48) (by lia)
  rw [ht] at hrs hws
  simp only [Mem5, Pushed5, GCells, RCells, StoreCells, HotCells, WalkCells]
  rw [split48 _ (by lia) hd64, ht, ← h14, ← h15, ← hbx]
  xnormt
  as_aux_lemma =>
    xrun hk
    xcallHe (Contract.Meets.mono_room hc.lam (by lia : 0 ≤ dd - 48) (by lia))
      with (⟨g.st, g.img, a2, s.regs.rsi.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := F1)
    case F1 =>
      exact V.cells s.regs.r14.toBitVec g.vi ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
        ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗ ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗
        (x.wbase ↦₆₄* g.ws) ∗ FvRO s.regs.rbx.toBitVec x.F ∗
        ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rdi.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ slotAddr x t) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ keyOf t) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r13.toBitVec) ∗ R
    case hd => lia
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, StoreCells, HotCells]
      xnormt
      xent
    case hal => have := hE.al; rw [ht] at this; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      simp only [ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hg.img, hd1, hd2, hrdi, trivial⟩
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h14, h15]
      exact ConLecheX86.Prove.Store.StoreAcc2.of_geom hE.sacc hg.grow.len hg.grow.tabs hg.grow.keep
    case hstk =>
      show StackAt (dd - 48) (s.regs.rsp.toBitVec - 8)
      exact stack_kid hE.stk (j := 48) (by lia) hd64 (by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    case hend =>
      intro ra' a' s2 hends hm'
      obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
      exact Runs.done (Or.inl (go_end ⟨by rw [ha']; exact GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf',
        kept_trans hkept hk'⟩ hm' (by xaf)))
    case hret =>
      intro s2 _
      refine wpS_openE fun st3 => wpS_openE fun img3 => wpS_pure fun hφ => ?_
      simp only [ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.binC, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hφ
      obtain ⟨hmk, hok3, hgr3⟩ := hφ
      have hx3 : Ext g.st st3 := ConLecheX86.F2.Prove.F11.Replace.RfvAux.internE2_ext hg.img.wf2 hmk
      have hvok3 := hc.keep.lam hmk hg.img hok3 hgr3 hg.vok
      have hG3 := GS.OK.after_mk hg hx3 hok3 hvok3 hg.vacc hgr3
      have hrunT : ConLecheX86.F2.Prove.F11.Replace.rfv (fOf x t) (ConLecheX86.F2.Prove.F11.Rfv.GoM.hOf t) x.st = some (s2.regs.rax.toBitVec.toNat, st3) := by
        rw [ConLecheX86.F2.Prove.F11.Replace.rfv_lam' hwf hv]; simp only [hrun1, hrun2]; exact hmk
      have hgT := ConLecheX86.F2.Prove.F11.Replace.rfv_grows hwf (hE.fok_at (Ext.refl _)) hE.hdec hrunT
      have hr3 := (dec_bounds hok3 hgT.2.2).2.1
      simp only [ConLecheX86.F2.Prove.Store.mkLamC, ConLecheX86.F2.Prove.Store.binC, callEntry, afterCall, Reg64s.get64, Reg64s.set64, StoreCells, HotCells]
      xnormt
      xrun hk
      xcut (.put s2.regs.rax.toBitVec.toNat ⟨st3, img3, g.vi, g.ws⟩)
      · exact ⟨⟨⟨by dsimp only; first | exact hsp | (rw [hsp]; try ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hbx, h12, h14, h15, rfl, hkept⟩,
          hE, hge⟩, hrunT, rfl, hr3, hG3⟩
      · simp only [Mem5, Pushed5, GCells, RCells, StoreCells, HotCells, WalkCells]
        rw [split48 _ (by lia) hd64, ht, ← h14, ← h15, ← hbx]
        xnormt
        xsep hm

end ConLecheX86.F2.Prove.F11.RfvB.GoM
