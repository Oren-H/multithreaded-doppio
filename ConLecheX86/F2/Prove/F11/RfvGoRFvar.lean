import ConLecheX86.F2.Prove.F11.RfvGoArm
import ConLecheX86.F2.Prove.F11.RfvGoREntry
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RfvCode
import ConLecheX86.F2.Prove.F11.RfvGoCuts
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
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.Rfv.GoM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rfv ConLecheX86.Prove.F11.Rfv.GoM

open ConLecheX86.Prove.F11.Replace ConLecheX86.F2.Prove.F11.RfvCode
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.Rfv

/-- The index of an `fvar` node, unit `h + 2` (`movl 8(%r15,%rdi,4), %edi`): the low half of the
field `u64At us (h + 2) = pack i ty`. -/
private theorem fv_lo {us : List (BitVec 32)} {r : BitVec 64} {h i ty : Nat} (hr : r.toNat = h)
    (hf : u64At us (h + 2) = pack i ty) (hi : i < 2 ^ 32) (hty : ty < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD (r.toNat + 2) 0#32)).toNat = i := by
  have hn := congrArg BitVec.toNat hf
  have h0 := (us.getD (h + 2) 0).isLt
  simp only [u64At, pack] at hn
  rw [BitVec.toNat_append_eq_mul_add, BitVec.toNat_ofNat] at hn
  have : i + ty * 2 ^ 32 < 2 ^ 64 := by lia
  rw [Nat.mod_eq_of_lt this] at hn
  rw [hr, BitVec.toNat_setWidth, show (0#32 : BitVec 32) = 0 from rfl]
  lia

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_fvar {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RfvCode.code k) (V : Tables2) (dm dd : Nat) (hb : RBelow V dm dd)
    (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData) (i ty : Nat) :
    (ConLecheX86.F2.Prove.F11.Rfv.GoM.cuts V dm dd x R ra t).Region (GoOut V dm dd x R ra t) (.fvar i ty) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsaved, hdf, hkept, hE, hge⟩, hv⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hroom := hE.room hge
  have hl48 := hE.lim48
  have hd64 := hE.dd64
  have h48 : 48 + dm ≤ dd := by lia
  have hfo : u64At x.img.us (hOf t + 2) = pack i ty := ConLecheX86.F2.Prove.F11.viewE_fields hE.iok.arena hv
  have hn := node_of_viewE hv
  have hi32 : i < 2 ^ 32 := by
    obtain ⟨ent, he, hent⟩ := entry_of_viewE hv
    have hf := hE.iok.wf.fits _ ent he
    rw [hent] at hf
    simpa [Node.fits] using hf
  have hh32 : t.regs.rdi.toBitVec.toNat < 2 ^ 32 := hE.h32
  have hty : ty < 2 ^ 32 := by
    have h1 : ty + 3 ≤ t.regs.rdi.toBitVec.toNat := (echildF hE.iok.wf hv).2
    lia
  have hrdi : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
  have hlo := fv_lo hrdi hfo hi32 hty
  have hrdi' : s.regs.rdi.toBitVec.toNat = t.regs.rdi.toBitVec.toNat := hrdi
  have hix2 : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by
    have := (MkApp.kid_facts2 hE.iok hE.hdec).2.1; simp only [hOf] at this; lia
  obtain ⟨hwS, hwB, -, -, -⟩ := id hE.sacc
  rw [← h14] at hwS
  rw [← h15] at hwB
  obtain ⟨hrs, hws⟩ := stack_top hE.stk (n := 16) (by lia)
  rw [← hsp] at hrs hws
  simp only [Mem0, GCells, RCells, StoreCells2, HotCells, ConLecheX86.F2.Prove.F11.Rfv.GoM.GS.ofA]
  rw [split16 _ (by lia) hd64, ← hsp, ← h14, ← h15, ← hbx]
  xnormt
  as_aux_lemma =>
    xrun hk
    ·
      xend
      exact go_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (by xaf)
    rename_i hlow0
    have hlow : i < 2 ^ 29 := by
      have h := hlow0
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h hlo
      lia
    refine ConLecheX86.F2.Prove.Walk.Whole.wpS_callHeW (by xtgt) ((hb (dd - 16) (by lia)).2.1) (x := x) (F := ?F1) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
    case F1 =>
      exact ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdi.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R
    case hd => lia
    case hmem =>
      simp only [fvAtC, RCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, StoreCells2,
        HotCells]
      xnormt
      xent
    case hal => have := hE.al; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      simp only [fvAtC, REntry, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hE.iok, hE.vok, hE.fok, by rw [h12]; exact hE.lvl, by rw [h12]; exact hE.r12, hE.gs.call, hE.lim48, ?_⟩, by rw [hlo]; exact hi32⟩
      intro _
      have : (s.regs.rsp.toBitVec - 8#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 16 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      lia
    case hacc =>
      simp only [fvAtC, RAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h14, h15]
      exact ⟨hE.sacc, hE.vacc, hE.nacc⟩
    case hstk =>
      show StackAt (dd - 16) (s.regs.rsp.toBitVec - 8#64 - 8#64)
      exact stack_kid hE.stk (j := 16) (by lia) hd64 (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
    case hway =>
      intro m' ra' st' h
      exact Runs.done (Or.inl (Or.inr (RBack.up h rfl rfl rfl rfl (Grow2.refl _) h14 h15 hbx hkept (fun _ hl => ConLecheX86.F2.Prove.F11.Replace.left_fvar hv hlow (hl.congr fun st0 _ => by
        show ConLecheX86.F2.Prove.F11.Replace.fvAt (fOf x t) i st0 = ConLecheX86.F2.Prove.F11.Replace.fvAt (FvMap.atLevel x.F s.regs.r12.toBitVec.toNat)
          (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat st0
        rw [h12, hlo])) (by rw [← hsp]; exact back1 (by lia) hd64 rfl))))
    case hret =>
      intro s' _
      refine wpS_openE fun o => wpS_openE fun st1 => wpS_openE fun img1 => wpS_openE fun vi1 =>
        wpS_openE fun ws1 => wpS_pure fun hφ => ?_
      simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hφ
      obtain ⟨hrun, hrax, hok1, hvok1, hvacc1, hgr1, hmemo1, hmark1⟩ := hφ
      rw [hlo, h12] at hrun
      rw [h14] at hvacc1
      have hg1 := ConLecheX86.F2.Prove.F11.Replace.fvAt_grows hE.iok.wf2 (hE.fok_at (Ext.refl _)) hrun
      have hG : ConLecheX86.F2.Prove.F11.Rfv.GoM.GS.OK x t.regs.r14.toBitVec ⟨st1, img1, vi1, ws1⟩ :=
        ⟨hok1, hvok1, hvacc1, hgr1, hg1.2.1, hmemo1, hmark1⟩
      have hmodel := ConLecheX86.F2.Prove.F11.Replace.rfv_fvar (f := fOf x t) hv hlow
      rw [hrun] at hmodel
      simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64, RCells, StoreCells2,
        HotCells]
      xrun hk
      ·
        rename_i hnz
        cases o with
        | none =>
          simp only [optH] at hrax
          have : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, hrax]; rfl
          rw [this] at hnz; exact absurd hnz (by decide)
        | some r =>
          simp only [optH] at hrax
          xend
          refine go_ret' ⟨st1, img1, vi1, ws1⟩ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl
            ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept (by lia) (by rw [hrax]; exact hmodel) hG ?_
          rw [split16 _ (by lia) hd64]
          simp only [GCells, RCells, StoreCells2, HotCells]
          rw [← hsp, ← h14, ← h15, ← hbx]
          xsep hm
      ·
        rename_i hz
        cases o with
        | some r =>
          simp only [optH] at hrax
          have hb1 := dec_bounds hok1 (hg1.2.2 r rfl)
          have : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = r := by
            simp only [BitVec.toNat_setWidth, hrax]; lia
          rw [hz] at this; simp at this; lia
        | none =>
          xend
          refine go_ret' ⟨st1, img1, vi1, ws1⟩ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl
            ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept (by lia) ?_ hG ?_
          · show ConLecheX86.F2.Prove.F11.Replace.rfv _ _ _ = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat, st1)
            rw [zext_rdi (by lia), hrdi]; exact hmodel
          · rw [split16 _ (by lia) hd64]
            simp only [GCells, RCells, StoreCells2, HotCells]
            rw [← hsp, ← h14, ← h15, ← hbx]
            xsep hm

end ConLecheX86.F2.Prove.F11.Rfv.GoM
