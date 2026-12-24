import ConLecheX86.F2.Prove.F11.RfvBGoArm
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RfvBCode
import ConLecheX86.F2.Prove.F11.RfvBGoCuts
import ConLecheX86.F2.Prove.F11.RfvBGoREntry
import ConLecheX86.F2.Prove.F11.RfvBGoSlot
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
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.RfvGoArm
import ConLecheX86.F2.Prove.F11.RfvGoCuts
import ConLecheX86.F2.Prove.F11.RfvGoREntry
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.RfvTop

open Kraken.X64

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
namespace ConLecheX86.F2.Prove.F11.RfvB.GoM

open ConLecheX86.F2.Prove.F11.Replace (rfv_grows rfv_pi')
open ConLecheX86.F2.Prove.F11.Rfv.GoM (dec_bounds hdr_kept hdr_tag8 split40 split48 stack_kid stack_top word_kept wpS_openE wpS_pure)

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rfv ConLecheX86.Prove.F11.Rfv.GoM
open ConLecheX86.Prove.F11.Replace ConLecheX86.F2.Prove.F11.RfvBCode
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.RfvB
/-- A child of a 12-byte node, unit `h + j` (`movl 4(%r15,%rdi,4)` / `movl 8(%r15,%rdi,4)`),
zero-extended. -/
private theorem kid_unit {us : List (BitVec 32)} {r : BitVec 64} {h j a : Nat} (hr : r.toNat = h)
    (hf : us.getD (h + j) 0 = BitVec.ofNat 32 a) (ha : a < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD (r.toNat + j) 0#32)).toNat = a := by
  rw [hr, show (0#32 : BitVec 32) = 0 from rfl, hf, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

variable [XHost]

set_option maxHeartbeats 8000000 in
theorem r_miss_pi {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RfvBCode.code k) (V : Tables2) (dm dd : Nat) (hc : ConLecheX86.F2.Prove.F11.RfvB.RfvCallees V dm)
    (hb : ConLecheX86.F2.Prove.F11.RfvB.RBelow V dm dd)
    (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData) (a b : Handle) :
    (ConLecheX86.F2.Prove.F11.RfvB.GoM.cuts V dm dd x R ra t).Region ((goC V dm dd).Outcome dd x R ra t) (.miss (.forallE a b)) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsaved, hdf, hkept, hE, hge⟩, hrax, hrcx, hrdx, hv, -⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hroom := hE.room hge
  have hl48 := hE.lim48
  have hd64 := hE.dd64
  have h48 : 48 + dm ≤ dd := by lia
  have hwf := hE.iok.wf
  have hal : BitVec.setWidth 8 s.regs.rax.toBitVec = 7#8 := by
    rw [hrax, BitVec.setWidth_setWidth_of_le _ (by decide)]; exact hdr_tag8 hE.iok hv
  obtain ⟨hfa, hfb⟩ : x.img.us.getD (ConLecheX86.F2.Prove.F11.Rfv.GoM.hOf t + 1) 0 = BitVec.ofNat 32 a ∧ x.img.us.getD (ConLecheX86.F2.Prove.F11.Rfv.GoM.hOf t + 2) 0 = BitVec.ofNat 32 b :=
    ConLecheX86.F2.Prove.F11.viewE_fields hE.iok.arena hv
  obtain ⟨hka, hkb⟩ := ConLecheX86.F2.Prove.Walk.kids_forallE hwf hv
  have ha32 := (MkApp.kid_facts2 hE.iok hka).2.2
  have hb32 := (MkApp.kid_facts2 hE.iok hkb).2.2
  have hrdi : s.regs.rdi.toBitVec.toNat = ConLecheX86.F2.Prove.F11.Rfv.GoM.hOf t := by rw [hdi]
  have hlo := kid_unit (j := 1) hrdi hfa ha32
  have hw3 := words_e_ge (.forallE a b)
  have hrdi' : s.regs.rdi.toBitVec.toNat = t.regs.rdi.toBitVec.toNat := hrdi
  have hix2 : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by
    have := (MkApp.kid_facts2 hE.iok hE.hdec).2.1; simp only [ConLecheX86.F2.Prove.F11.Rfv.GoM.hOf] at this; lia
  obtain ⟨hwS, hwB, -, -, -⟩ := id hE.sacc
  rw [← h14] at hwS
  rw [← h15] at hwB
  obtain ⟨hrs, hws⟩ := stack_top hE.stk (n := 48) (by lia)
  rw [← hsp] at hrs hws
  have hrcB : True ∧ s.regs.rcx.toBitVec = slotAddr x t := ⟨trivial, hrcx⟩
  have hrdB : True ∧ s.regs.rdx.toBitVec = keyOf t := ⟨trivial, hrdx⟩
  clear hrcx hrdx
  simp only [Mem0, GCells, RCells, StoreCells2, HotCells, WalkCells, ConLecheX86.F2.Prove.F11.RfvB.GoM.GS.ofA]
  rw [split40 _ (by lia) hd64, split48 _ (by lia) hd64, ← hsp, ← h14, ← h15, ← hbx]
  xnormt
  as_aux_lemma =>
    xrun hk
    all_goals first | xtagno hal | skip
    xcallHe ((hb (dd - 48) (by lia)).1) with x (frame := F1)
    case F1 =>
      exact ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdi.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rcx.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.rdx.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 40#64) ↦₆₄ s.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R
    case hd => lia
    case hmem =>
      simp only [goC, RCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, WalkCells, StoreCells2,
        HotCells]
      xnormt
      xent
    case hal => have := hE.al; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      simp only [goC, REntry, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hE.iok, hE.vok, hE.fok, by rw [h12]; exact hE.lvl, by rw [h12]; exact hE.r12, hE.wlen, hE.wnw,
        hE.memo, hE.stamps, hE.lim48, ?_⟩, by rw [hlo]; exact ha32, by rw [hlo]; exact hka⟩
      intro _
      have : (s.regs.rsp.toBitVec - 40#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      lia
    case hacc =>
      simp only [goC, RAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h14, h15]
      exact ⟨hE.sacc, hE.vacc, hE.r56, hE.w532, hE.r928, hE.wA⟩
    case hstk =>
      show StackAt (dd - 48) (s.regs.rsp.toBitVec - 40#64 - 8)
      exact stack_kid hE.stk (j := 48) (by lia) hd64 (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
    case hret =>
      intro s1 _
      refine wpS_openE fun st1 => wpS_openE fun img1 => wpS_openE fun vi1 =>
        wpS_openE fun ws1 => wpS_pure fun hφ => ?_
      simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hφ
      obtain ⟨hrun1, haft1⟩ := hφ
      rw [hlo, h12] at hrun1
      rw [h14] at haft1
      obtain ⟨hG1, hx1, hd1⟩ := ConLecheX86.F2.Prove.F11.RfvB.GoM.GS.OK.after_go hE.gs (hE.fok_at (Ext.refl _)) hka hrun1 haft1
      have hlen1 : img1.us.length = x.img.us.length := hG1.grow.len
      have hfb1 : img1.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 b := by
        rw [hrdi, word_kept hE.iok hG1.grow hv (by lia)]; exact hfb
      have hhi := kid_unit (us := img1.us) (r := s.regs.rdi.toBitVec) (j := 2) rfl hfb1 hb32
      have hkb1 := ConLecheX86.Link.isSome_decodeE_ext hx1 hkb
      have hr1 := (dec_bounds hG1.img hd1).2.1
      simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64, RCells, WalkCells, StoreCells2, HotCells]
      xnormt
      xrun hk
      xcallHe ((hb (dd - 48) (by lia)).1) with (ConLecheX86.F2.Prove.F11.RfvB.GoM.RA.sub x ⟨st1, img1, vi1, ws1⟩) (frame := F2)
      case F2 =>
        exact ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdi.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rcx.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.rdx.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 40#64) ↦₆₄ s.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R
      case hd => lia
      case hmem =>
        simp only [goC, ConLecheX86.F2.Prove.F11.RfvB.GoM.RA.sub, RCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, WalkCells,
          StoreCells2, HotCells]
        xnormt
        xent
      case hal => have := hE.al; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => rfl
      case hargs =>
        simp only [goC, REntry, ConLecheX86.F2.Prove.F11.RfvB.GoM.RA.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨⟨hG1.img, hG1.vok, hE.fok.mono hG1.ext, by rw [h12]; exact hE.lvl, by rw [h12]; exact hE.r12,
          hG1.len, hE.wnw, hG1.memo, hG1.stamps, hE.lim48, ?_⟩, by rw [hhi]; exact hb32, by rw [hhi]; exact hkb1⟩
        intro _
        have : (s.regs.rsp.toBitVec - 40#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        lia
      case hacc =>
        simp only [goC, RAcc, ConLecheX86.F2.Prove.F11.RfvB.GoM.RA.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨StoreAcc2.of_geom hE.sacc hG1.grow.len hG1.grow.tabs hG1.grow.keep, hG1.vacc, hE.r56, hE.w532, hE.r928, hE.wA⟩
      case hstk =>
        show StackAt (dd - 48) (s.regs.rsp.toBitVec - 40#64 - 8)
        exact stack_kid hE.stk (j := 48) (by lia) hd64 (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
      case hret =>
        intro s2 _
        refine wpS_openE fun st2 => wpS_openE fun img2 => wpS_openE fun vi2 =>
          wpS_openE fun ws2 => wpS_pure fun hφ2 => ?_
        simp only [ConLecheX86.F2.Prove.F11.RfvB.GoM.RA.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hφ2
        obtain ⟨hrun2, haft2⟩ := hφ2
        rw [hhi, h12] at hrun2
        rw [h14] at haft2
        obtain ⟨hG2, hx2, hd2⟩ := ConLecheX86.F2.Prove.F11.RfvB.GoM.GS.OK.after_go hG1 (hE.fok_at hG1.ext) hkb1 hrun2 haft2
        have hlen2 : img2.us.length = x.img.us.length := hG2.grow.len
        have hr2 := (dec_bounds hG2.img hd2).2.1
        have hd1' := ConLecheX86.Link.isSome_decodeE_ext hx2 hd1
        have hal2 : BitVec.setWidth 8 (img2.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 7#8 := by
          rw [hrdi, hdr_kept hE.iok hG2.grow hv]; exact hdr_tag8 hE.iok hv
        have hal2' : BitVec.setWidth 8 (BitVec.setWidth 64 (img2.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = 7#8 := by
          rw [BitVec.setWidth_setWidth_of_le _ (by decide)]; exact hal2
        have hix0 : s.regs.rdi.toBitVec.toNat < img2.us.length := by lia
        simp only [ConLecheX86.F2.Prove.F11.RfvB.GoM.RA.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64, RCells, WalkCells, StoreCells2, HotCells]
        xnormt
        xrun hk
        all_goals first | xtagno hal2 | xtagno hal2' | skip
        have hr2' : (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = s2.regs.rax.toBitVec.toNat := by
          simp only [BitVec.toNat_setWidth]; lia
        xcallHe (Contract.Meets.mono_room hc.pi (by lia : 0 ≤ dd - 48) (by lia))
          with (⟨st2, img2, s1.regs.rax.toBitVec.toNat, s2.regs.rax.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args) (frame := F3)
        case F3 =>
          exact V.cells s.regs.r14.toBitVec vi2 ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
            ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗ ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗
            (x.wbase ↦₆₄* ws2) ∗ FvRO s.regs.rbx.toBitVec x.F ∗
            ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdi.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rcx.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.rdx.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 40#64) ↦₆₄ s.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R
        case hd => lia
        case hmem =>
          simp only [ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, StoreCells2, HotCells]
          xnormt
          xent
        case hal => have := hE.al; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        case hdf => rfl
        case hargs =>
          simp only [ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hG2.img, hd1', hd2, ?_, ?_⟩
          · simp only [BitVec.toNat_setWidth]; lia
          · simp only [BitVec.toNat_setWidth]; lia
        case hacc =>
          simp only [ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [h14, h15]
          exact StoreAcc2.of_geom hE.sacc hG2.grow.len hG2.grow.tabs hG2.grow.keep
        case hstk =>
          show StackAt (dd - 48) (s.regs.rsp.toBitVec - 40#64 - 8)
          exact stack_kid hE.stk (j := 48) (by lia) hd64 (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
        case hend =>
          intro ra' a' s3 hends hm'
          obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
          exact Runs.done (Or.inl (go_end ⟨by rw [ha']; exact GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf',
            kept_trans hkept hk'⟩ hm' (by xaf)))
        case hret =>
          intro s3 _
          refine wpS_openE fun st3 => wpS_openE fun img3 => wpS_pure fun hφ3 => ?_
          simp only [ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hφ3
          obtain ⟨hmk, hok3, hgr3⟩ := hφ3
          have hx3 : Ext st2 st3 := ConLecheX86.F2.Prove.F11.Replace.RfvAux.internE2_ext hG2.img.wf2 hmk
          have hvok3 := hc.keep.pi hmk hG2.img hok3 hgr3 hG2.vok
          have hG3 := ConLecheX86.F2.Prove.F11.RfvB.GoM.GS.OK.after_mk (g := ⟨st2, img2, vi2, ws2⟩) hG2 hx3 hok3 hvok3 hG2.vacc hgr3
          have hrunT : ConLecheX86.F2.Prove.F11.Replace.rfv (fOf x t) (ConLecheX86.F2.Prove.F11.Rfv.GoM.hOf t) x.st = some (s3.regs.rax.toBitVec.toNat, st3) := by
            rw [ConLecheX86.F2.Prove.F11.Replace.rfv_pi' hE.iok.wf2 hv]; simp only [hrun1, hrun2]; exact hmk
          have hgT := ConLecheX86.F2.Prove.F11.Replace.rfv_grows hE.iok.wf2 (hE.fok_at (Ext.refl _)) hE.hdec hrunT
          have hr3 := (dec_bounds hok3 hgT.2.2).2.1
          simp only [ConLecheX86.F2.Prove.Store.mkPiC, ConLecheX86.F2.Prove.Store.binC, callEntry, afterCall, Reg64s.get64, Reg64s.set64, StoreCells2, HotCells]
          xnormt
          xrun hk
          xcut (.put s3.regs.rax.toBitVec.toNat ⟨st3, img3, vi2, ws2⟩)
          · exact ⟨⟨⟨by dsimp only; rw [hsp], hbx, h12, h14, h15, rfl, hkept⟩, hE, hge⟩, hrunT, rfl, hr3, hG3⟩
          · simp only [Mem5, Pushed5, GCells, RCells, StoreCells2, HotCells, WalkCells]
            rw [split48 _ (by lia) hd64, ← hsp, ← hdi, ← hrcB.2, ← hrdB.2, ← hbp, ← h13, ← h14, ← h15, ← hbx]
            xnormt
            xsep hm

end ConLecheX86.F2.Prove.F11.RfvB.GoM
