import ConLecheX86.F2.Prove.F11.RfvGoArm
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.Rfv.GoM
open ConLecheX86.F2.Prove.Walk.Wn (NumSt Place IsPlace)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Says)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rfv ConLecheX86.Prove.F11.Rfv.GoM
open_if_ns ConLecheX86.Prove.F11.Replace
open ConLecheX86.F2.Prove.F11.RfvCode
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.Rfv

variable [XHost]

set_option maxHeartbeats 8000000 in
theorem r_miss_app {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RfvCode.code k) (V : Tables2) (dm dd : Nat) (hb : RBelow V dm dd)
    (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData) (pl : Place) (c0 : NumSt) (a b : Handle) :
    (cuts V dm dd x R ra t).Region (GoOut V dm dd x R ra t) (.miss (.app a b) pl c0) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsaved, hdf, hkept, hE, hge⟩, hrax, hrcx, hrdx, hv, -, hpl, hc0⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hroom := hE.room hge
  have hl48 := hE.lim48
  have hd64 := hE.dd64
  have h48 : 48 + dm ≤ dd := by lia
  have hwf := hE.iok.wf
  have hwf2 := hE.iok.wf2
  have hal : BitVec.setWidth 8 s.regs.rax.toBitVec = 5#8 := by
    rw [hrax]
    first
    | exact hdr_tag8 hE.iok hv
    | (rw [BitVec.setWidth_setWidth_of_le _ (by lia)]; exact hdr_tag8 hE.iok hv)
  obtain ⟨hu1, hu2⟩ : x.img.us.getD (hOf t + 1) 0 = BitVec.ofNat 32 a ∧
      x.img.us.getD (hOf t + 2) 0 = BitVec.ofNat 32 b := viewE_fields hE.iok.arena hv
  obtain ⟨hka, hkb⟩ := ConLecheX86.F2.Prove.Walk.kids_app hwf hv
  have ha32 := (MkApp.kid_facts2 hE.iok hka).2.2
  have hb32 := (MkApp.kid_facts2 hE.iok hkb).2.2
  have hrdi : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
  have hlo : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = a := by
    rw [hrdi]; exact ConLecheX86.Prove.Store.unit_val hu1 ha32
  have hu3 : (Node.e (.app a b)).units = 3 := rfl
  obtain ⟨-, hspan⟩ := ConLecheX86.F2.Prove.F11.viewE_span hwf2 hE.iok.arena hv
  have hix1 : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by
    have : hOf t + (Node.e (.app a b)).units ≤ x.img.us.length := hspan
    lia
  obtain ⟨hwS, hwB, -, -, -⟩ := id hE.sacc
  rw [← h14] at hwS
  rw [← h15] at hwB
  obtain ⟨hrs, hws⟩ := stack_top hE.stk (n := 48) (by lia)
  rw [← hsp] at hrs hws
  have hrcB : True ∧ s.regs.rcx.toBitVec = pl.off := ⟨trivial, hrcx⟩
  have hrdB : True ∧ s.regs.rdx.toBitVec = keyOf x t := ⟨trivial, hrdx⟩
  clear hrcx hrdx
  simp only [Mem0, GCells, RCells, StoreCells2, HotCellsApp2, HotCells, GS.ofA]
  rw [split40 _ (by lia) hd64, split48 _ (by lia) hd64, ← hsp, ← h14, ← h15, ← hbx]
  xnormt
  as_aux_lemma =>
    xrun hk
    all_goals first | xtagno hal | skip
    refine ConLecheX86.F2.Prove.Walk.Whole.wpS_callHeW (by xtgt) ((hb (dd - 48) (by lia)).1) (x := (RA.sub x (GS.ofN x c0))) (F := ?F1) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
    case F1 =>
      exact ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdi.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rcx.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.rdx.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 40#64) ↦₆₄ s.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R
    case hd => lia
    case hmem =>
      simp only [goC, RA.sub, RCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, StoreCells2,
        HotCellsApp2, HotCells]
      xnormt
      xent
    case hal => have := hE.al; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      simp only [goC, REntry, RA.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hE.iok, hE.vok, hE.fok, by rw [h12]; exact hE.lvl, by rw [h12]; exact hE.r12, hc0.call, hE.lim48, ?_⟩, by rw [hlo]; exact ha32, by rw [hlo]; exact hka⟩
      intro _
      have : (s.regs.rsp.toBitVec - 40#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      lia
    case hacc =>
      simp only [goC, RAcc, RA.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h14, h15]
      exact ⟨hE.sacc, hE.vacc, hE.nacc⟩
    case hstk =>
      show StackAt (dd - 48) (s.regs.rsp.toBitVec - 40#64 - 8)
      exact stack_kid hE.stk (j := 48) (by lia) hd64 (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
    case hway =>
      intro m' ra' st' h
      exact Runs.done (Or.inl (kid_way h hc0 h14 h15 hbx h12 hkept hlo (fun _ hl => ConLecheX86.F2.Prove.F11.Replace.left_app1 hwf2 hv hl) (by rw [← hsp]; exact back5 (by lia) hd64 rfl)))
    case hret =>
      intro s1 _
      refine wpS_openE fun st1 => wpS_openE fun img1 => wpS_openE fun vi1 =>
        wpS_openE fun ws1 => wpS_pure fun hφ => ?_
      simp only [RA.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hφ
      obtain ⟨hrun1, haft1⟩ := hφ
      rw [hlo, h12] at hrun1
      rw [h14] at haft1
      obtain ⟨hG1, hx1, hd1⟩ := GS.OK.after_go hc0 (hE.fok_at (Ext.refl _)) hka hrun1 haft1
      have hlen1 : img1.us.length = x.img.us.length := hG1.grow.len
      have hfo1 : img1.us.getD (hOf t + 2) 0 = BitVec.ofNat 32 b := by
        rw [unit_kept hE.iok hG1.grow hv (j := 2) (by lia)]; exact hu2
      have hhi : (BitVec.setWidth 64 (img1.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = b := by
        rw [hrdi]; exact ConLecheX86.Prove.Store.unit_val hfo1 hb32
      have hkb1 := ConLecheX86.Link.isSome_decodeE_ext hx1 hkb
      have hr1 := (dec_bounds hG1.img hd1).2.1
      simp only [RA.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64, RCells, StoreCells2, HotCellsApp2, HotCells]
      xnormt
      xrun hk
      refine ConLecheX86.F2.Prove.Walk.Whole.wpS_callHeW (by xtgt) ((hb (dd - 48) (by lia)).1) (x := (RA.sub x ⟨st1, img1, vi1, ws1⟩)) (F := ?F2) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
      case F2 =>
        exact ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdi.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rcx.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.rdx.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 40#64) ↦₆₄ s.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R
      case hd => lia
      case hmem =>
        simp only [goC, RA.sub, RCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
          StoreCells2, HotCellsApp2, HotCells]
        xnormt
        xent
      case hal => have := hE.al; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => rfl
      case hargs =>
        simp only [goC, REntry, RA.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨⟨hG1.img, hG1.vok, hE.fok.mono hG1.ext, by rw [h12]; exact hE.lvl, by rw [h12]; exact hE.r12,
          hG1.call, hE.lim48, ?_⟩, by rw [hhi]; exact hb32, by rw [hhi]; exact hkb1⟩
        intro _
        have : (s.regs.rsp.toBitVec - 40#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        lia
      case hacc =>
        simp only [goC, RAcc, RA.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨StoreAcc2.of_geom hE.sacc hG1.grow.len hG1.grow.tabs hG1.grow.keep, hG1.vacc, hE.nacc⟩
      case hstk =>
        show StackAt (dd - 48) (s.regs.rsp.toBitVec - 40#64 - 8)
        exact stack_kid hE.stk (j := 48) (by lia) hd64 (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
      case hway =>
        intro m' ra' st' h
        exact Runs.done (Or.inl (kid_way h hG1 h14 h15 hbx h12 hkept hhi (fun _ hl => ConLecheX86.F2.Prove.F11.Replace.left_app2 hwf2 (hE.fok_at (Ext.refl _)) hv hrun1 hl) (by rw [← hsp]; exact back5 (by lia) hd64 rfl)))
      case hret =>
        intro s2 _
        refine wpS_openE fun st2 => wpS_openE fun img2 => wpS_openE fun vi2 =>
          wpS_openE fun ws2 => wpS_pure fun hφ2 => ?_
        simp only [RA.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hφ2
        obtain ⟨hrun2, haft2⟩ := hφ2
        rw [hhi, h12] at hrun2
        rw [h14] at haft2
        obtain ⟨hG2, hx2, hd2⟩ := GS.OK.after_go hG1 (hE.fok_at hG1.ext) hkb1 hrun2 haft2
        have hlen2 : img2.us.length = x.img.us.length := hG2.grow.len
        have hr2 := (dec_bounds hG2.img hd2).2.1
        have hd1' := ConLecheX86.Link.isSome_decodeE_ext hx2 hd1
        have hal2 : BitVec.setWidth 8 (img2.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 5#8 := by
          rw [hrdi, hdr_kept hE.iok hG2.grow hv]; exact hdr_tag8 hE.iok hv
        have hix0 : s.regs.rdi.toBitVec.toNat < img2.us.length := by lia
        simp only [RA.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64, RCells, StoreCells2, HotCellsApp2, HotCells]
        xnormt
        xrun hk
        all_goals first | xtagno hal2 | skip
        xcut (.app pl a b s1.regs.rax.toBitVec.toNat st1 ⟨st2, img2, vi2, ws2⟩)
        · refine ⟨⟨⟨by dsimp only; rw [hsp], hbx, h12, h14, h15, rfl, hkept⟩, hE, hge, hpl⟩, hv, hrun1, ?_, ?_, hx2,
            hd1', ?_, hG2⟩
          · dsimp only; simp only [BitVec.toNat_setWidth]; rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
            exact hrun2
          · dsimp only; simp only [BitVec.toNat_setWidth]; lia
          · dsimp only; simp only [BitVec.toNat_setWidth]; rw [Nat.mod_eq_of_lt (by lia), Nat.mod_eq_of_lt (by lia)]
            exact hd2
        · simp only [Mem5, Pushed5, GCells, RCells, StoreCells2, HotCellsApp2, HotCells]
          rw [split48 _ (by lia) hd64, ← hsp, ← hdi, ← hrcB.2, ← hrdB.2, ← hbp, ← h13, ← h14, ← h15, ← hbx]
          xnormt
          xsep hm

end ConLecheX86.F2.Prove.F11.Rfv.GoM
