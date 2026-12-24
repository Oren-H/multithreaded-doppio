import ConLecheX86.F2.Prove.F11.RfvGoArm
import ConLecheX86.Prove.F11.RfvGoArm2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Gen.HideBV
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

/-- A unit of the arena as `movl c(%r15,%rdi,4)` reads it (zero-extended into the 64-bit register), at the
register's handle `r`. -/
theorem let_unit {us : List (BitVec 32)} {r : BitVec 64} {h j a : Nat} (hr : r.toNat = h)
    (hf : us.getD (h + j) 0 = BitVec.ofNat 32 a) (ha : a < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD (r.toNat + j) 0#32)).toNat = a := by
  rw [hr]
  exact unit_val hf ha

variable [XHost]

set_option maxHeartbeats 12000000 in
theorem r_let {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RfvCode.code k) (V : Tables2) (dm dd : Nat)
    (hc : ConLecheX86.F2.Prove.F11.Rfv.RfvCallees V dm) (hb : ConLecheX86.F2.Prove.F11.Rfv.RBelow V dm dd)
    (x : ConLecheX86.F2.Prove.F11.Rfv.RA V) (R : SepProp) (ra : Int64) (t : MachineData) (pl : Place) (c0 : NumSt) (a b c : Nat) :
    (ConLecheX86.F2.Prove.F11.Rfv.GoM.cuts V dm dd x R ra t).Region
      (GoOut V dm dd x R ra t) (.lett pl a b c c0) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hbx, h12, h14, h15, hdf, hkept⟩, hE, hge, hpl⟩, hdi, hv, hc0⟩ := hpre
  have hd64 := hE.dd64
  have hroom := hE.room hge
  have hl48 := hE.lim48
  have h48 : 48 + dm ≤ dd := by lia
  have hwf := hE.iok.wf
  have hwf2 := hE.iok.wf2
  have hfo : u64At x.img.us (hOf t + 2) = pack a b ∧ u64At x.img.us (hOf t + 6) = pack c 0 :=
    viewE_fields hE.iok.arena hv
  obtain ⟨hka, hkb, hkc⟩ := ConLecheX86.F2.Prove.Walk.kids_letE hwf hv
  have ha32 := (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hE.iok hka).2.2
  have hb32 := (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hE.iok hkb).2.2
  have hc32 := (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hE.iok hkc).2.2
  obtain ⟨hu2, hu3⟩ := u64At_pack hfo.1 ha32 hb32
  obtain ⟨hu6, -⟩ := u64At_pack hfo.2 hc32 (by decide)
  have hrdi : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
  have hlo : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = a :=
    let_unit hrdi hu2 ha32
  have hu8 : (Node.e (.letE a b c)).units = 8 := rfl
  obtain ⟨-, hspan⟩ := viewE_span hwf2 hE.iok.arena hv
  rw [hu8] at hspan
  have hspan' : t.regs.rdi.toBitVec.toNat + 8 ≤ x.img.us.length := hspan
  have hix7 : t.regs.rdi.toBitVec.toNat + 7 < x.img.us.length := by lia
  have hrdi' : s.regs.rdi.toBitVec.toNat = t.regs.rdi.toBitVec.toNat := hrdi
  have hix2 : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by lia
  obtain ⟨hwS, hwB, -, -, -⟩ := id hE.sacc
  rw [← h14] at hwS
  rw [← h15] at hwB
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hrs, hws⟩ := stack_top hE.stk (n := 48) (by lia)
  rw [ht] at hrs hws
  simp only [Mem5, Pushed5, GCells, RCells, StoreCells2, HotCells, GS.ofA]
  rw [split48 _ (by lia) hd64, ht, ← h14, ← h15, ← hbx]
  xnormt
  as_aux_lemma =>
    xrunH hk
    refine ConLecheX86.F2.Prove.Walk.Whole.wpS_callHeW (by xtgt) ((hb (dd - 48) (by lia)).1) (x := (RA.sub x (GS.ofN x c0))) (F := ?F1) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
    case F1 =>
      exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rdi.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ pl.off) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ keyOf x t) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r13.toBitVec) ∗ R
    case hd => lia
    case hmem =>
      simp only [goC, RA.sub, RCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, StoreCells2,
        HotCells]
      xnormt
      xent
    case hal => have := hE.al; rw [ht] at this; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      simp only [goC, REntry, RA.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hE.iok, hE.vok, hE.fok, by rw [h12]; exact hE.lvl, by rw [h12]; exact hE.r12, hc0.call, hE.lim48, ?_⟩, by rw [hlo]; exact ha32, by rw [hlo]; exact hka⟩
      intro _
      have : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      lia
    case hacc =>
      simp only [goC, RAcc, RA.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h14, h15]
      exact ⟨hE.sacc, hE.vacc, hE.nacc⟩
    case hstk =>
      show StackAt (dd - 48) (s.regs.rsp.toBitVec - 8)
      exact stack_kid hE.stk (j := 48) (by lia) hd64 (by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by repeat (first | exact ConLecheX86.F2.Prove.F11.Rfv.GoM.af_base _ | refine ConLecheX86.F2.Prove.F11.Rfv.GoM.af_cons ?_))))
    case hway =>
      intro m' ra' st' h
      exact Runs.done (Or.inl (kid_way h hc0 h14 h15 hbx h12 hkept hlo (fun _ hl => ConLecheX86.F2.Prove.F11.Replace.left_let1 hwf2 hv hl) (back5' (by lia) hd64 ht)))
    case hret =>
      intro s1 _
      refine wpS_openE fun st1 => wpS_openE fun img1 => wpS_openE fun vi1 =>
        wpS_openE fun ws1 => wpS_pure fun hφ => ?_
      simp only [RA.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hφ
      obtain ⟨hrun1, haft1⟩ := hφ
      rw [hlo, h12] at hrun1
      rw [h14] at haft1
      obtain ⟨hG1, hx1, hd1⟩ :=
        ConLecheX86.F2.Prove.F11.Rfv.GoM.GS.OK.after_go hc0 (hE.fok_at (Ext.refl _)) hka hrun1 haft1
      have hlen1 : img1.us.length = x.img.us.length := hG1.grow.len
      have hu3' : img1.us.getD (t.regs.rdi.toBitVec.toNat + 3) 0 = BitVec.ofNat 32 b := by
        rw [unit_kept hE.iok hG1.grow hv (j := 3) (by rw [hu8]; lia)]; exact hu3
      have hhi : (BitVec.setWidth 64 (img1.us.getD (t.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat = b :=
        let_unit rfl hu3' hb32
      have hix3' : t.regs.rdi.toBitVec.toNat + 3 < img1.us.length := by lia
      have hkb1 := ConLecheX86.Link.isSome_decodeE_ext hx1 hkb
      have hr1 := (dec_bounds hG1.img hd1).2.1
      simp only [RA.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64, RCells, StoreCells2, HotCells]
      xnormt
      xrunH hk
      refine ConLecheX86.F2.Prove.Walk.Whole.wpS_callHeW (by xtgt) ((hb (dd - 48) (by lia)).1) (x := (RA.sub x ⟨st1, img1, vi1, ws1⟩)) (F := ?F2) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
      case F2 =>
        exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rdi.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ pl.off) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ keyOf x t) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r13.toBitVec) ∗ R
      case hd => lia
      case hmem =>
        simp only [goC, RA.sub, RCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
          StoreCells2, HotCells]
        xnormt
        xent
      case hal => have := hE.al; rw [ht] at this; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => rfl
      case hargs =>
        simp only [goC, REntry, RA.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨⟨hG1.img, hG1.vok, hE.fok.mono hG1.ext, by rw [h12]; exact hE.lvl, by rw [h12]; exact hE.r12,
          hG1.call, hE.lim48, ?_⟩, by rw [hhi]; exact hb32, by rw [hhi]; exact hkb1⟩
        intro _
        have : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        lia
      case hacc =>
        simp only [goC, RAcc, RA.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨StoreAcc2.of_geom hE.sacc hG1.grow.len hG1.grow.tabs hG1.grow.keep, hG1.vacc, hE.nacc⟩
      case hstk =>
        show StackAt (dd - 48) (s.regs.rsp.toBitVec - 8)
        exact stack_kid hE.stk (j := 48) (by lia) hd64 (by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by repeat (first | exact ConLecheX86.F2.Prove.F11.Rfv.GoM.af_base _ | refine ConLecheX86.F2.Prove.F11.Rfv.GoM.af_cons ?_))))
      case hway =>
        intro m' ra' st' h
        exact Runs.done (Or.inl (kid_way h hG1 h14 h15 hbx h12 hkept hhi (fun _ hl => ConLecheX86.F2.Prove.F11.Replace.left_let2 hwf2 (hE.fok_at (Ext.refl _)) hv hrun1 hl) (back5' (by lia) hd64 ht)))
      case hret =>
        intro s2 _
        refine wpS_openE fun st2 => wpS_openE fun img2 => wpS_openE fun vi2 =>
          wpS_openE fun ws2 => wpS_pure fun hφ2 => ?_
        simp only [RA.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hφ2
        obtain ⟨hrun2, haft2⟩ := hφ2
        rw [hhi, h12] at hrun2
        rw [h14] at haft2
        obtain ⟨hG2, hx2, hd2⟩ :=
          ConLecheX86.F2.Prove.F11.Rfv.GoM.GS.OK.after_go hG1 (hE.fok_at hG1.ext) hkb1 hrun2 haft2
        have hlen2 : img2.us.length = x.img.us.length := hG2.grow.len
        have hu6' : img2.us.getD (t.regs.rdi.toBitVec.toNat + 6) 0 = BitVec.ofNat 32 c := by
          rw [unit_kept hE.iok hG2.grow hv (j := 6) (by rw [hu8]; lia)]; exact hu6
        have hlo3 : (BitVec.setWidth 64 (img2.us.getD (t.regs.rdi.toBitVec.toNat + 6) 0#32)).toNat = c :=
          let_unit rfl hu6' hc32
        have hix6' : t.regs.rdi.toBitVec.toNat + 6 < img2.us.length := by lia
        have hkc2 := ConLecheX86.Link.isSome_decodeE_ext (hx1.trans hx2) hkc
        have hr2 := (dec_bounds hG2.img hd2).2.1
        simp only [RA.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64, RCells, StoreCells2,
          HotCells]
        xnormt
        xrunH hk
        refine ConLecheX86.F2.Prove.Walk.Whole.wpS_callHeW (by xtgt) ((hb (dd - 48) (by lia)).1) (x := (RA.sub x ⟨st2, img2, vi2, ws2⟩)) (F := ?F3) ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hway ?hacc ?hstk
        case F3 =>
          exact ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
            ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rdi.toBitVec) ∗
            ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ pl.off) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ keyOf x t) ∗
            ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r13.toBitVec) ∗ R
        case hd => lia
        case hmem =>
          simp only [goC, RA.sub, RCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
            StoreCells2, HotCells]
          xnormt
          xent
        case hal => have := hE.al; rw [ht] at this; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        case hdf => rfl
        case hargs =>
          simp only [goC, REntry, RA.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨⟨hG2.img, hG2.vok, hE.fok.mono hG2.ext, by rw [h12]; exact hE.lvl, by rw [h12]; exact hE.r12,
            hG2.call, hE.lim48, ?_⟩, by rw [hlo3]; exact hc32, by rw [hlo3]; exact hkc2⟩
          intro _
          have : (s.regs.rsp.toBitVec - 8).toNat = t.regs.rsp.toBitVec.toNat - 48 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          lia
        case hacc =>
          simp only [goC, RAcc, RA.sub, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [h14, h15]
          exact ⟨StoreAcc2.of_geom hE.sacc hG2.grow.len hG2.grow.tabs hG2.grow.keep, hG2.vacc, hE.nacc⟩
        case hstk =>
          show StackAt (dd - 48) (s.regs.rsp.toBitVec - 8)
          exact stack_kid hE.stk (j := 48) (by lia) hd64 (by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
        case hend =>
          intro ra' a' s' hends hm'
          exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by repeat (first | exact ConLecheX86.F2.Prove.F11.Rfv.GoM.af_base _ | refine ConLecheX86.F2.Prove.F11.Rfv.GoM.af_cons ?_))))
        case hway =>
          intro m' ra' st' h
          exact Runs.done (Or.inl (kid_way h hG2 h14 h15 hbx h12 hkept hlo3 (fun _ hl => ConLecheX86.F2.Prove.F11.Replace.left_let3 hwf2 (hE.fok_at (Ext.refl _)) hv hrun1 hrun2 hl) (back5' (by lia) hd64 ht)))
        case hret =>
          intro s3 _
          refine wpS_openE fun st3 => wpS_openE fun img3 => wpS_openE fun vi3 =>
            wpS_openE fun ws3 => wpS_pure fun hφ3 => ?_
          simp only [RA.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hφ3
          obtain ⟨hrun3, haft3⟩ := hφ3
          rw [hlo3, h12] at hrun3
          rw [h14] at haft3
          obtain ⟨hG3, hx3, hd3⟩ :=
            ConLecheX86.F2.Prove.F11.Rfv.GoM.GS.OK.after_go hG2 (hE.fok_at hG2.ext) hkc2 hrun3 haft3
          have hr3 := (dec_bounds hG3.img hd3).2.1
          have hd1' := ConLecheX86.Link.isSome_decodeE_ext (hx2.trans hx3) hd1
          have hd2' := ConLecheX86.Link.isSome_decodeE_ext hx3 hd2
          simp only [RA.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64, RCells, StoreCells2,
            HotCells]
          xnormt
          xrunH hk
          xcallHe (Contract.Meets.mono_room hc.letE (by lia : dm ≤ dd - 48) (by lia))
            with (⟨st3, img3, vi3⟩ : MkArgs2 V) (frame := F4)
          case F4 =>
            exact NWalk s.regs.r14.toBitVec x.lim ws3 ∗ FvRO s.regs.rbx.toBitVec x.F ∗
              ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rdi.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ pl.off) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ keyOf x t) ∗
              ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
              (s.regs.rsp.toBitVec ↦₆₄ t.regs.r13.toBitVec) ∗ R
          case hd => lia
          case hmem =>
            simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
              Reg64s.set64, StoreCells2, HotCells, sepConj_emp]
            xnormt
            xent
          case hal => have := hE.al; rw [ht] at this; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          case hdf => rfl
          case hargs =>
            simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
              Reg64s.set64]
            refine ⟨hG3.img, hG3.vok, ?_, ?_, ?_⟩ <;>
              (try simp only [ConLecheX86.Prove.F11.Rfv.GoM.zext_id hr1, ConLecheX86.Prove.F11.Rfv.GoM.zext_id hr2,
                ConLecheX86.Prove.F11.Rfv.GoM.zext_id hr3]) <;>
              assumption
          case hacc =>
            simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
              Reg64s.set64]
            rw [h14, h15]
            exact ⟨StoreAcc2.of_geom hE.sacc hG3.grow.len hG3.grow.tabs hG3.grow.keep, hG3.vacc, trivial⟩
          case hstk =>
            show StackAt (dd - 48) (s.regs.rsp.toBitVec - 8)
            exact stack_kid hE.stk (j := 48) (by lia) hd64 (by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
          case hend =>
            intro ra' a' s4 hends hm'
            obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
            exact Runs.done (Or.inl (go_end ⟨by rw [ha']; exact GiveUp.exhausted, h14'.trans h14, h15'.trans h15,
              hdf', kept_trans hkept hk'⟩ hm' (by repeat (first | exact ConLecheX86.F2.Prove.F11.Rfv.GoM.af_base _ | refine ConLecheX86.F2.Prove.F11.Rfv.GoM.af_cons ?_))))
          case hret =>
            intro s4 _
            refine wpS_openE fun st4 => wpS_openE fun img4 => wpS_openE fun vi4 => wpS_pure fun hφ4 => ?_
            simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, afterCall, Reg64s.get64,
              Reg64s.set64] at hφ4
            obtain ⟨hmk, hok4, hvok4, hvacc4, hgr4, -⟩ := hφ4
            try simp only [ConLecheX86.Prove.F11.Rfv.GoM.zext_id hr1, ConLecheX86.Prove.F11.Rfv.GoM.zext_id hr2,
              ConLecheX86.Prove.F11.Rfv.GoM.zext_id hr3] at hmk
            rw [h14] at hvacc4
            have hx4 : Ext st3 st4 := ConLecheX86.F2.Prove.F11.Replace.RfvAux.internE2_ext hG3.img.wf2 hmk
            have hG4 := ConLecheX86.F2.Prove.F11.Rfv.GoM.GS.OK.after_mk (g := ⟨st3, img3, vi3, ws3⟩) hG3 hx4 hok4
              hvok4 hvacc4 hgr4
            have hrunT : ConLecheX86.F2.Prove.F11.Replace.rfv (fOf x t) (hOf t) x.st =
                some (s4.regs.rax.toBitVec.toNat, st4) := by
              rw [ConLecheX86.F2.Prove.F11.Replace.rfv_let' hwf2 hv]; simp only [hrun1, hrun2, hrun3]; exact hmk
            have hgT := ConLecheX86.F2.Prove.F11.Replace.rfv_grows hwf2 (hE.fok_at (Ext.refl _)) hE.hdec hrunT
            have hr4 := (dec_bounds hok4 hgT.2.2).2.1
            simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, afterCall, Reg64s.get64,
              Reg64s.set64, StoreCells2, HotCells, sepConj_emp]
            xnormt
            xrunH hk
            xcut (.put pl s4.regs.rax.toBitVec.toNat ⟨st4, img4, vi4, ws3⟩)
            · exact ⟨⟨⟨by dsimp only; first | exact hsp | (rw [hsp]; try ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hbx, h12, h14, h15, rfl,
                hkept⟩, hE, hge, hpl⟩, hrunT, rfl, hr4, hG4⟩
            · simp only [Mem5, Pushed5, GCells, RCells, StoreCells2, HotCells]
              rw [split48 _ (by lia) hd64, ht, ← h14, ← h15, ← hbx]
              xnormt
              xsep hm

end ConLecheX86.F2.Prove.F11.Rfv.GoM
