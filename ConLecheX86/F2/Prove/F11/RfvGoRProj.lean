import ConLecheX86.F2.Prove.F11.RfvGoArm
import ConLecheX86.F2.Prove.F11.RfvGoCuts
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.F11.RfvCode
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.RfvGoArm2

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

theorem proj_unit_kept {st : Store} {img img' : StoreImg2} (hok : StoreImgOK2 st img) (hgr : Grow2 img img') {h : Nat}
    {v : NodeE} (hv : st.viewE? h = some v) {j : Nat} (hj : j < (Node.e v).units) :
    img'.us.getD (h + j) 0 = img.us.getD (h + j) 0 := by
  obtain ⟨ent, he, hn⟩ := ConLecheX86.Prove.F11.entry_of_viewE hv
  have h2 := (hok.wf2.span h ent he).2
  rw [hn] at h2
  simp only [Handle] at h2
  exact hgr.old (h + j) (by rw [hok.top]; lia)

/-- The 64-bit read of units `h + j`, `h + j + 1` of a viewed node is kept by a grown image. -/
theorem proj_u64_kept {st : Store} {img img' : StoreImg2} (hok : StoreImgOK2 st img) (hgr : Grow2 img img') {h : Nat}
    {v : NodeE} (hv : st.viewE? h = some v) {j : Nat} (hj : j + 1 < (Node.e v).units) :
    u64At img'.us (h + j) = u64At img.us (h + j) := by
  unfold u64At
  rw [proj_unit_kept hok hgr hv (j := j) (by lia), show h + j + 1 = h + (j + 1) by lia,
    proj_unit_kept hok hgr hv (j := j + 1) hj]

variable [XHost]

set_option maxHeartbeats 8000000 in
theorem r_proj {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RfvCode.code k) (V : Tables2) (dm dd : Nat)
    (hc : RfvCallees V dm) (hb : RBelow V dm dd) (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData) (pl : Place) (c0 : NumSt)
    (sn i e : Nat) :
    (ConLecheX86.F2.Prove.F11.Rfv.GoM.cuts V dm dd x R ra t).Region (GoOut V dm dd x R ra t)
      (.proj pl sn i e c0) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hbx, h12, h14, h15, hdf, hkept⟩, hE, hge, hpl⟩, hdi, hv, hc0⟩ := hpre
  have hd64 := hE.dd64
  have hroom := hE.room hge
  have hl48 := hE.lim48
  have h48 : 48 + dm ≤ dd := by lia
  have hwf := hE.iok.wf
  have hwf2 := hE.iok.wf2
  have hfo : u64At x.img.us (hOf t + 2) = pack sn e ∧ u64At x.img.us (hOf t + 6) = BitVec.ofNat 64 i :=
    viewE_fields hE.iok.arena hv
  obtain ⟨hdsn, hke⟩ := ConLecheX86.F2.Prove.Walk.kids_proj hwf hv
  obtain ⟨hsnh, heh⟩ := proj_kids_lt hwf hv
  have hi64 := proj_fits hwf hv
  have hh32 := hE.h32
  have he32 : e < 2 ^ 32 := (dec_bounds hE.iok hke).2.1
  have hsn32 : sn < 2 ^ 32 := by lia
  have hrdi : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
  have hu23 := u64At_pack hfo.1 hsn32 he32
  have hu3 : x.img.us.getD (hOf t + 3) 0 = BitVec.ofNat 32 e := by
    have := hu23.2; simpa only [Nat.add_assoc] using this
  have hhi : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat = e := by
    rw [hrdi]; exact unit_val hu3 he32
  have hu8 : (Node.e (.proj sn i e)).units = 8 := rfl
  obtain ⟨-, hspan⟩ := viewE_span hwf2 hE.iok.arena hv
  have hix7 : t.regs.rdi.toBitVec.toNat + 7 < x.img.us.length := by
    have : t.regs.rdi.toBitVec.toNat + (Node.e (.proj sn i e)).units ≤ x.img.us.length := hspan
    lia
  have hrdi' : s.regs.rdi.toBitVec.toNat = t.regs.rdi.toBitVec.toNat := hrdi
  have hix3 : s.regs.rdi.toBitVec.toNat + 3 < x.img.us.length := by lia
  obtain ⟨hwS, hwB, -, -, -⟩ := id hE.sacc
  rw [← h14] at hwS
  rw [← h15] at hwB
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hrs, hws⟩ := stack_top hE.stk (n := 48) (by lia)
  rw [ht] at hrs hws
  simp only [Mem5, Pushed5, GCells, RCells, StoreCells2, HotCells,
    ConLecheX86.F2.Prove.F11.Rfv.GoM.GS.ofA]
  rw [split48 _ (by lia) hd64, ht, ← h14, ← h15, ← hbx]
  xnormt
  as_aux_lemma =>
    xrun hk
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
      refine ⟨⟨hE.iok, hE.vok, hE.fok, by rw [h12]; exact hE.lvl, by rw [h12]; exact hE.r12, hc0.call, hE.lim48, ?_⟩, by rw [hhi]; exact he32, by rw [hhi]; exact hke⟩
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
      exact Runs.done (Or.inl (go_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
    case hway =>
      intro m' ra' st' h
      exact Runs.done (Or.inl (kid_way h hc0 h14 h15 hbx h12 hkept hhi (fun _ hl => ConLecheX86.F2.Prove.F11.Replace.left_proj hwf2 hv hl) (back5' (by lia) hd64 ht)))
    case hret =>
      intro s1 _
      refine wpS_openE fun st1 => wpS_openE fun img1 => wpS_openE fun vi1 =>
        wpS_openE fun ws1 => wpS_pure fun hφ => ?_
      simp only [RA.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hφ
      obtain ⟨hrun1, haft1⟩ := hφ
      rw [hhi, h12] at hrun1
      rw [h14] at haft1
      obtain ⟨hG1, hx1, hd1⟩ := GS.OK.after_go hc0 (hE.fok_at (Ext.refl _)) hke hrun1 haft1
      have hlen1 : img1.us.length = x.img.us.length := hG1.grow.len
      have hix7' : t.regs.rdi.toBitVec.toNat + 7 < img1.us.length := by lia
      have hix2' : t.regs.rdi.toBitVec.toNat + 2 < img1.us.length := by lia
      have hu2_1 : img1.us.getD (t.regs.rdi.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 sn := by
        rw [proj_unit_kept hE.iok hG1.grow hv (j := 2) (by rw [hu8]; lia)]; exact hu23.1
      have hu6_1 : u64At img1.us (t.regs.rdi.toBitVec.toNat + 6) = BitVec.ofNat 64 i := by
        rw [proj_u64_kept hE.iok hG1.grow hv (j := 6) (by rw [hu8]; lia)]; exact hfo.2
      have hsnv : (BitVec.setWidth 64 (img1.us.getD (t.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = sn :=
        unit_val hu2_1 hsn32
      have hiv : (u64At img1.us (t.regs.rdi.toBitVec.toNat + 6)).toNat = i := by
        rw [hu6_1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]
      have hr1 := (dec_bounds hG1.img hd1).2.1
      have hrdx : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat =
          s1.regs.rax.toBitVec.toNat := by
        rw [zext_id hr1]
      have hsn1 := isSomeN_ext hx1 hdsn
      simp only [RA.sub, callEntry, afterCall, Reg64s.get64, Reg64s.set64, RCells, StoreCells2, HotCells]
      xnormt
      xrun hk
      xcallHe (Contract.Meets.mono_room hc.proj (by lia : dm ≤ dd - 48) (by lia))
        with (⟨st1, img1, vi1⟩ : MkArgs2 V) (frame := F2)
      case F2 =>
        exact NWalk s.regs.r14.toBitVec x.lim ws1 ∗ FvRO s.regs.rbx.toBitVec x.F ∗
          ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rdi.toBitVec) ∗
          ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ pl.off) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ keyOf x t) ∗
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
          (s.regs.rsp.toBitVec ↦₆₄ t.regs.r13.toBitVec) ∗ R
      case hd => lia
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64, StoreCells2, HotCells, sepConj_emp]
        xnormt
        xent
      case hal => have := hE.al; rw [ht] at this; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => rfl
      case hargs =>
        simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        refine ⟨hG1.img, hG1.vok, hc.decl _ _ _ hG1.vok, ?_, ?_⟩
        · first | (rw [hsnv]; exact hsn1) | exact hsn1
        · first | (rw [hrdx]; exact hd1) | exact hd1
      case hacc =>
        simp only [ConLecheX86.F2.Prove.Store.mkProjVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        rw [h14, h15]
        exact ⟨StoreAcc2.of_geom hE.sacc hG1.grow.len hG1.grow.tabs hG1.grow.keep, hG1.vacc, trivial⟩
      case hstk =>
        show StackAt (dd - 48) (s.regs.rsp.toBitVec - 8)
        exact stack_kid hE.stk (j := 48) (by lia) hd64 (by rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      case hend =>
        intro ra' a' s2 hends hm'
        obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
        exact Runs.done (Or.inl (go_end ⟨by rw [ha']; exact GiveUp.exhausted, h14'.trans h14, h15'.trans h15,
          hdf', kept_trans hkept hk'⟩ hm' (by xaf)))
      case hret =>
        intro s2 _
        refine wpS_openE fun st2 => wpS_openE fun img2 => wpS_openE fun vi2 => wpS_pure fun hφ2 => ?_
        simp only [ConLecheX86.F2.Prove.Store.mkProjVC, callEntry, afterCall, Reg64s.get64,
          Reg64s.set64] at hφ2
        obtain ⟨hmk, hok2, hvok2, hvacc2, hgr2, -⟩ := hφ2
        try rw [hsnv] at hmk
        try rw [hiv] at hmk
        try rw [hrdx] at hmk
        rw [h14] at hvacc2
        have hx2 : Ext st1 st2 := ConLecheX86.F2.Prove.F11.Replace.RfvAux.internE2_ext hG1.img.wf2 hmk
        have hG2 := GS.OK.after_mk hG1 hx2 hok2 hvok2 hvacc2 hgr2
        have hrunT : ConLecheX86.F2.Prove.F11.Replace.rfv (fOf x t) (hOf t) x.st =
            some (s2.regs.rax.toBitVec.toNat, st2) := by
          rw [ConLecheX86.F2.Prove.F11.Replace.rfv_proj' hwf2 hv]; simp only [hrun1]; exact hmk
        have hgT := ConLecheX86.F2.Prove.F11.Replace.rfv_grows hwf2 (hE.fok_at (Ext.refl _)) hE.hdec hrunT
        have hr2 := (dec_bounds hok2 hgT.2.2).2.1
        simp only [ConLecheX86.F2.Prove.Store.mkProjVC, callEntry, afterCall, Reg64s.get64, Reg64s.set64,
          StoreCells2, HotCells, sepConj_emp]
        xnormt
        xrun hk
        xcut (.put pl s2.regs.rax.toBitVec.toNat ⟨st2, img2, vi2, ws1⟩)
        · exact ⟨⟨⟨by dsimp only; first | exact hsp | (rw [hsp]; try ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hbx, h12, h14, h15, rfl,
            hkept⟩, hE, hge, hpl⟩, hrunT, rfl, hr2, hG2⟩
        · simp only [Mem5, Pushed5, GCells, RCells, StoreCells2, HotCells]
          rw [split48 _ (by lia) hd64, ht, ← h14, ← h15, ← hbx]
          xnormt
          xsep hm

end ConLecheX86.F2.Prove.F11.Rfv.GoM
