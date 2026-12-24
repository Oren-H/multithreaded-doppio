import ConLecheX86.F2.Prove.Lvl.SubstFacts
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F5c
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2 cacheWords2)
open ConLecheX86.F2.Prove.F5c (SubstArgs lvlSubstC)
open ConLecheX86.Prove.Store.MakerTail (call0_of_sat bit9_setWidth)

namespace ConLecheX86.F2.Prove.Lvl.Subst
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Lvl

variable [XHost]

/-! ## A `max` or `imax` node: both children by recursive calls, then the maker or the node itself -/

set_option maxHeartbeats 4000000 in
theorem r_bin {k : Nat} (hk : XInfixAt code k) (V : Tables2) (nb : Nat)
    (hrec : (goBelow V nb).Meets 0 (Kraken.Labels.label! "lvl_subst_go"))
    (hmkm : (mkLMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (hmki : (mkLIMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_limax"))
    (x : GArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V (nb + 1) x R ra t).Region ((goBelow V (nb + 1)).Outcome 0 x R ra t) .bin := by
  xenter hk
  obtain ⟨hAt, a, b, hvv⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨⟨hok, hV, hL, hdh, hlim⟩, hbx, hbp, h12n, hdi⟩, hun⟩,
    ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA, hLA, hsa⟩, hstk, hlp, hg⟩ := id hAt
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hmkm' : (mkVC2 V (fun st _ t => (st.decodeL t.regs.rdi.toBitVec.toNat).isSome ∧
      (st.decodeL t.regs.rsi.toBitVec.toNat).isSome)
      (fun st t => st.mkLMax2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) [2]).Meets 0
      (Kraken.Labels.label! "st_mk_lmax") := hmkm
  have hmki' : (mkVC2 V (fun st _ t => (st.decodeL t.regs.rdi.toBitVec.toNat).isSome ∧
      (st.decodeL t.regs.rsi.toBitVec.toNat).isSome)
      (fun st t => st.mkLIMax2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) [2]).Meets 0
      (Kraken.Labels.label! "st_mk_limax") := hmki
  have hnn := ConLecheX86.Link.isSome_nodes_of_decodeL hdh
  obtain ⟨hhl, hh32⟩ := kid_lt hok hnn
  have hrb : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hBw
  have hr15 : s.regs.r15.toBitVec.toNat < 2 ^ 64 := s.regs.r15.toBitVec.isLt
  obtain ⟨hsa32, hstk32, e32⟩ :=
    stack_down2 (m := 24) (n := 8) hsa (by lia) (by lia) (by lia)
  obtain ⟨hrdF, hwrF⟩ := StackArea.guard (slack := 32) hsa (by lia)
  have hlenw := hok.arena.len
  have htopw := hok.wf.top_le
  have hcap := hok.wf2.cap_le
  have htop' := hok.top
  have hax : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.h := by
    simp only [BitVec.toNat_setWidth]; lia
  have hspN : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat := by rw [hsp]
  rcases hvv with hv | hv
  ·
    obtain ⟨halt, hblt, hda, hdb⟩ := max_kid hdh hv
    obtain ⟨hlen3, htag, hfo⟩ := lnode hok.wf2 hok.arena hv
    simp only [FieldsOK2] at hfo
    simp only [tagOf] at htag
    have htop3 := lnode_top hok hv
    have ha32 : a < 2 ^ 32 := Nat.lt_trans halt hh32
    have hb32 : b < 2 ^ 32 := Nat.lt_trans hblt hh32
    have hdil : s.regs.rdi.toBitVec.toNat + 3 < x.img.us.length := by lia
    simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
      MachineData.noMem]
    rw [← h14, ← h15, ← hsp]
    rw [split32 (lo := x.lo) (r := s.regs.rsp.toBitVec) (by lia)]
    xrun hk
    xcallHe hrec with (⟨x.st, x.img, x.vi, x.L, x.n, x.lim, x.lo, a⟩ : GArgs V) (frame := F1)
    case hd => decide
    case hmem =>
      simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
        callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero]
      first | xent | xentU
    case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      simp only [goBelow, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨⟨⟨hok, hV, hL, hda, hlim⟩, hbx, hbp, h12n, lo_half0 hdi hfo ha32 hb32⟩, by lia⟩
    case hacc =>
      simp only [goBelow, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA, hLA, hsa32⟩
    case hstk => exact hstk32
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s1 hres1
      simp only [goBelow, goC]
      refine wpS_open3 (fun st1 img1 vi1 hφ => ?_)
      obtain ⟨hmo1, hok1, hV1, hVA1, hstep1, hext1, hdec1⟩ := hφ
      simp only [afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hmo1 hVA1 hdec1
      have hlen1 : img1.us.length = x.img.us.length := hstep1.1.len
      have htop1 : x.img.top ≤ img1.top := hstep1.1.top
      have hfo1 : u64At img1.us (x.h + 2) = pack a b := by
        rw [old_u64 hstep1.1 (show x.h + 2 + 2 ≤ x.img.top by lia)]; exact hfo
      have hrb1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := by rw [hlen1]; exact hrb
      have hdil1 : x.h + 3 < img1.us.length := by lia
      have hr1 : s1.regs.rax.toBitVec.toNat < 2 ^ 32 :=
        (kid_lt hok1 (ConLecheX86.Link.isSome_nodes_of_decodeL hdec1)).2
      have hL1 : LOK x.L st1 img1 x.n := lok_step hL hstep1.1 hext1
      have hsa1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 :=
        StoreAcc2.of_geom ⟨hS4, hBw, hTA, hTL, hTP⟩ hstep1.1.len hstep1.1.tabs hstep1.1.keep
      have hdb1 : (st1.decodeL b).isSome = true := decodeL_some_ext hext1 hdb
      simp only [GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
      xrun hk
      xcallHe hrec with (⟨st1, img1, vi1, x.L, x.n, x.lim, x.lo, b⟩ : GArgs V) (frame := F2)
      case hd => decide
      case hmem =>
        simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
          callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [memRegion_zero]
        first | xent | xentU
      case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => rfl
      case hargs =>
        simp only [goBelow, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨⟨⟨hok1, hV1, hL1, hdb1, hlim⟩, hbx, hbp, h12n, hi_half0 hax hfo1 ha32 hb32⟩,
          by lia⟩
      case hacc =>
        simp only [goBelow, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hsa1, hVA1, hLA, hsa32⟩
      case hstk => exact hstk32
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
          any_of (by xent) hm'⟩))
      case hret =>
        intro s2 hres2
        simp only [goBelow, goC]
        refine wpS_open3 (fun st2 img2 vi2 hφ => ?_)
        obtain ⟨hmo2, hok2, hV2, hVA2, hstep2, hext2, hdec2⟩ := hφ
        simp only [afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hmo2 hVA2 hdec2
        have hlen2 : img2.us.length = img1.us.length := hstep2.1.len
        have hfo2 : u64At img2.us (x.h + 2) = pack a b := by
          rw [old_u64 hstep2.1 (show x.h + 2 + 2 ≤ img1.top by lia)]; exact hfo1
        have htag1 : fld (hdrAt img1.us x.h) 0 8 = 18 := by
          have e : hdrAt img1.us x.h = hdrAt x.img.us x.h :=
            old_hdr hstep1.1 (show x.h < x.img.top by lia)
          rw [e]; exact htag
        have htag2 : fld (hdrAt img2.us x.h) 0 8 = 18 := by
          have e : hdrAt img2.us x.h = hdrAt img1.us x.h :=
            old_hdr hstep2.1 (show x.h < img1.top by lia)
          rw [e]; exact htag1
        have hrb2 : RdOK s.regs.r15.toBitVec (4 * img2.us.length) := by rw [hlen2]; exact hrb1
        have hdil2 : x.h + 3 < img2.us.length := by lia
        have hr2 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 :=
          (kid_lt hok2 (ConLecheX86.Link.isSome_nodes_of_decodeL hdec2)).2
        have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img2 :=
          StoreAcc2.of_geom hsa1 hstep2.1.len hstep2.1.tabs hstep2.1.keep
        have hstep12 : StoreStep2 x.st st2 x.img img2 := step_trans hstep1 hstep2 hok1 hext2 hext1
        have hext12 : x.st.Ext st2 := ConLecheX86.Model.Store.Ext.trans hext1 hext2
        have hd1' : (st2.decodeL s1.regs.rax.toBitVec.toNat).isSome = true :=
          decodeL_some_ext hext2 hdec1
        have hw1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat =
            s1.regs.rax.toBitVec.toNat := by simp only [BitVec.toNat_setWidth]; lia
        have hw2 : (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat =
            s2.regs.rax.toBitVec.toNat := by simp only [BitVec.toNat_setWidth]; lia
        have hclo : img2.us.getD
            ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 2) 0#32 =
            BitVec.ofNat 32 a := lo32 hax hfo2 ha32 hb32
        have hchi : img2.us.getD
            ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 3) 0#32 =
            BitVec.ofNat 32 b := hi32 hax hfo2 ha32 hb32
        have hX := tagY (ws := img2.us)
          (i := (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat) (c := 18)
          (by rw [hax]; exact htag2)
        have n19 := tagNe hX 19
        simp only [GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
        xnormt
        refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := img2.us) (by xent) hrb2 (fun hU => ?_)
        obtain ⟨rh0, ah0⟩ := hU.tag (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)) (by rw [hax]; lia)
        obtain ⟨rh2, ah2⟩ := hU.unit (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)) 8 2 rfl (by rw [hax]; lia)
        obtain ⟨rh3, ah3⟩ := hU.unit (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)) 12 3 rfl (by rw [hax]; lia)
        xrun hk
        all_goals (first
          | xacc
          |
            (refine exit_runs (fun m hm => Runs.mono ?_ (fun st hst => Or.inl hst))
             refine tail_go (V := V) (x := x) (m := nb + 1) hmkm' ?_ (by first | rfl | exact hdf | assumption)
               (by first
                 | (simp only [BitVec.sub_add_cancel]; rw [hsp])
                 | (rw [hsp]; simp only [BitVec.sub_add_cancel])
                 | (rw [hsp])) hsaved hkept
               hok2 hV2 ?_ ⟨by rw [← h14, ← h15]; exact hsa2, by rw [← h14]; exact hVA2⟩ ?_ ?_ ?_
             · first
                 | exact hal
                 | (simp only [BitVec.sub_add_cancel]; exact hal)
                 | (show (s.regs.rsp.toBitVec).toNat % 16 = 8; exact hal)
             · refine ⟨?_, ?_⟩
               · first
                   | (show (st2.decodeL _).isSome = true; rw [hw1]; exact hd1')
                   | (simp only [hw1]; exact hd1')
               · first
                   | (show (st2.decodeL _).isSome = true; rw [hw2]; exact hdec2)
                   | (simp only [hw2]; exact hdec2)
             · first
                 | exact hstk
                 | (simp only [StackOK, BitVec.sub_add_cancel]; exact hstk)
                 | (show StackAt 0 s.regs.rsp.toBitVec; exact hstk)
             · intro r3 st3 img3 vi3 hmk3 hok3 hV3 hVA3 hgr3 hf3
               first
                 | rw [hw1, hw2] at hmk3
                 | simp only [hw1, hw2] at hmk3
               obtain ⟨U1, hU1⟩ := Option.isSome_iff_exists.mp hd1'
               obtain ⟨U2, hU2⟩ := Option.isSome_iff_exists.mp hdec2
               obtain ⟨-, hx3, hd3⟩ := ConLecheX86.Link.mkLMax2_spec hok2.wf hU1 hU2 hmk3
               have hi3 : st2.intern2 (.l (.max s1.regs.rax.toBitVec.toNat
                   s2.regs.rax.toBitVec.toNat)) = some (r3, st3) := hmk3
               have hk3 : st2.KidsOK (.l (.max s1.regs.rax.toBitVec.toNat s2.regs.rax.toBitVec.toNat)) := by
                 simp only [KidsOK, hU1, hU2, Option.isSome_some, and_self]
               refine ⟨?_, hok3, hV3, hVA3, ?_, ConLecheX86.Model.Store.Ext.trans hext12 hx3, ?_⟩
               · rw [substLW_max hlp hv halt hblt hmo1 hmo2]; exact hmk3
               · exact step_trans hstep12 (step_intern hok2 hi3 hgr3 hf3 hk3) hok2 hx3 hext12
               · rw [hd3]; rfl
             · simp only [GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
               try rw [hsp]
               rw [← h14, ← h15]
               try rw [hsp] at hm
               rw [split32s (lo := x.lo) (r := t.regs.rsp.toBitVec) (by lia)]
               xsep hm)
          |
            (have hra : s1.regs.rax.toBitVec.toNat = a := by
               have key : BitVec.setWidth 32 s1.regs.rax.toBitVec = BitVec.ofNat 32 a := by
                 rw [← hclo]; assumption
               exact (eq32 rfl hr1 ha32).mp key
             have hrb' : s2.regs.rax.toBitVec.toNat = b := by
               have key : BitVec.setWidth 32 s2.regs.rax.toBitVec = BitVec.ofNat 32 b := by
                 rw [← hchi]; assumption
               exact (eq32 rfl hr2 hb32).mp key
             have hhit : st2.mkLMax2 s1.regs.rax.toBitVec.toNat s2.regs.rax.toBitVec.toNat =
                 some (x.h, st2) := by
               rw [hra, hrb']
               exact intern2_hit hok2.wf (node?_of_viewL (hext12.viewL? hv))
             xend
             refine ret_go (by first
                 | (simp only [BitVec.sub_add_cancel]; rw [hsp])
                 | (rw [hsp]; simp only [BitVec.sub_add_cancel])
                 | (show _ + _ = _; rw [hsp])
                 | (rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) rfl hsaved hkept
               ⟨?_, hok2, hV2, h14 ▸ hVA2, hstep12, hext12, ?_⟩ ?_
             · try dsimp only
               first
                 | (rw [hax, substLW_max hlp hv halt hblt hmo1 hmo2]; exact hhit)
                 | (rw [substLW_max hlp hv halt hblt hmo1 hmo2, hhit]
                    congr 2
                    simp only [BitVec.toNat_setWidth]; lia)
             · try dsimp only
               first
                 | (rw [hax]; exact decodeL_some_ext hext12 hdh)
                 | (rw [show _ = x.h from hax]; exact decodeL_some_ext hext12 hdh)
             · simp only [GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
               rw [← h14, ← h15]
               try rw [hsp] at hm
               rw [split32s (lo := x.lo) (r := t.regs.rsp.toBitVec) (by lia)]
               xsep hm))
  ·
    obtain ⟨halt, hblt, hda, hdb⟩ := imax_kid hdh hv
    obtain ⟨hlen3, htag, hfo⟩ := lnode hok.wf2 hok.arena hv
    simp only [FieldsOK2] at hfo
    simp only [tagOf] at htag
    have htop3 := lnode_top hok hv
    have ha32 : a < 2 ^ 32 := Nat.lt_trans halt hh32
    have hb32 : b < 2 ^ 32 := Nat.lt_trans hblt hh32
    have hdil : s.regs.rdi.toBitVec.toNat + 3 < x.img.us.length := by lia
    simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
      MachineData.noMem]
    rw [← h14, ← h15, ← hsp]
    rw [split32 (lo := x.lo) (r := s.regs.rsp.toBitVec) (by lia)]
    xrun hk
    xcallHe hrec with (⟨x.st, x.img, x.vi, x.L, x.n, x.lim, x.lo, a⟩ : GArgs V) (frame := F3)
    case hd => decide
    case hmem =>
      simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
        callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero]
      first | xent | xentU
    case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      simp only [goBelow, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨⟨⟨hok, hV, hL, hda, hlim⟩, hbx, hbp, h12n, lo_half0 hdi hfo ha32 hb32⟩, by lia⟩
    case hacc =>
      simp only [goBelow, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA, hLA, hsa32⟩
    case hstk => exact hstk32
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s1 hres1
      simp only [goBelow, goC]
      refine wpS_open3 (fun st1 img1 vi1 hφ => ?_)
      obtain ⟨hmo1, hok1, hV1, hVA1, hstep1, hext1, hdec1⟩ := hφ
      simp only [afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hmo1 hVA1 hdec1
      have hlen1 : img1.us.length = x.img.us.length := hstep1.1.len
      have htop1 : x.img.top ≤ img1.top := hstep1.1.top
      have hfo1 : u64At img1.us (x.h + 2) = pack a b := by
        rw [old_u64 hstep1.1 (show x.h + 2 + 2 ≤ x.img.top by lia)]; exact hfo
      have hrb1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := by rw [hlen1]; exact hrb
      have hdil1 : x.h + 3 < img1.us.length := by lia
      have hr1 : s1.regs.rax.toBitVec.toNat < 2 ^ 32 :=
        (kid_lt hok1 (ConLecheX86.Link.isSome_nodes_of_decodeL hdec1)).2
      have hL1 : LOK x.L st1 img1 x.n := lok_step hL hstep1.1 hext1
      have hsa1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 :=
        StoreAcc2.of_geom ⟨hS4, hBw, hTA, hTL, hTP⟩ hstep1.1.len hstep1.1.tabs hstep1.1.keep
      have hdb1 : (st1.decodeL b).isSome = true := decodeL_some_ext hext1 hdb
      simp only [GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
      xrun hk
      xcallHe hrec with (⟨st1, img1, vi1, x.L, x.n, x.lim, x.lo, b⟩ : GArgs V) (frame := F4)
      case hd => decide
      case hmem =>
        simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
          callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [memRegion_zero]
        first | xent | xentU
      case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => rfl
      case hargs =>
        simp only [goBelow, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨⟨⟨hok1, hV1, hL1, hdb1, hlim⟩, hbx, hbp, h12n, hi_half0 hax hfo1 ha32 hb32⟩,
          by lia⟩
      case hacc =>
        simp only [goBelow, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hsa1, hVA1, hLA, hsa32⟩
      case hstk => exact hstk32
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
          any_of (by xent) hm'⟩))
      case hret =>
        intro s2 hres2
        simp only [goBelow, goC]
        refine wpS_open3 (fun st2 img2 vi2 hφ => ?_)
        obtain ⟨hmo2, hok2, hV2, hVA2, hstep2, hext2, hdec2⟩ := hφ
        simp only [afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hmo2 hVA2 hdec2
        have hlen2 : img2.us.length = img1.us.length := hstep2.1.len
        have hfo2 : u64At img2.us (x.h + 2) = pack a b := by
          rw [old_u64 hstep2.1 (show x.h + 2 + 2 ≤ img1.top by lia)]; exact hfo1
        have htag1 : fld (hdrAt img1.us x.h) 0 8 = 19 := by
          have e : hdrAt img1.us x.h = hdrAt x.img.us x.h :=
            old_hdr hstep1.1 (show x.h < x.img.top by lia)
          rw [e]; exact htag
        have htag2 : fld (hdrAt img2.us x.h) 0 8 = 19 := by
          have e : hdrAt img2.us x.h = hdrAt img1.us x.h :=
            old_hdr hstep2.1 (show x.h < img1.top by lia)
          rw [e]; exact htag1
        have hrb2 : RdOK s.regs.r15.toBitVec (4 * img2.us.length) := by rw [hlen2]; exact hrb1
        have hdil2 : x.h + 3 < img2.us.length := by lia
        have hr2 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 :=
          (kid_lt hok2 (ConLecheX86.Link.isSome_nodes_of_decodeL hdec2)).2
        have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img2 :=
          StoreAcc2.of_geom hsa1 hstep2.1.len hstep2.1.tabs hstep2.1.keep
        have hstep12 : StoreStep2 x.st st2 x.img img2 := step_trans hstep1 hstep2 hok1 hext2 hext1
        have hext12 : x.st.Ext st2 := ConLecheX86.Model.Store.Ext.trans hext1 hext2
        have hd1' : (st2.decodeL s1.regs.rax.toBitVec.toNat).isSome = true :=
          decodeL_some_ext hext2 hdec1
        have hw1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat =
            s1.regs.rax.toBitVec.toNat := by simp only [BitVec.toNat_setWidth]; lia
        have hw2 : (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat =
            s2.regs.rax.toBitVec.toNat := by simp only [BitVec.toNat_setWidth]; lia
        have hclo : img2.us.getD
            ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 2) 0#32 =
            BitVec.ofNat 32 a := lo32 hax hfo2 ha32 hb32
        have hchi : img2.us.getD
            ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 3) 0#32 =
            BitVec.ofNat 32 b := hi32 hax hfo2 ha32 hb32
        have hX := tagY (ws := img2.us)
          (i := (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat) (c := 19)
          (by rw [hax]; exact htag2)
        have n18 := tagNe hX 18
        simp only [GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
        xnormt
        refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := img2.us) (by xent) hrb2 (fun hU => ?_)
        obtain ⟨rh0, ah0⟩ := hU.tag (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)) (by rw [hax]; lia)
        obtain ⟨rh2, ah2⟩ := hU.unit (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)) 8 2 rfl (by rw [hax]; lia)
        obtain ⟨rh3, ah3⟩ := hU.unit (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)) 12 3 rfl (by rw [hax]; lia)
        xrun hk
        all_goals (first
          | xacc
          |
            (refine exit_runs (fun m hm => Runs.mono ?_ (fun st hst => Or.inl hst))
             refine tail_go (V := V) (x := x) (m := nb + 1) hmki' ?_ (by first | rfl | exact hdf | assumption)
               (by first
                 | (simp only [BitVec.sub_add_cancel]; rw [hsp])
                 | (rw [hsp]; simp only [BitVec.sub_add_cancel])
                 | (rw [hsp])) hsaved hkept
               hok2 hV2 ?_ ⟨by rw [← h14, ← h15]; exact hsa2, by rw [← h14]; exact hVA2⟩ ?_ ?_ ?_
             · first
                 | exact hal
                 | (simp only [BitVec.sub_add_cancel]; exact hal)
                 | (show (s.regs.rsp.toBitVec).toNat % 16 = 8; exact hal)
             · refine ⟨?_, ?_⟩
               · first
                   | (show (st2.decodeL _).isSome = true; rw [hw1]; exact hd1')
                   | (simp only [hw1]; exact hd1')
               · first
                   | (show (st2.decodeL _).isSome = true; rw [hw2]; exact hdec2)
                   | (simp only [hw2]; exact hdec2)
             · first
                 | exact hstk
                 | (simp only [StackOK, BitVec.sub_add_cancel]; exact hstk)
                 | (show StackAt 0 s.regs.rsp.toBitVec; exact hstk)
             · intro r3 st3 img3 vi3 hmk3 hok3 hV3 hVA3 hgr3 hf3
               first
                 | rw [hw1, hw2] at hmk3
                 | simp only [hw1, hw2] at hmk3
               obtain ⟨U1, hU1⟩ := Option.isSome_iff_exists.mp hd1'
               obtain ⟨U2, hU2⟩ := Option.isSome_iff_exists.mp hdec2
               obtain ⟨-, hx3, hd3⟩ := ConLecheX86.Link.mkLIMax2_spec hok2.wf hU1 hU2 hmk3
               have hi3 : st2.intern2 (.l (.imax s1.regs.rax.toBitVec.toNat
                   s2.regs.rax.toBitVec.toNat)) = some (r3, st3) := hmk3
               have hk3 : st2.KidsOK (.l (.imax s1.regs.rax.toBitVec.toNat s2.regs.rax.toBitVec.toNat)) := by
                 simp only [KidsOK, hU1, hU2, Option.isSome_some, and_self]
               refine ⟨?_, hok3, hV3, hVA3, ?_, ConLecheX86.Model.Store.Ext.trans hext12 hx3, ?_⟩
               · rw [substLW_imax hlp hv halt hblt hmo1 hmo2]; exact hmk3
               · exact step_trans hstep12 (step_intern hok2 hi3 hgr3 hf3 hk3) hok2 hx3 hext12
               · rw [hd3]; rfl
             · simp only [GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
               try rw [hsp]
               rw [← h14, ← h15]
               try rw [hsp] at hm
               rw [split32s (lo := x.lo) (r := t.regs.rsp.toBitVec) (by lia)]
               xsep hm)
          |
            (have hra : s1.regs.rax.toBitVec.toNat = a := by
               have key : BitVec.setWidth 32 s1.regs.rax.toBitVec = BitVec.ofNat 32 a := by
                 rw [← hclo]; assumption
               exact (eq32 rfl hr1 ha32).mp key
             have hrb' : s2.regs.rax.toBitVec.toNat = b := by
               have key : BitVec.setWidth 32 s2.regs.rax.toBitVec = BitVec.ofNat 32 b := by
                 rw [← hchi]; assumption
               exact (eq32 rfl hr2 hb32).mp key
             have hhit : st2.mkLIMax2 s1.regs.rax.toBitVec.toNat s2.regs.rax.toBitVec.toNat =
                 some (x.h, st2) := by
               rw [hra, hrb']
               exact intern2_hit hok2.wf (node?_of_viewL (hext12.viewL? hv))
             xend
             refine ret_go (by first
                 | (simp only [BitVec.sub_add_cancel]; rw [hsp])
                 | (rw [hsp]; simp only [BitVec.sub_add_cancel])
                 | (show _ + _ = _; rw [hsp])
                 | (rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) rfl hsaved hkept
               ⟨?_, hok2, hV2, h14 ▸ hVA2, hstep12, hext12, ?_⟩ ?_
             · try dsimp only
               first
                 | (rw [hax, substLW_imax hlp hv halt hblt hmo1 hmo2]; exact hhit)
                 | (rw [substLW_imax hlp hv halt hblt hmo1 hmo2, hhit]
                    congr 2
                    simp only [BitVec.toNat_setWidth]; lia)
             · try dsimp only
               first
                 | (rw [hax]; exact decodeL_some_ext hext12 hdh)
                 | (rw [show _ = x.h from hax]; exact decodeL_some_ext hext12 hdh)
             · simp only [GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
               rw [← h14, ← h15]
               try rw [hsp] at hm
               rw [split32s (lo := x.lo) (r := t.regs.rsp.toBitVec) (by lia)]
               xsep hm))

end ConLecheX86.F2.Prove.Lvl.Subst
