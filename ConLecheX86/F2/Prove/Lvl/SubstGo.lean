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

/-! ## The loop over the names -/

set_option maxHeartbeats 4000000 in
/-- The loop's region. The two loads are taken from the lists' placements once (`uloc_rd`); the steps read them from the
context, so no case split on the placements is needed. -/
theorem r_look {k : Nat} (hk : XInfixAt code k) (V : Tables2) (nb : Nat)
    (x : GArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V nb x R ra t).Region ((goBelow V nb).Outcome 0 x R ra t) .look := by
  xenter hk
  obtain ⟨hAt, nm, i, hv, hnm, hax, hcx, hin, hne⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨⟨hok, hV, hL, hdh, hlim⟩, hbx, hbp, h12n, hdi⟩, hun⟩,
    ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA, hLA, hsa⟩, hstk, hlp, hg⟩ := id hAt
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hrr : RdOK s.regs.rsp.toBitVec 8 := by
    have := hstk.1; rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 0 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  obtain ⟨hn, hks, hvs, hdec, hxb⟩ := id hL
  have hh32 := (kid_lt hok (ConLecheX86.Link.isSome_nodes_of_decodeL hdh)).2
  have hcap : x.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  have htop : x.img.top ≤ x.img.us.length := by
    rw [hok.arena.len]; have := hok.wf2.top_le; have := hok.top; lia
  have hrb : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hBw
  have hkA := uloc_acc hrb hLA.1 hLA.2.1 hks htop hcap hxb hbx hcx hin
  have hvA := uloc_acc hrb hLA.1 hLA.2.2 hvs htop hcap hxb hbp hcx hin
  have hklt : x.L.ksL.getD i 0 < 2 ^ 32 := uloc_lt hks hin
  have hvlt : x.L.vsL.getD i 0 < 2 ^ 32 := uloc_lt hvs hin
  simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells, MachineData.noMem]
  rw [← h14, ← h15]
  refine wpS_have (fun M => X86WP.MemRd M (s.regs.rbx.toBitVec + s.regs.rcx.toBitVec * 4#64) .W32
      (BitVec.ofNat 32 (x.L.ksL.getD i 0)) ∧
    X86WP.MemRd M (s.regs.rbp.toBitVec + s.regs.rcx.toBitVec * 4#64) .W32 (BitVec.ofNat 32 (x.L.vsL.getD i 0)))
    ⟨uloc_rd (by xent) (by xent) (by xent) hks htop hcap hxb hbx hcx hin,
      uloc_rd (by xent) (by xent) (by xent) hvs htop hcap hxb hbp hcx hin⟩ fun hrd => ?_
  obtain ⟨hrK, hrV⟩ := hrd
  have hn64 := s.regs.r12.toBitVec.isLt
  xrun hk
  ·
    rename_i hb hc
    have hkne : nm ≠ x.L.ksL.getD i 0 := fun h => by
      rw [(eq32 hax hnm hklt).mpr h] at hb; simp at hb
    have hi1 : i + 1 < x.n := by
      have h2 := ne_of_beqF hc
      rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h2
      lia
    xcut .look
    · refine ⟨hAt, nm, i + 1, hv, hnm, hax, ?_, hi1, ?_⟩
      · try dsimp only
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
        · exact hne j hj
        · subst hj; exact fun h => hkne h.symm
    · simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
        MachineData.noMem]
      rw [← h14, ← h15]
      xsep hm
    · try dsimp only
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  ·
    rename_i hb
    have hkeq : nm = x.L.ksL.getD i 0 := (eq32 hax hnm hklt).mp hb
    xend
    refine ret_go (by show _ + _ = _; rw [hsp]) hdf hsaved hkept
      ⟨?_, hok, hV, h14 ▸ hVA, step_refl _ _, ext_refl _, ?_⟩ ?_
    · try dsimp only
      rw [setW_ofNat hvlt, substLW_param hlp hv,
        look_found _ _ i (by lia) (by lia) (fun j hj => hne j hj) hkeq.symm]
      rfl
    · try dsimp only
      rw [setW_ofNat hvlt]
      exact hdec _ (getD_mem_take hin (by lia))
    · simp only [GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
      rw [← h14, ← h15]
      rw [hsp] at hm
      xsep hm
  ·
    rename_i hb hc
    have hkne : nm ≠ x.L.ksL.getD i 0 := fun h => by
      rw [(eq32 hax hnm hklt).mpr h] at hb; simp at hb
    have hieq : i + 1 = x.n := by
      have h2 := eq_of_beqT hc
      rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h2
      lia
    xend
    have hax' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.h := by
      simp only [BitVec.toNat_setWidth]; lia
    refine ret_go (by show _ + _ = _; rw [hsp]) hdf hsaved hkept (self_phi hok hV (h14 ▸ hVA) ?_ ?_) ?_
    · try dsimp only
      rw [hax', substLW_param hlp hv, look_none _ _ (fun j hj => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < i + 1 by lia) with hj' | hj'
        · exact hne j hj'
        · subst hj'; exact fun h => hkne h.symm)]; rfl
    · try dsimp only
      rw [hax']; exact hdh
    · simp only [GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
      rw [← h14, ← h15]
      rw [hsp] at hm
      xsep hm

/-! ## The entry: the guard, the tag `L_PARAM`, the cutoff, the rest of the dispatch on the tag -/

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (V : Tables2) (nb : Nat)
    (x : GArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V nb x R ra t).Region ((goBelow V nb).Outcome 0 x R ra t) .entry := by
  xenter hk
  have hpre0 := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨⟨hok, hV, hL, hdh, hlim⟩, hbx, hbp, h12n, hdi⟩, hun⟩,
    ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA, hLA, hsa⟩, hstk⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells, MachineData.noMem]
  rw [← h14, ← h15]
  xstep 2
  xstep 1
  · xend
    exact out_exh (m := nb) h14 h15 hdf hkept (any_of (by xent) hm)
  · have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      have h := ‹s.regs.rsp.toBitVec.ult x.lim = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
      exact h
    have hrr : RdOK s.regs.rsp.toBitVec 8 := by
      have := hstk.1; rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 0 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
      exact this
    have hn := ConLecheX86.Link.isSome_nodes_of_decodeL hdh
    obtain ⟨hhl, hh32⟩ := kid_lt hok hn
    have hdil : s.regs.rdi.toBitVec.toNat < x.img.us.length := by lia
    have hbit : (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32).toNat.testBit 9 = x.st.hasLP x.h := by
      rw [hdi]
      have e := kidHdr hok hn
      simp only [hdrAt, BitVec.toNat_setWidth] at e
      rw [Nat.mod_eq_of_lt (by have := (x.img.us.getD x.h 0).isLt; lia)] at e
      exact e
    have hax : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.h := by
      simp only [BitVec.toNat_setWidth]; lia
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.img.us) (by xent) hBw (fun hU => ?_)
    obtain ⟨rh0, ah0⟩ := hU.tag s.regs.rdi.toBitVec hdil
    obtain ⟨rh4, ah4⟩ := hU.unit0 s.regs.rdi.toBitVec hdil
    cases hlp : x.st.hasLP x.h
    ·
      have hz : x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 512#32 = 0#32 := by
        rw [and512, hbit, hlp]; rfl
      have m20 := noLP_ne20 hok hdi hdh hlp
      xrun hk
      xend
      refine ret_go (by show _ + _ = _; rw [hsp]) hdf hsaved hkept (self_phi hok hV (h14 ▸ hVA) ?_ ?_) ?_
      · try dsimp only
        rw [hax]; exact substLW_noLP hlp
      · try dsimp only
        rw [hax]; exact hdh
      · simp only [GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
        rw [← h14, ← h15]
        rw [hsp] at hm
        xsep hm
    · have hz : x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 512#32 = 512#32 := by
        rw [and512, hbit, hlp]; rfl
      have hz' : x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 512#32 ≠ 0#32 := by
        rw [hz]; decide
      have har := hok.arena
      have hAt : AtRegs V nb x t s :=
        ⟨hsp, hsaved, hdf, hkept, hal, hpre0.2.2.2.2.2.1, hpre0.2.2.2.2.2.2.1, hstk, hlp, hg⟩
      obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hdh
      rcases U with _ | u1 | ⟨u1, u2⟩ | ⟨u1, u2⟩ | p
      ·
        have hv := decodeL_inv hU
        obtain ⟨-, htag, -⟩ := lnode hok.wf2 har hv
        simp only [tagOf] at htag
        have hX := tagY (ws := x.img.us) (i := s.regs.rdi.toBitVec.toNat) (c := 16) (by rw [hdi]; exact htag)
        have m20 := tagNe8 (tag8 (us := x.img.us) hdi htag) 20; have n17 := tagNe hX 17; have n18 := tagNe hX 18; have n19 := tagNe hX 19
        xrun hk
        xend
        refine ret_go (by show _ + _ = _; rw [hsp]) hdf hsaved hkept (self_phi hok hV (h14 ▸ hVA) ?_ ?_) ?_
        · try dsimp only
          rw [hax]; exact substLW_zero hlp hv
        · try dsimp only
          rw [hax]; exact hdh
        · simp only [GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
          rw [← h14, ← h15]
          rw [hsp] at hm
          xsep hm
      ·
        obtain ⟨a, hv, -, -⟩ := decodeL_inv hU
        obtain ⟨-, htag, -⟩ := lnode hok.wf2 har hv
        simp only [tagOf] at htag
        have hX := tagY (ws := x.img.us) (i := s.regs.rdi.toBitVec.toNat) (c := 17) (by rw [hdi]; exact htag)
        have m20 := tagNe8 (tag8 (us := x.img.us) hdi htag) 20
        xrun hk
        xcut .succ
        · exact ⟨hAt, a, hv⟩
        · simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
            MachineData.noMem]
          rw [← h14, ← h15]
          xsep hm
      ·
        obtain ⟨a, b, hv, -, -, -, -⟩ := decodeL_inv hU
        obtain ⟨-, htag, -⟩ := lnode hok.wf2 har hv
        simp only [tagOf] at htag
        have hX := tagY (ws := x.img.us) (i := s.regs.rdi.toBitVec.toNat) (c := 18) (by rw [hdi]; exact htag)
        have m20 := tagNe8 (tag8 (us := x.img.us) hdi htag) 20; have n17 := tagNe hX 17
        xrun hk
        xcut .bin
        · exact ⟨hAt, a, b, Or.inl hv⟩
        · simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
            MachineData.noMem]
          rw [← h14, ← h15]
          xsep hm
      ·
        obtain ⟨a, b, hv, -, -, -, -⟩ := decodeL_inv hU
        obtain ⟨-, htag, -⟩ := lnode hok.wf2 har hv
        simp only [tagOf] at htag
        have hX := tagY (ws := x.img.us) (i := s.regs.rdi.toBitVec.toNat) (c := 19) (by rw [hdi]; exact htag)
        have m20 := tagNe8 (tag8 (us := x.img.us) hdi htag) 20; have n17 := tagNe hX 17; have n18 := tagNe hX 18
        xrun hk
        xcut .bin
        · exact ⟨hAt, a, b, Or.inr hv⟩
        · simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
            MachineData.noMem]
          rw [← h14, ← h15]
          xsep hm
      ·
        obtain ⟨nh, hv, hlt, -⟩ := decodeL_inv hU
        obtain ⟨-, htag, -⟩ := lnode hok.wf2 har hv
        simp only [tagOf] at htag
        have hX8 := tag8 (us := x.img.us) hdi htag
        xrun hk
        xcut .param
        · exact ⟨hAt, nh, hv, hlt⟩
        · simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
            MachineData.noMem]
          rw [← h14, ← h15]
          xsep hm

/-! ## A parameter: its name, then the loop -/

set_option maxHeartbeats 4000000 in
theorem r_param {k : Nat} (hk : XInfixAt code k) (V : Tables2) (nb : Nat)
    (x : GArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V nb x R ra t).Region ((goBelow V nb).Outcome 0 x R ra t) .param := by
  xenter hk
  obtain ⟨hAt, nm, hv, hlt⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨⟨hok, hV, hL, hdh, hlim⟩, hbx, hbp, h12n, hdi⟩, hun⟩,
    ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA, hLA, hsa⟩, hstk, hlp, hg⟩ := id hAt
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hn := ConLecheX86.Link.isSome_nodes_of_decodeL hdh
  obtain ⟨hhl, hh32⟩ := kid_lt hok hn
  obtain ⟨hlen, -, hfo⟩ := lnode hok.wf2 hok.arena hv
  simp only [FieldsOK2] at hfo
  have hdil : s.regs.rdi.toBitVec.toNat + 3 < x.img.us.length := by lia
  have hnm : nm < 2 ^ 32 := Nat.lt_trans hlt hh32
  have hLn := hL.1
  have hrr : RdOK s.regs.rsp.toBitVec 8 := by
    have := hstk.1; rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 0 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells, MachineData.noMem]
  rw [← h14, ← h15]
  xrun hk
  ·
    have hnpos : 0 < x.n := by
      rename_i hz
      have h2 := ne_of_beqF hz
      simp only [BitVec.toNat_ofNat] at h2
      lia
    xcut .look
    · refine ⟨hAt, nm, 0, hv, hnm, ?_, rfl, hnpos, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      exact lo_half0 hdi hfo hnm (by decide)
    · simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
        MachineData.noMem]
      rw [← h14, ← h15]
      xsep hm
    · have := s.regs.r12.toBitVec.isLt
      lia
  ·
    have hn0 : x.n = 0 := by
      rename_i hz
      have := congrArg BitVec.toNat hz
      simp only [BitVec.toNat_ofNat] at this
      lia
    xend
    have hax' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.h := by
      simp only [BitVec.toNat_setWidth]; lia
    refine ret_go (by show _ + _ = _; rw [hsp]) hdf hsaved hkept (self_phi hok hV (h14 ▸ hVA) ?_ ?_) ?_
    · try dsimp only
      rw [hax', substLW_param hlp hv, look_none _ _ (fun j hj => absurd hj (by lia))]; rfl
    · try dsimp only
      rw [hax']; exact hdh
    · simp only [GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
      rw [← h14, ← h15]
      rw [hsp] at hm
      xsep hm

/-! ## A `succ` node: the child by a recursive call, then the maker or the node itself -/

set_option maxHeartbeats 4000000 in
theorem r_succ {k : Nat} (hk : XInfixAt code k) (V : Tables2) (nb : Nat)
    (hrec : (goBelow V nb).Meets 0 (Kraken.Labels.label! "lvl_subst_go"))
    (hmk : (mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (x : GArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V (nb + 1) x R ra t).Region ((goBelow V (nb + 1)).Outcome 0 x R ra t) .succ := by
  xenter hk
  obtain ⟨hAt, u, hv⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨⟨hok, hV, hL, hdh, hlim⟩, hbx, hbp, h12n, hdi⟩, hun⟩,
    ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA, hLA, hsa⟩, hstk, hlp, hg⟩ := id hAt
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  obtain ⟨hult, hdu⟩ := succ_kid hdh hv
  have hnn := ConLecheX86.Link.isSome_nodes_of_decodeL hdh
  obtain ⟨hhl, hh32⟩ := kid_lt hok hnn
  obtain ⟨hlen3, htag, hfo⟩ := lnode hok.wf2 hok.arena hv
  simp only [FieldsOK2] at hfo
  have htop3 := lnode_top hok hv
  have hu32 : u < 2 ^ 32 := Nat.lt_trans hult hh32
  have hrb : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hBw
  have hr15 : s.regs.r15.toBitVec.toNat < 2 ^ 64 := s.regs.r15.toBitVec.isLt
  have hlenw := hok.arena.len
  have htopw := hok.wf.top_le
  have hcap := hok.wf2.cap_le
  have htop' := hok.top
  have hdil : s.regs.rdi.toBitVec.toNat + 3 < x.img.us.length := by lia
  have hax : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.h := by
    simp only [BitVec.toNat_setWidth]; lia
  have hspN : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat := by rw [hsp]
  obtain ⟨hsa16, hstk16, e16⟩ :=
    stack_down2 (m := 8) (n := 8) hsa (by lia) (by lia) (by lia)
  obtain ⟨hrdF, hwrF⟩ := StackArea.guard (slack := 32) hsa (by lia)
  simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
    MachineData.noMem]
  rw [← h14, ← h15, ← hsp]
  rw [split16 (lo := x.lo) (r := s.regs.rsp.toBitVec) (by lia)]
  have hmk' : (mkVC2 V (fun st _ t => (st.decodeL t.regs.rdi.toBitVec.toNat).isSome)
      (fun st t => st.mkLSucc2 t.regs.rdi.toBitVec.toNat) [2]).Meets 0
      (Kraken.Labels.label! "st_mk_lsucc") := hmk
  xrun hk
  xcallHe hrec with (⟨x.st, x.img, x.vi, x.L, x.n, x.lim, x.lo, u⟩ : GArgs V) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
      callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero]
    first | xent | xentU
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [goBelow, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨⟨hok, hV, hL, hdu, hlim⟩, hbx, hbp, h12n, lo_half0 hdi hfo hu32 (by decide)⟩, by lia⟩
  case hacc =>
    simp only [goBelow, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA, hLA, hsa16⟩
  case hstk => exact hstk16
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
      any_of (by xent) hm'⟩))
  case hret =>
    intro s' hres
    simp only [goBelow, goC]
    refine wpS_open3 (fun st1 img1 vi1 hφ => ?_)
    obtain ⟨hmo, hok1, hV1, hVA1, hstep1, hext1, hdec1⟩ := hφ
    simp only [afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hmo hVA1 hdec1
    have hlen1 : img1.us.length = x.img.us.length := hstep1.1.len
    have hfo1 : u64At img1.us (x.h + 2) = pack u 0 := by
      rw [old_u64 hstep1.1 (show x.h + 2 + 2 ≤ x.img.top by lia)]; exact hfo
    have hrb1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := by rw [hlen1]; exact hrb
    have hdil1 : x.h + 3 < img1.us.length := by lia
    have hr32 : s'.regs.rax.toBitVec.toNat < 2 ^ 32 :=
      (kid_lt hok1 (ConLecheX86.Link.isSome_nodes_of_decodeL hdec1)).2
    have hcmp : img1.us.getD
        ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 2) 0#32 =
        BitVec.ofNat 32 u := lo32 hax hfo1 hu32 (by decide)
    have hwidth : (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat =
        s'.regs.rax.toBitVec.toNat := by simp only [BitVec.toNat_setWidth]; lia
    have hsa1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 :=
      StoreAcc2.of_geom ⟨hS4, hBw, hTA, hTL, hTP⟩ hstep1.1.len hstep1.1.tabs hstep1.1.keep
    simp only [GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
    xrun hk
    all_goals (first
      | xacc
      |
        (rename_i hb
         rw [hcmp] at hb
         have hru : s'.regs.rax.toBitVec.toNat = u := (eq32 rfl hr32 hu32).mp hb
         have hhit : st1.mkLSucc2 s'.regs.rax.toBitVec.toNat = some (x.h, st1) := by
           rw [hru]
           exact intern2_hit hok1.wf (node?_of_viewL (hext1.viewL? hv))
         xend
         refine ret_go (by first
             | (rw [hsp, BitVec.sub_add_cancel])
             | (rw [BitVec.sub_add_cancel, hsp])
             | (show _ + _ = _; rw [hsp])
             | (rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) rfl hsaved hkept
           ⟨?_, hok1, hV1, h14 ▸ hVA1, hstep1, hext1, ?_⟩ ?_
         · try dsimp only
           first
             | (rw [hax, substLW_succ hlp hv hult hmo]; exact hhit)
             | (rw [substLW_succ hlp hv hult hmo, hhit]
                congr 2
                simp only [BitVec.toNat_setWidth]; lia)
         · try dsimp only
           first
             | (rw [hax]; exact decodeL_some_ext hext1 hdh)
             | (rw [show _ = x.h from hax]; exact decodeL_some_ext hext1 hdh)
         · simp only [GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
           rw [← h14, ← h15]
           try rw [hsp] at hm
           rw [split16 (lo := x.lo) (r := t.regs.rsp.toBitVec) (by lia)]
           xsep hm)
      |
        (refine exit_runs (fun m hm => Runs.mono ?_ (fun st hst => Or.inl hst))
         refine tail_go (V := V) (x := x) (m := nb + 1) hmk' ?_ (by first | rfl | exact hdf | assumption)
           (by first
             | (rw [hsp, BitVec.sub_add_cancel])
             | (rw [BitVec.sub_add_cancel, hsp])
             | (rw [hsp])) hsaved hkept
           hok1 hV1 ?_ ⟨by rw [← h14, ← h15]; exact hsa1, by rw [← h14]; exact hVA1⟩ ?_ ?_ ?_
         · first
             | exact hal
             | (rw [BitVec.sub_add_cancel]; exact hal)
             | (show (s.regs.rsp.toBitVec - 8#64 + 8#64).toNat % 16 = 8
                rw [BitVec.sub_add_cancel]; exact hal)
         · first
             | (show (st1.decodeL _).isSome = true; rw [hwidth]; exact hdec1)
             | (simp only [hwidth]; exact hdec1)
         · first
             | exact hstk
             | (show StackAt 0 (s.regs.rsp.toBitVec - 8#64 + 8#64)
                rw [BitVec.sub_add_cancel]; exact hstk)
             | (simp only [StackOK, BitVec.sub_add_cancel]; exact hstk)
         · intro r2 st2 img2 vi2 hmk2 hok2 hV2 hVA2 hgr2 hf2
           first | rw [hwidth] at hmk2 | simp only [hwidth] at hmk2
           obtain ⟨U1, hU1⟩ := Option.isSome_iff_exists.mp hdec1
           obtain ⟨-, hx2, hd2⟩ := ConLecheX86.Link.mkLSucc2_spec hok1.wf hU1 hmk2
           have hi2 : st1.intern2 (.l (.succ s'.regs.rax.toBitVec.toNat)) = some (r2, st2) := hmk2
           have hk2 : st1.KidsOK (.l (.succ s'.regs.rax.toBitVec.toNat)) := by
             simp only [KidsOK, hU1, Option.isSome_some]
           refine ⟨?_, hok2, hV2, hVA2, ?_, ConLecheX86.Model.Store.Ext.trans hext1 hx2, ?_⟩
           · rw [substLW_succ hlp hv hult hmo]; exact hmk2
           · exact step_trans hstep1 (step_intern hok1 hi2 hgr2 hf2 hk2) hok1 hx2 hext1
           · rw [hd2]; rfl
         · simp only [GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
           try rw [hsp]
           rw [← h14, ← h15]
           try rw [hsp] at hm
           rw [split16 (lo := x.lo) (r := t.regs.rsp.toBitVec) (by lia)]
           xsep hm))

end ConLecheX86.F2.Prove.Lvl.Subst
