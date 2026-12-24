import ConLecheX86.Hand.F2.Prove.Kept.LpMark.Regs

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Lp (LpKind LpSpec PsOK names lpKind kidsW)
open ConLecheX86.F2.Prove.F9.Lp (LArgs LpCells rd_live2 rd_lp2 rd_tag2)

namespace ConLecheX86.Hand.F2.Prove.Kept.LpMark

variable [XHost]

/-- **The entry.** -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts ans x R ra t).Region ((lpMarkC ans).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hr, hdf, hargs, hacc⟩ := hpre
  obtain ⟨a1, a2, a3, a4, a5, hwf, har, hvk, hlp, hps, hspec, hal, hfr, hst, hlo, hA⟩ := id hargs
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := id hacc
  obtain ⟨rg, zm, fl, df, dm⟩ := s
  dsimp only at hr hdf hmem ⊢
  subst hr
  have hb3 : RdOK (t.regs.r14.toBitVec + 56#64) 8 := by rw [a1]; exact b3
  have hb4 : RdOK (t.regs.r14.toBitVec + 532#64) 4 := by rw [a1]; exact b4
  have hl := t.regs.rsp.toBitVec.isLt
  have hlo' : x.lo.toNat ≤ t.regs.rsp.toBitVec.toNat := b6.1
  have hR0 : RdOK t.regs.rsp.toBitVec 8 := by
    obtain ⟨_, _, hw⟩ := b6
    exact RdOK.of_wr (hw.within (by have := x.lo.isLt; rw [BitVec.toNat_sub]; omega))
  have htab : TabOK x [] x.aws := ⟨⟨hal, hst, fun k _ _ => LiveFrom.refl k _ _⟩, fun i hi hg => absurd hg (hfr i hi)⟩
  show wpS _ _ _ _ (Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (LpCells x x.aws t.regs.rsp.toBitVec ∗ R)))
  unfold LpCells
  rw [← a1]
  xrun hk
  ·
    xcut .out
    · exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, htab.1, hR0⟩
    · unfold LpCells; rw [← a1]; xsep hm
    · exact Nat.succ_pos _
  · have hlim : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
      have h : t.regs.rsp.toBitVec.ult x.lim = false := by assumption
      simpa [BitVec.ult] using h
    have e8 : (t.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - 8 := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hS : Stat ans x t := ⟨hargs, hacc, hlim⟩
    have hw : WrOK (t.regs.rsp.toBitVec - 8#64) 8 := hS.wr (by rw [e8]; omega) (by rw [e8]; omega)
    rw [free_split (lo := x.lo) (p := t.regs.rsp.toBitVec) (by omega)]
    xrun hk
    xcut (.node ⟨[], [], x.aws, t.regs.rsp.toBitVec - 8#64⟩ x.h)
    · refine ⟨⟨hS, ⟨rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdf⟩, htab, fun k h => by cases h⟩, a5, Inv.start hvk⟩
      · show (t.regs.rsp.toBitVec - 8#64).toNat + 8 * 0 + 8 = _
        omega
      · show x.lo.toNat ≤ (t.regs.rsp.toBitVec - 8#64).toNat
        omega
    · unfold WMem
      rw [List.map_nil, X86WP.Heap.pointsToWords64_nil, emp_sepConj, ← a1]
      xsep hm
    · show 16 * t.regs.r10.toBitVec.toNat + 4 * 0 + 4 < 16 * t.regs.r10.toBitVec.toNat + 5
      omega

/-- **`no`** from the entry: nothing was pushed. -/
theorem r_out {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts ans x R ra t).Region ((lpMarkC ans).Outcome 0 x R ra t) .out := by
  xenter hk
  obtain ⟨hd, hsv, hdf, ha, hR⟩ := hpre
  have e : s.regs.rdx.toBitVec = t.regs.rsp.toBitVec := by rw [hd]
  have hR' : RdOK s.regs.rdx.toBitVec 8 := by rw [e]; exact hR
  show wpS _ _ _ _ (Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (LpCells x x.aws t.regs.rsp.toBitVec ∗ R)))
  rw [← e]
  xrun hk
  xend
  refine m_ret (aws := x.aws) ?_ hdf hsv ha (.inr rfl) ?_
  · show s.regs.rdx.toBitVec + 8#64 = _
    rw [e]
  · rw [← e]; exact hm

/-- **`node`**: has the slot this walk's number? -/
theorem r_node {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : G) (c : Handle) :
    (cuts ans x R ra t).Region ((lpMarkC ans).Outcome 0 x R ra t) (.node g c) := by
  xenter hk
  obtain ⟨hC, hdi, hI⟩ := hpre
  have hc2 : (BitVec.setWidth 32 (s.regs.rdi.toBitVec + s.regs.rdi.toBitVec)).toNat = 2 * c % 2 ^ 32 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_add, hdi]; omega
  have hgen : BitVec.setWidth 32 s.regs.r8.toBitVec = x.gen := by rw [hC.rk.r8]; exact BitVec.setWidth_setWidth_of_le _ (by decide) |>.trans (BitVec.setWidth_eq _)
  show wpS _ _ _ _ (Satisfies (WMem x R ra t g))
  xstep 3
  have hcx := idx_val _ c hc2
  obtain ⟨r, hr⟩ : ∃ r, BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.rdi.toBitVec + s.regs.rdi.toBitVec) &&& 131070#32) = r := ⟨_, rfl⟩
  rw [hr] at hcx ⊢
  refine wpS_name fun P hP => ?_
  obtain ⟨⟨m0, a0⟩, -⟩ := hC.rd (P := P) (F := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((X86WP.Heap.pointsToWords32 x.B x.us) ∗ (ConLecheX86.Prove.F9.pointsToWords32RO x.ps x.pv ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ (((x.S + 532#64) ↦₃₂ x.gen) ∗
    (memRegion x.lo (g.p.toNat - x.lo.toNat) ∗ ((g.p ↦₆₄* (g.W.map (BitVec.ofNat 64))) ∗ (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ R)))))))) (by rw [hP]; unfold WMem; xent) hcx
  have r0 := RdOK.of_wr a0
  clear a0
  xrun hk
  · subst hP
    have he : wGen g.aws (slot c) = BitVec.setWidth 32 s.regs.r8.toBitVec := by assumption
    xcut (.same g c)
    · exact ⟨hC.to ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hdi, hI, hcx, he.trans hgen⟩
    · exact hm
    · show turns g s + 3 < turns g s + 4
      omega
  · subst hP
    xcut (.new g c)
    · exact ⟨hC.to ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hdi, hI, hcx⟩
    · exact hm
    · show turns g s + 2 < turns g s + 4
      omega

/-- **`same`**: is it this node's? -/
theorem r_same {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : G) (c : Handle) :
    (cuts ans x R ra t).Region ((lpMarkC ans).Outcome 0 x R ra t) (.same g c) := by
  xenter hk
  obtain ⟨hC, hdi, hI, hcx, hg⟩ := hpre
  obtain ⟨-, l2, -⟩ := hC.live hI List.mem_cons_self
  show wpS _ _ _ _ (Satisfies (WMem x R ra t g))
  refine wpS_name fun P hP => ?_
  obtain ⟨-, m4, a4⟩ := hC.rd (P := P) (F := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((X86WP.Heap.pointsToWords32 x.B x.us) ∗ (ConLecheX86.Prove.F9.pointsToWords32RO x.ps x.pv ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ (((x.S + 532#64) ↦₃₂ x.gen) ∗
    (memRegion x.lo (g.p.toNat - x.lo.toNat) ∗ ((g.p ↦₆₄* (g.W.map (BitVec.ofNat 64))) ∗ (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ R)))))))) (by rw [hP]; unfold WMem; xent) hcx
  have r4 := RdOK.of_wr a4
  clear a4
  xrun hk
  ·
    subst hP
    xcut (.new g c)
    · exact ⟨hC.to ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hdi, hI, hcx⟩
    · exact hm
    · show turns g s + 2 < turns g s + 3
      omega
  · subst hP
    have he : wRes g.aws (slot c) = BitVec.setWidth 32 s.regs.rdi.toBitVec := by assumption
    have hin : (c : Nat) ∈ g.V := by
      have := hC.tab.2 (c % kSlots) (Nat.mod_lt _ (by decide)) hg
      rw [show kslot lpKind (c % kSlots) = slot c from rfl, he, BitVec.toNat_setWidth, hdi, Nat.mod_eq_of_lt l2] at this
      exact this
    xcut (.pop g)
    · exact ⟨hC.to ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hI.again hin⟩
    · exact hm
    · show turns g s + 1 < turns g s + 3
      omega

/-- **`new`**: the node gets its stamp. -/
theorem r_new {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : G) (c : Handle) :
    (cuts ans x R ra t).Region ((lpMarkC ans).Outcome 0 x R ra t) (.new g c) := by
  xenter hk
  obtain ⟨hC, hdi, hI, hcx⟩ := hpre
  obtain ⟨hle, v, hv, hkd⟩ := hI.wait c List.mem_cons_self
  obtain ⟨e14, e15, -, e3, hB, -, -⟩ := hC.facts
  obtain ⟨l1, l2, -⟩ := hC.live hI List.mem_cons_self
  obtain ⟨-, -, -, -, -, hwf, har, -⟩ := hC.st.args
  have htg := rd_tag2 har hv
  have hdi' := hdi
  rw [← hdi] at l1 htg
  simp only [Handle] at l1 htg hdi
  obtain ⟨w8, w12⟩ := hC.wa hcx
  have hla := hC.tab.1.1
  have hgen : BitVec.setWidth 32 s.regs.r8.toBitVec = x.gen := by rw [hC.rk.r8]; exact BitVec.setWidth_setWidth_of_le _ (by decide) |>.trans (BitVec.setWidth_eq _)
  have hres : (BitVec.setWidth 32 s.regs.rdi.toBitVec).toNat = c := by rw [BitVec.toNat_setWidth, hdi]; exact Nat.mod_eq_of_lt l2
  show wpS _ _ _ _ (Satisfies (WMem x R ra t g))
  unfold WMem
  rw [← e15]
  xrun hk
  · xcut (.no g)
    · exact hC.to ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · unfold WMem; rw [← e15]; xsep hm
    · exact Nat.succ_pos _
  · have hr10 : 1 ≤ s.regs.r10.toBitVec.toNat := by
      have h : s.regs.r10.toBitVec.ult 1#64 = false := by assumption
      rcases Nat.eq_zero_or_pos s.regs.r10.toBitVec.toNat with h0 | h0
      · rw [BitVec.eq_of_toNat_eq (y := 0#64) h0] at h; exact absurd h (by decide)
      · exact h0
    refine wpS_given (slot_wr0 (A := x.A) (aws := g.aws) (c := c) (by xent) hla e3 hcx (BitVec.setWidth 32 s.regs.r8.toBitVec)) fun hw1 => ?_
    xstep 1
    clear hw1
    refine wpS_given (slot_wr4 (A := x.A) (c := c) (by xent) (by rw [List.length_set]; exact hla) e3 hcx (BitVec.setWidth 32 s.regs.rdi.toBitVec)) fun hw2 => ?_
    xstep 1
    clear hw2
    have hput := wPut_key (ws := g.aws) (j := slot c) (by rw [hla]; have := slot_lt c; omega) x.gen (BitVec.setWidth 32 s.regs.rdi.toBitVec)
    rw [hgen]
    rw [← hput]
    have htab := hC.tab.put (c := c) (key := wKey g.aws (slot c)) hres
    obtain ⟨aws', ha'⟩ : ∃ aws', wPut g.aws (slot c) (wKey g.aws (slot c)) x.gen (BitVec.setWidth 32 s.regs.rdi.toBitVec) = aws' := ⟨_, rfl⟩
    rw [ha'] at htab ⊢
    have e10 : (s.regs.r10.toBitVec - 1#64).toNat = s.regs.r10.toBitVec.toNat - 1 := by
      have := s.regs.r10.toBitVec.isLt
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    xrun hk
    ·
      xcut (.t { g with aws := aws' } c v)
      · exact ⟨hC.stamp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ htab, hdi', hI, hv, hkd⟩
      · unfold WMem; rw [← e15]; xsep hm
      · show 16 * (s.regs.r10.toBitVec - 1#64).toNat + 4 * g.W.length + 17 < 16 * s.regs.r10.toBitVec.toNat + 4 * g.W.length + 2
        rw [e10]; omega
    · obtain ⟨a, b, rfl⟩ := shape5 (tag8_of htg (by decide) (by assumption))
      obtain ⟨hf, hlt⟩ := two_flds (a := a) (b := b) hC hle hv trivial rfl rfl
      xcut (.two { g with V := c :: g.V, aws := aws' } c a b)
      · exact ⟨(hC.stamp ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ htab).met ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hdi', kids_in hI hwf.toWF hv hkd trivial (ks := [a, b]) rfl, hf, hlt⟩
      · unfold WMem; rw [← e15]; xsep hm
      · show 16 * (s.regs.r10.toBitVec - 1#64).toNat + 4 * g.W.length + 11 < 16 * s.regs.r10.toBitVec.toNat + 4 * g.W.length + 2
        rw [e10]; omega

end ConLecheX86.Hand.F2.Prove.Kept.LpMark
