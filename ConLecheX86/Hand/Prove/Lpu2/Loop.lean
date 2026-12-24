import ConLecheX86.Hand.Prove.Lpu2.Call
import ConLecheX86.Hand.Prove.Lpu2.Cuts
import ConLecheX86.F2.Prove.F9.LpShape

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Lp
open ConLecheX86.F2.Prove.F9.Lp (ls_len ls_kid rd_live2 rd_lp2)

namespace ConLecheX86.Hand.Prove.Lpu2

open ConLecheX86.Hand.Prove.Lpu2.Code

/-- The code of `lpu2_go`, block by block. -/
private abbrev codeL : Program :=
  j0 ++ j1 ++ j2 ++ j3 ++ j4 ++ j5 ++ j6 ++ j7 ++ j8 ++ j9 ++ j10 ++ j11 ++ j12 ++ j13 ++ j14 ++ j15 ++ j16 ++
    j17 ++ j18 ++ j19 ++ j20 ++ j21 ++ j22 ++ j23 ++ j24 ++ j25 ++ j26 ++ j27

/-- The used names of the first `j + 1` elements: those of the first `j`, then element `j`'s. -/
private theorem uAll_take_succ (U : Handle → Option (List Handle)) (us : List Handle) {j : Nat}
    (hj : j < us.length) : uAll U (us.take (j + 1)) = cat2 (uAll U (us.take j)) (U us[j]) := by
  rw [List.take_succ_eq_append_getElem hj, uAll_snoc]

/-- Two cells just above the stack area `[lo, b)` join it: the area `[lo, b + 16)`. -/
private theorem join16 {lo b : BitVec 64} (hb : lo.toNat ≤ b.toNat) (hb16 : b.toNat + 16 < 2 ^ 64)
    (w0 w1 : BitVec 64) :
    ((b + 8#64) ↦₆₄ w1) ∗ (b ↦₆₄ w0) ∗ memRegion lo (b.toNat - lo.toNat) ⊢
      memRegion lo ((b + 16#64).toNat - lo.toNat) := by
  have hbl := b.isLt
  have hll := lo.isLt
  have e16 : (b + 16#64).toNat = b.toNat + 16 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [e16, show b.toNat + 16 - lo.toNat = b.toNat - lo.toNat + 8 + 8 by lia,
    memRegion_split lo (b.toNat - lo.toNat + 8) 8 (by lia), memRegion_split lo (b.toNat - lo.toNat) 8 (by lia)]
  have ha0 : lo + BitVec.ofNat 64 (b.toNat - lo.toNat) = b := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have ha1 : lo + BitVec.ofNat 64 (b.toNat - lo.toNat + 8) = b + 8#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [ha0, ha1]
  refine entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))) ?_
  xent

/-- The memory of the list loop, the list's two cells given back to the stack area: the memory with three words
pushed. -/
private theorem mem5_mem3 {x : U2Args} {R : SepProp} {ra : Int64} {t : MachineData} {D2 : List Handle}
    {dw2 : List (BitVec 32)} {ws2 : List (BitVec 64)} {w0 w1 : BitVec 64}
    (hlo : x.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat) {m : Mem 64} (hm : m ⊨ Mem5 x R ra t D2 dw2 ws2 w0 w1) :
    m ⊨ Mem3 x R ra t D2 dw2 ws2 := by
  have hr := t.regs.rsp.toBitVec.isLt
  have h40 : (t.regs.rsp.toBitVec - 40#64).toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hj := join16 (lo := x.lo) (b := t.regs.rsp.toBitVec - 40#64) (by lia) (by lia) w0 w1
  rw [show t.regs.rsp.toBitVec - 40#64 + 8#64 = t.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show t.regs.rsp.toBitVec - 40#64 + 16#64 = t.regs.rsp.toBitVec - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hj
  simp only [Mem5, Mem3, U2Cells] at hm ⊢
  refine Satisfies.mono ?_ hm
  refine entails_trans (Q := (((t.regs.rsp.toBitVec - 32#64) ↦₆₄ w1) ∗ ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ w0) ∗
      memRegion x.lo ((t.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat)) ∗
      ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((X86WP.Heap.pointsToWords32 x.B x.us) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗
          ConLecheX86.Hand.Prove.Lpu.RCells x.R x.D x.dw x.ws ∗ R2Cells x.R D2 dw2 ws2) ∗ R)) (by xent) ?_
  refine entails_trans (sepConj_mono_left hj) ?_
  xent

private theorem anyAbsU {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

/-- The caller's frame around a call from the list loop (`s` the state at the cut, `s.rsp = t.rsp - 40`, `w0` the
value in the cell at `rsp`). -/
private def G5U (R : SepProp) (ra : Int64) (t s : MachineData) (w0 w1 : BitVec 64) : SepProp :=
  ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ w1) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ w0) ∗ R

private theorem anyG5U {R : SepProp} {ra : Int64} {t s : MachineData} {w0 w1 : BitVec 64} {m : Mem 64}
    (hm : m ⊨ anyHeap ∗ G5U R ra t s w0 w1) : m ⊨ anyHeap ∗ R := by
  simp only [G5U] at hm
  exact anyAbsU (anyAbsU (anyAbsU (anyAbsU (anyAbsU (anyAbsU hm)))))

variable [XHost]

set_option maxHeartbeats 1000000 in
/-- **The region of `lpu2_go__lloop`** (with `lpu2_go__lend`). -/
theorem r_lloop {k : Nat} (hk : XInfixAt codeGo k) (x : U2Args)
    (hb : (lpu2Q fun y _ => y.h < x.h).Meets 0 (Kraken.Labels.label! "lpu2_go")) (R : SepProp) (ra : Int64)
    (t : MachineData) (us : List Handle) (j : Nat) (D2 : List Handle) (dw2 : List (BitVec 32))
    (ws2 : List (BitVec 64)) (w0 w1 : BitVec 64) :
    (u2cuts x R ra t).Region (lpu2C.Outcome 0 x R ra t) (.lloop us j D2 dw2 ws2 w0 w1) := by
  have hk : XInfixAt codeL k := hk
  xenter hk
  obtain ⟨⟨hrs, hbx3, h143, h153, hbp, hdf, hkept⟩, hent, hv, hrcx, hjl, ⟨hpD, hdictc, hwlc, hinvc⟩, hcl⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, hdi, hwf, har, ⟨v', hv', hkd'⟩, hlp, hU, hinv, hdict, hwl, hinv2, hdict2, hwl2, hlo,
    hRb⟩, ⟨hrB, hrL, hrR, hrT, hwD, hwS, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h143]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [h153]; exact h15
  have hbxs : s.regs.rbx.toBitVec = x.R := by rw [hbx3]; exact hbx
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hlo40 : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hrs]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 32#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 24#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := hrs.symm
  have hlive := rd_live2 hwf har hv
  have hwds : (Node.ls us).units = 2 * (2 + (us.length + 1) / 2) := rfl
  have hlw := hlive.2.1
  rw [hwds] at hlw
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; lia
  have hh3 : s.regs.rbp.toBitVec.toNat + 2 + 1 < x.us.length := by rw [hbp]; simp only [Handle] at *; lia
  obtain ⟨hlen, hlen32⟩ := ls_len hwf.toWF har hv
  have hrB0 := hrB
  simp only [Mem5, U2Cells]
  rw [e1, e2, e3, e4, e5, e0, ← h15s]
  rw [← h15s] at hrB
  have hneed : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have harea : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hsa.below (n := 48) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hW : WrOK s.regs.rsp.toBitVec 48 := by
    have := (StackArea.guard (slack := 40) hsa (by lia)).2
    rw [e5] at this; exact this
  have hmem5 : ∀ (D2' : List Handle) (dw2' : List (BitVec 32)) (ws2' : List (BitVec 64)) (w0' : BitVec 64) m,
      m ⊨ U2Cells x D2' dw2' ws2' s.regs.rsp.toBitVec ∗ G5U R ra t s w0' w1 →
        m ⊨ Mem5 x R ra t D2' dw2' ws2' w0' w1 := by
    intro D2' dw2' ws2' w0' m hm
    simp only [Mem5, U2Cells, G5U] at hm ⊢
    rw [e1, e2, e3, e4, e5, e0]
    xsep hm
  have hfr : ∀ s2 : MachineData, s2.regs.rsp = s.regs.rsp → s2.regs.rbx = s.regs.rbx →
      s2.regs.r14 = s.regs.r14 → s2.regs.r15 = s.regs.r15 → s2.regs.rbp = s.regs.rbp →
      s2.df = false → FrN 40 x t s2 := by
    intro s2 h1 h2 h4 h5 h6 h7
    exact ⟨by rw [h1, hrs], h2.trans hbx3, h4.trans h143, h5.trans h153, by rw [h6]; exact hbp, h7, Kept.intro⟩
  have hfr24 : ∀ s2 : MachineData, s2.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 16#64 → s2.regs.rbx = s.regs.rbx →
      s2.regs.r14 = s.regs.r14 → s2.regs.r15 = s.regs.r15 → s2.regs.rbp = s.regs.rbp →
      s2.df = false → FrN 24 x t s2 := by
    intro s2 h1 h2 h4 h5 h6 h7
    exact ⟨by rw [h1, hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), h2.trans hbx3, h4.trans h143, h5.trans h153, by rw [h6]; exact hbp, h7,
      Kept.intro⟩
  xstep 2
  rw [hbp, hlen]
  xstep 1
  case ht =>
    rename_i heq
    have hjeq : j = us.length := by
      have h := heq
      rw [hrcx] at h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this; simp only [Handle] at *; lia
    rw [hjeq, List.take_of_length_le (Nat.le_refl _)] at hcl
    xrun hk
    xcut (.mark (.ls us) D2 dw2 ws2)
    · refine ⟨hfr24 _ rfl rfl rfl rfl rfl hdf, hent, hv, ⟨hpD, hdictc, hwlc, hinvc⟩, ?_⟩
      rw [hU.step hv True.intro hlp]
      exact hcl
    · refine mem5_mem3 (w0 := w0) (w1 := w1) (by lia) ?_
      simp only [Mem5, U2Cells]
      rw [e1, e2, e3, e4, e5, e0, ← h15s]
      xsep hm
    · lia
  case h.hf =>
    rename_i hne
    have hjlt : j < us.length := by
      have : j ≠ us.length := fun e => by rw [hrcx, e] at hne; simp at hne
      lia
    have hoff : (s.regs.r15.toBitVec + s.regs.rbp.toBitVec * 4#64 + s.regs.rcx.toBitVec * 4#64 + 16#64 -
        s.regs.r15.toBitVec).toNat = 4 * x.h + 16 + 4 * j := by
      have hB := s.regs.r15.toBitVec.isLt
      rw [hrcx, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul,
        BitVec.toNat_mul, hbp]
      simp only [BitVec.toNat_ofNat]; simp only [Handle] at *; lia
    have hmr : X86WP.MemRd (SepProp.Satisfies (((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ w1) ∗ (s.regs.rsp.toBitVec ↦₆₄ w0) ∗
        ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗
          ConLecheX86.Hand.Prove.Lpu.RCells x.R x.D x.dw x.ws ∗ R2Cells x.R D2 dw2 ws2 ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
        (s.regs.r15.toBitVec + s.regs.rbp.toBitVec * 4#64 + s.regs.rcx.toBitVec * 4#64 + 16#64) .W32
        ((x.us.getD (x.h + 4 + j) 0#32).setWidth 32) := by
      rw [show x.h + 4 + j = (4 * x.h + 16 + 4 * j) / 4 by simp only [Handle]; lia]
      exact ConLecheX86.Prove.Store.MemRd.of_words32_in_lowU (by xent) hoff (by simp only [Handle]; lia) (by decide)
        (by simp only [Handle] at *; lia)
    have hrd := X86WP.RdOK.within hrB (n := 4) (ea := s.regs.r15.toBitVec + s.regs.rbp.toBitVec * 4#64 +
      s.regs.rcx.toBitVec * 4#64 + 16#64) (by rw [hoff]; simp only [Handle] at *; lia)
    xstep 2
    obtain ⟨hkr, hklt, w, hw, hkw⟩ := ls_kid hwf.toWF har hv hjlt
    rw [hkr]
    have hixk : (BitVec.setWidth 64 (BitVec.ofNat 32 us[j])).toNat = us[j] := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; simp only [Handle] at hklt hh32 ⊢; lia
    have hbk : (BitVec.setWidth 64 (BitVec.ofNat 32 us[j])).toNat < x.us.length := by
      rw [hixk]; simp only [Handle] at *; lia
    have hwk : x.st.node? (BitVec.setWidth 64 (BitVec.ofNat 32 us[j])).toNat = some w := by rw [hixk]; exact hw
    have hrcx1 : s.regs.rcx.toBitVec + 1#64 = BitVec.ofNat 64 (j + 1) := by
      rw [hrcx]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      lia
    xrun hk
    · have hlpk : x.st.hasLP us[j] = false := by rw [← hixk]; exact (rd_lp2 har hwk).1 ‹_›
      xcut (.lloop us (j + 1) D2 dw2 ws2 w0 w1)
      · refine ⟨hfr _ rfl rfl rfl rfl rfl hdf, hent, hv, hrcx1, by lia, ⟨hpD, hdictc, hwlc, hinvc⟩, ?_⟩
        rw [uAll_take_succ x.U us hjlt, UsedSpec.cut hU hw hkw hlpk, cat2_nil_right]
        exact hcl
      · exact hmem5 D2 dw2 ws2 w0 m (by simp only [U2Cells, G5U]; rw [← h15s]; xsep hm)
      · lia
    · have hbit := ‹(_ == _) = false›
      have hlpk : x.st.hasLP us[j] = true := by
        cases hc : x.st.hasLP us[j]
        · rw [← hixk] at hc
          exact absurd ((rd_lp2 har hwk).2 hc) (by simpa using hbit)
        · rfl
      refine wpS_callU2 (y := { x with h := us[j], D2 := D2, dw2 := dw2, ws2 := ws2 })
        (F := G5U R ra t s (s.regs.rcx.toBitVec + 1#64) w1) (by xtgt) hb ?_ ?_ hklt hrB0 hrL hrR hrT hwD hwS hneed
        harea hal0 hdf ?_ ?_
      · simp only [U2Cells, G5U]
        rw [← h15s]
        xent
      · refine ⟨h14s, h15s, hbxs, ?_, hwf, har, ⟨w, hw, hkw⟩, hlpk, hU, hinv, hdict, hwl, hinvc, hdictc, hwlc, hlo,
          hRb⟩
        exact hixk
      · intro s2 D2' dw2' ws2' hpost
        obtain ⟨hDD, hdict', hwl', hinv', hcl'⟩ := hpost
        simp only [U2Cells, G5U]
        rw [← h15s]
        xrun hk
        xcut (.lloop us (j + 1) D2' dw2' ws2' (s.regs.rcx.toBitVec + 1#64) w1)
        · refine ⟨hfr _ rfl rfl rfl rfl rfl rfl, hent, hv, hrcx1, by lia,
            ⟨hpD.trans hDD, hdict', hwl', hinv'⟩, ?_⟩
          rw [uAll_take_succ x.U us hjlt]
          exact Claim2.cat (hcl.prefix hDD hinv'.nodup) hcl'
        · exact hmem5 D2' dw2' ws2' _ m (by simp only [U2Cells, G5U]; rw [← h15s]; xsep hm)
        · lia
      · intro ra' a' s' hg ha hm'
        exact Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg h143 h153 hkept, ha⟩,
          anyG5U hm'⟩))

end ConLecheX86.Hand.Prove.Lpu2
