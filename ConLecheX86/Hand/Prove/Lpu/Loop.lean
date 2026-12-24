import ConLecheX86.Hand.Prove.Lpu.Call
import ConLecheX86.F2.Prove.F9.LpShape

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Lp
open ConLecheX86.F2.Prove.F9.Lp (ls_len ls_kid rd_live2)

namespace ConLecheX86.Hand.Prove.Lpu

open ConLecheX86.Hand.Prove.Lpu.Code

/-- The code of the three entries, block by block. -/
private abbrev codeLB : Program :=
  k0 ++ k1 ++ k2 ++ k3 ++ k4 ++ k5 ++ k6 ++ k7 ++ k8 ++ k9 ++ k9c ++ k10 ++ k11 ++ k12 ++ k13 ++ k14 ++ k15 ++ k16 ++
    k22 ++ k23 ++ k9a ++ k9b ++ k17 ++ k18 ++ k19 ++ k20 ++ k21a ++ k21

/-- The used names of the first `j + 1` elements: those of the first `j`, then element `j`'s. -/
theorem uAll_take_succ (U : Handle → Option (List Handle)) (us : List Handle) {j : Nat} (hj : j < us.length) :
    uAll U (us.take (j + 1)) = cat2 (uAll U (us.take j)) (U us[j]) := by
  rw [List.take_succ_eq_append_getElem hj, uAll_snoc]

private theorem anyAbsU {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

variable [XHost]

/-- The caller's frame around a call from a cut with three words pushed (`s` the state at the cut,
`s.rsp = t.rsp - 24`). -/
private def G3U (R : SepProp) (ra : Int64) (t s : MachineData) : SepProp :=
  ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R

private theorem anyG3U {R : SepProp} {ra : Int64} {t s : MachineData} {m : Mem 64}
    (hm : m ⊨ anyHeap ∗ G3U R ra t s) : m ⊨ anyHeap ∗ R := by
  simp only [G3U] at hm
  exact anyAbsU (anyAbsU (anyAbsU (anyAbsU hm)))

set_option maxHeartbeats 1000000 in
/-- **The region of `lpu_go__lloop`** (with `lpu_go__lend`). -/
theorem r_lloop {k : Nat} (hk : XInfixAt codeL k) (x : UArgs)
    (hb : (lpuQ fun y _ => y.h < x.h).Meets 0 (Kraken.Labels.label! "lpu_go")) (R : SepProp) (ra : Int64)
    (t : MachineData) (us : List Handle) (j : Nat) (D : List Handle) (dw : List (BitVec 32))
    (ws : List (BitVec 64)) :
    (ucuts x R ra t).Region (lpuC.Outcome 0 x R ra t) (.lloop us j D dw ws) := by
  have hk : XInfixAt codeLB k := hk
  xenter hk
  obtain ⟨⟨hrs, hbx3, h143, h153, hbp, hdf, hkept⟩, hent, hv, hlp, hr12, hjl, ⟨hpD, hdict, hwl, hinv⟩,
    hcl⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, hdi, hwf, har, ⟨v', hv', hkd⟩, hspec, hinv0, hdict0, hwl0, hlo, hRb⟩,
    ⟨hrB, hrL, hwR, hwT, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h143]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [h153]; exact h15
  have hbxs : s.regs.rbx.toBitVec = x.R := by rw [hbx3]; exact hbx
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hlo32 : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hrs]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := hrs.symm
  have hlive := rd_live2 hwf har hv
  have hwds : (Node.ls us).units = 2 * (2 + (us.length + 1) / 2) := rfl
  have hlw := hlive.2.1
  rw [hwds] at hlw
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; lia
  have hh3 : s.regs.rbp.toBitVec.toNat + 2 + 1 < x.us.length := by rw [hbp]; simp only [Handle] at *; lia
  obtain ⟨hlen, hlen32⟩ := ls_len hwf.toWF har hv
  have hrB0 := hrB
  simp only [Mem3, UCells, RCells]
  rw [e1, e2, e3, e0, ← h15s]
  rw [← h15s] at hrB
  have hneed : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have harea : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hsa.below (n := 32) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hW : WrOK s.regs.rsp.toBitVec 32 := by
    have := (StackArea.guard (slack := 24) hsa (by lia)).2
    rw [e3] at this; exact this
  have hmem3 : ∀ (D' : List Handle) (dw' : List (BitVec 32)) (ws' : List (BitVec 64)) (m : DataMem),
      m ⊨ UCells x D' dw' ws' s.regs.rsp.toBitVec ∗ G3U R ra t s → m ⊨ Mem3 x R ra t D' dw' ws' := by
    intro D' dw' ws' m hm
    simp only [Mem3, UCells, RCells, G3U] at hm ⊢
    rw [e1, e2, e3, e0]
    xsep hm
  have hfr : ∀ s2 : MachineData, s2.regs.rsp = s.regs.rsp → s2.regs.rbx = s.regs.rbx →
      s2.regs.r14 = s.regs.r14 → s2.regs.r15 = s.regs.r15 → s2.regs.rbp = s.regs.rbp →
      s2.df = false → Kept t s2 → Fr3 x t s2 := by
    intro s2 h1 h2 h4 h5 h6 h7 h8
    exact ⟨by rw [h1, hrs], h2.trans hbx3, h4.trans h143, h5.trans h153, by rw [h6]; exact hbp, h7, h8⟩
  xstep 2
  rw [hbp, hlen]
  xstep 1
  case ht =>
    rename_i heq
    have hjeq : j = us.length := by
      have h := heq
      rw [hr12] at h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this; simp only [Handle] at *; lia
    have hrdi : t.regs.rdi.toBitVec = s.regs.rbp.toBitVec := BitVec.eq_of_toNat_eq (by rw [hdi, hbp])
    rw [hjeq, List.take_of_length_le (Nat.le_refl _)] at hcl
    xrun hk
    xcut (.mark (.ls us) D dw ws)
    · refine ⟨hfr _ rfl rfl rfl rfl rfl hdf hkept, hent, hv, ?_, ⟨hpD, hdict, hwl, hinv⟩, ?_⟩
      · rw [hrdi]; exact idx_eq _
      · rw [hspec.step hv True.intro hlp]
        exact hcl
    · exact hmem3 D dw ws m (by simp only [UCells, RCells, G3U]; rw [← h15s]; xsep hm)
    · lia
  case h.hf =>
    rename_i hne
    have hjlt : j < us.length := by
      have : j ≠ us.length := fun e => by rw [hr12, e] at hne; simp at hne
      lia
    have hoff : (s.regs.r15.toBitVec + s.regs.rbp.toBitVec * 4#64 + s.regs.r12.toBitVec * 4#64 + 16#64 -
        s.regs.r15.toBitVec).toNat = 4 * x.h + 16 + 4 * j := by
      have hB := s.regs.r15.toBitVec.isLt
      rw [hr12, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul,
        BitVec.toNat_mul, hbp]
      simp only [BitVec.toNat_ofNat]; simp only [Handle] at *; lia
    have hmr : X86WP.MemRd (SepProp.Satisfies (((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗
        ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗
          ((X86WP.Heap.pointsToWords32 x.R dw) ∗ ((x.R + 256#64) ↦₃₂ BitVec.ofNat 32 D.length) ∗
            ((x.R + tOff) ↦₆₄* ws)) ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
        (s.regs.r15.toBitVec + s.regs.rbp.toBitVec * 4#64 + s.regs.r12.toBitVec * 4#64 + 16#64) .W32
        ((x.us.getD (x.h + 4 + j) 0#32).setWidth 32) := by
      rw [show x.h + 4 + j = (4 * x.h + 16 + 4 * j) / 4 by simp only [Handle]; lia]
      exact ConLecheX86.Prove.Store.MemRd.of_words32_in_lowU (by xent) hoff (by simp only [Handle]; lia) (by decide)
        (by simp only [Handle] at *; lia)
    have hrd := X86WP.RdOK.within hrB (n := 4) (ea := s.regs.r15.toBitVec + s.regs.rbp.toBitVec * 4#64 +
      s.regs.r12.toBitVec * 4#64 + 16#64) (by rw [hoff]; simp only [Handle] at *; lia)
    xstep 2
    obtain ⟨hkr, hklt, w, hw, hkw⟩ := ls_kid hwf.toWF har hv hjlt
    rw [hkr]
    refine wpS_callU (y := { x with h := us[j], D := D, dw := dw, ws := ws }) (F := G3U R ra t s) (by xtgt) hb
      ?_ ?_ hklt hrB0 hrL hwR hwT hneed harea hal0 hdf ?_ ?_
    · simp only [UCells, RCells, G3U]
      rw [← h15s]
      xent
    · refine ⟨h14s, h15s, hbxs, ?_, hwf, har, ⟨w, hw, hkw⟩, hspec, hinv, hdict, hwl, hlo, hRb⟩
      show (BitVec.setWidth 64 (BitVec.ofNat 32 us[j])).toNat = us[j]
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      simp only [Handle] at hklt hh32 ⊢; lia
    · intro s2 D' dw' ws' hpost
      obtain ⟨hDD, hdict', hwl', hinv', hcl'⟩ := hpost
      xrun hk
      xcut (.lloop us (j + 1) D' dw' ws')
      · refine ⟨hfr _ rfl rfl rfl rfl rfl rfl hkept, hent, hv, hlp, ?_, by lia,
          ⟨hpD.trans hDD, hdict', hwl', hinv'⟩, ?_⟩
        · show s.regs.r12.toBitVec + 1#64 = BitVec.ofNat 64 (j + 1)
          rw [hr12]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          lia
        · show Claim D' (uAll x.U (us.take (j + 1))) (s.regs.r13.toBitVec ||| s2.regs.rax.toBitVec)
          rw [uAll_take_succ x.U us hjlt]
          exact Claim.cat (hcl.prefix hDD hinv'.nodup) hcl'
      · exact hmem3 D' dw' ws' m hm
      · lia
    · intro ra' a' s' hg ha hm'
      exact Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg h143 h153 hkept, ha⟩,
        anyG3U hm'⟩))

end ConLecheX86.Hand.Prove.Lpu
