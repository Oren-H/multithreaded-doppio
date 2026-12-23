import ConLecheX86.Hand.Prove.Lpu.Call
import ConLecheX86.F2.Prove.F9.LpShape

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Lp
open ConLecheX86.Prove.F9.Lp (LpKind kid1 kid2 kid3 K1 K2 isLet kid1_kind kid2_kind kid3_kind)
open ConLecheX86.F2.Prove.F9.Lp (Compound kid1_read kid2_read kid3_read)

namespace ConLecheX86.Hand.Prove.Lpu

open ConLecheX86.Hand.Prove.Lpu.Code

/-- At a compound node, `stepU` is the union over its children. -/
theorem stepU_compound {U : Handle → Option (List Handle)} {v : Node} (hc : Compound v) :
    stepU U v = uAll U (kidsU v) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> first | rfl | exact False.elim hc

/-- A `letE` node has 4 words. -/
theorem let_words4 {v : Node} (h : isLet v = true) : 4 ≤ v.words := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_)
  all_goals first | exact Bool.noConfusion h | exact Nat.le_refl 4

/-- The caller's frame around a call from an arm (`s` = the state at the arm's cut, `s.rsp = t.rsp - 24`): the three
pushed words, the return address and `R`. -/
def ArmFr (R : SepProp) (ra : Int64) (t s : MachineData) : SepProp :=
  ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r12.toBitVec) ∗ R

theorem armAny {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

theorem armAnyFr {R : SepProp} {ra : Int64} {t s : MachineData} {m : Mem 64} (hm : m ⊨ anyHeap ∗ ArmFr R ra t s) :
    m ⊨ anyHeap ∗ R := by
  simp only [ArmFr] at hm; exact armAny (armAny (armAny (armAny hm)))

/-- The code of the three entries, block by block (`codeL` unfolded to its blocks). -/
abbrev codeLArms : Program :=
  k0 ++ k1 ++ k2 ++ k3 ++ k4 ++ k5 ++ k6 ++ k7 ++ k8 ++ k9 ++ k10 ++ k11 ++ k12 ++ k13 ++ k14 ++ k15 ++ k16 ++
    k22 ++ k23 ++ k9a ++ k9b ++ k17 ++ k18 ++ k19 ++ k20 ++ k21 ++ k21a

variable [XHost]

set_option maxHeartbeats 1000000 in
/-- **`lpu_go__w1h`**: the one child at unit `h + 3`. -/
theorem r_w1h {k : Nat} (hk : XInfixAt codeL k) (x : UArgs)
    (hb : (lpuQ fun y _ => y.h < x.h).Meets 0 (Kraken.Labels.label! "lpu_go")) (R : SepProp) (ra : Int64)
    (t : MachineData) (v : Node) :
    (ucuts x R ra t).Region (lpuC.Outcome 0 x R ra t) (.w1h v) := by
  have hk : XInfixAt codeLArms k := hk
  xenter hk
  obtain ⟨⟨hrs, hbx3, h143, h153, hbp, hdf, hkept⟩, hent, hv, hlp, harm, hr12, hr13⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, hdi, hwf, har, ⟨v', hv', hkd'⟩, hU, hinv, hdict, hwl, hlo, hRb⟩,
    ⟨hrB, hrL, hwR, hwT, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have hvv : v' = v := Option.some.inj (hv'.symm.trans hv)
  have hkd : LpKind v := by rw [← hvv]; exact hkd'
  obtain ⟨hcp, hk2, hkids⟩ := harm
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h143]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [h153]; exact h15
  have hbxs : s.regs.rbx.toBitVec = x.R := by rw [hbx3]; exact hbx
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hrs]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hrs]; bv_omega
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hrs]; bv_omega
  have e2 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; bv_omega
  have e3 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := hrs.symm
  have hlive := ConLecheX86.F2.Prove.F9.Lp.rd_live2 hwf har hv
  have hu := ConLecheX86.F2.Prove.F9.Lp.compound_units hcp
  have hw2 : 2 ≤ v.words := by unfold Node.words; split <;> (try split) <;> omega
  have hh : s.regs.rbp.toBitVec.toNat < x.us.length := by rw [hbp]; simp only [Handle] at *; omega
  have hh3 : s.regs.rbp.toBitVec.toNat + 3 < x.us.length := by rw [hbp]; simp only [Handle] at *; omega
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; omega
  have hrB0 := hrB
  simp only [Mem3, UCells]
  rw [e1, e2, e3, e0, ← h15s]
  rw [← h15s] at hrB
  have hneed : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have harea : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hsa.below (n := 32) (by omega)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hrs]; bv_omega] at this
    exact this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hmem3 : ∀ (D : List Handle) (dw : List (BitVec 32)) (ws : List (BitVec 64)) m,
      m ⊨ UCells x D dw ws s.regs.rsp.toBitVec ∗ ArmFr R ra t s → m ⊨ Mem3 x R ra t D dw ws := by
    intro D dw ws m hm
    simp only [Mem3, UCells, ArmFr] at hm ⊢
    rw [e1, e2, e3, e0]
    xsep hm
  have hfr : ∀ s2 : MachineData, s2.regs.rsp = s.regs.rsp → s2.regs.rbx = s.regs.rbx →
      s2.regs.r14 = s.regs.r14 → s2.regs.r15 = s.regs.r15 → s2.regs.rbp = s.regs.rbp →
      s2.df = false → Fr3 x t s2 := by
    intro s2 h1 h2 h4 h5 h6 h7
    exact ⟨by rw [h1, hrs], h2.trans hbx3, h4.trans h143, h5.trans h153, by rw [h6]; exact hbp, h7, Kept.intro⟩
  xrun hk
  obtain ⟨hk2r, hk2lt⟩ := kid2_read hwf.toWF har hv hcp hk2
  have hkv := kid2_kind hwf.toWF hv hk2
  rw [hbp, hk2r]
  refine wpS_callU (y := { x with h := kid2 v }) (F := ArmFr R ra t s)
    (by xtgt) hb ?_ ?_ ?_ hrB0 hrL hwR hwT hneed harea hal0 hdf ?_ ?_
  · simp only [UCells, ArmFr]
    rw [← h15s]
    xent
  · refine ⟨?_, ?_, ?_, ?_, hwf, har, hkv, hU, hinv, hdict, hwl, hlo, hRb⟩
    · simpa [callEntry, Reg64s.get64, Reg64s.set64] using h14s
    · simpa [callEntry, Reg64s.get64, Reg64s.set64] using h15s
    · simpa [callEntry, Reg64s.get64, Reg64s.set64] using hbxs
    · show (BitVec.setWidth 64 (BitVec.ofNat 32 (kid2 v))).toNat = kid2 v
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      simp only [Handle] at hk2lt hh32 ⊢; omega
  · show kid2 v < x.h
    exact hk2lt
  · intro s2 D' dw' ws' hpost
    obtain ⟨hpre', hdict', hwl', hinv', hcl⟩ := hpost
    simp only [UCells, ArmFr]
    rw [← h15s]
    xrun hk
    xcut (.mark v D' dw' ws')
    · refine ⟨hfr _ rfl rfl rfl rfl rfl rfl, hent, hv, hr12, ⟨hpre', hdict', hwl', hinv'⟩, ?_⟩
      rw [UsedSpec.step hU hv hkd hlp, stepU_compound hcp, hkids, uAll_single]
      exact hcl
    · exact hmem3 D' dw' ws' m (by simp only [UCells, ArmFr]; rw [← h15s]; xsep hm)
  · intro ra' a' s' hg ha hm'
    exact Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg h143 h153 hkept, ha⟩,
      armAnyFr hm'⟩))

set_option maxHeartbeats 1000000 in
/-- **`lpu_go__w1l`**: the one child at unit `h + 2`. -/
theorem r_w1l {k : Nat} (hk : XInfixAt codeL k) (x : UArgs)
    (hb : (lpuQ fun y _ => y.h < x.h).Meets 0 (Kraken.Labels.label! "lpu_go")) (R : SepProp) (ra : Int64)
    (t : MachineData) (v : Node) :
    (ucuts x R ra t).Region (lpuC.Outcome 0 x R ra t) (.w1l v) := by
  have hk : XInfixAt codeLArms k := hk
  xenter hk
  obtain ⟨⟨hrs, hbx3, h143, h153, hbp, hdf, hkept⟩, hent, hv, hlp, harm, hr12, hr13⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, hdi, hwf, har, ⟨v', hv', hkd'⟩, hU, hinv, hdict, hwl, hlo, hRb⟩,
    ⟨hrB, hrL, hwR, hwT, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have hvv : v' = v := Option.some.inj (hv'.symm.trans hv)
  have hkd : LpKind v := by rw [← hvv]; exact hkd'
  obtain ⟨hcp, hk1, hkids⟩ := harm
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h143]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [h153]; exact h15
  have hbxs : s.regs.rbx.toBitVec = x.R := by rw [hbx3]; exact hbx
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hrs]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hrs]; bv_omega
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hrs]; bv_omega
  have e2 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; bv_omega
  have e3 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := hrs.symm
  have hlive := ConLecheX86.F2.Prove.F9.Lp.rd_live2 hwf har hv
  have hu := ConLecheX86.F2.Prove.F9.Lp.compound_units hcp
  have hw2 : 2 ≤ v.words := by unfold Node.words; split <;> (try split) <;> omega
  have hh : s.regs.rbp.toBitVec.toNat < x.us.length := by rw [hbp]; simp only [Handle] at *; omega
  have hh2 : s.regs.rbp.toBitVec.toNat + 2 < x.us.length := by rw [hbp]; simp only [Handle] at *; omega
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; omega
  have hrB0 := hrB
  simp only [Mem3, UCells]
  rw [e1, e2, e3, e0, ← h15s]
  rw [← h15s] at hrB
  have hneed : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have harea : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hsa.below (n := 32) (by omega)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hrs]; bv_omega] at this
    exact this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hmem3 : ∀ (D : List Handle) (dw : List (BitVec 32)) (ws : List (BitVec 64)) m,
      m ⊨ UCells x D dw ws s.regs.rsp.toBitVec ∗ ArmFr R ra t s → m ⊨ Mem3 x R ra t D dw ws := by
    intro D dw ws m hm
    simp only [Mem3, UCells, ArmFr] at hm ⊢
    rw [e1, e2, e3, e0]
    xsep hm
  have hfr : ∀ s2 : MachineData, s2.regs.rsp = s.regs.rsp → s2.regs.rbx = s.regs.rbx →
      s2.regs.r14 = s.regs.r14 → s2.regs.r15 = s.regs.r15 → s2.regs.rbp = s.regs.rbp →
      s2.df = false → Fr3 x t s2 := by
    intro s2 h1 h2 h4 h5 h6 h7
    exact ⟨by rw [h1, hrs], h2.trans hbx3, h4.trans h143, h5.trans h153, by rw [h6]; exact hbp, h7, Kept.intro⟩
  xrun hk
  obtain ⟨hkid1r, hkid1lt⟩ := kid1_read hwf.toWF har hv hcp hk1
  have hkid1v := kid1_kind hwf.toWF hv hk1
  rw [hbp, hkid1r]
  refine wpS_callU (y := { x with h := kid1 v }) (F := ArmFr R ra t s)
    (by xtgt) hb ?_ ?_ ?_ hrB0 hrL hwR hwT hneed harea hal0 hdf ?_ ?_
  · simp only [UCells, ArmFr]
    rw [← h15s]
    xent
  · refine ⟨?_, ?_, ?_, ?_, hwf, har, hkid1v, hU, hinv, hdict, hwl, hlo, hRb⟩
    · simpa [callEntry, afterCall, Reg64s.get64, Reg64s.set64] using h14s
    · simpa [callEntry, afterCall, Reg64s.get64, Reg64s.set64] using h15s
    · simpa [callEntry, afterCall, Reg64s.get64, Reg64s.set64] using hbxs
    · show (BitVec.setWidth 64 (BitVec.ofNat 32 (kid1 v))).toNat = kid1 v
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      simp only [Handle] at hkid1lt hh32 ⊢; omega
  · show kid1 v < x.h
    exact hkid1lt
  · intro s2 D' dw' ws' hpost
    obtain ⟨hpre', hdict', hwl', hinv', hcl'⟩ := hpost
    simp only [UCells, ArmFr]
    rw [← h15s]
    xrun hk
    xcut (.mark v D' dw' ws')
    · refine ⟨hfr _ rfl rfl rfl rfl rfl rfl, hent, hv, hr12, ⟨hpre', hdict', hwl', hinv'⟩, ?_⟩
      rw [UsedSpec.step hU hv hkd hlp, stepU_compound hcp, hkids, uAll_single]
      exact hcl'
    · exact hmem3 D' dw' ws' m (by simp only [UCells, ArmFr]; rw [← h15s]; xsep hm)
  · intro ra' a' s' hg ha hm'
    exact Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg h143 h153 hkept, ha⟩,
      armAnyFr hm'⟩))

set_option maxHeartbeats 1000000 in
/-- **`lpu_go__two`**: the children at units `h + 2`, `h + 3`. -/
theorem r_two {k : Nat} (hk : XInfixAt codeL k) (x : UArgs)
    (hb : (lpuQ fun y _ => y.h < x.h).Meets 0 (Kraken.Labels.label! "lpu_go")) (R : SepProp) (ra : Int64)
    (t : MachineData) (v : Node) :
    (ucuts x R ra t).Region (lpuC.Outcome 0 x R ra t) (.two v) := by
  have hk : XInfixAt codeLArms k := hk
  xenter hk
  obtain ⟨⟨hrs, hbx3, h143, h153, hbp, hdf, hkept⟩, hent, hv, hlp, harm, hr12, hr13⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, hdi, hwf, har, ⟨v', hv', hkd'⟩, hU, hinv, hdict, hwl, hlo, hRb⟩,
    ⟨hrB, hrL, hwR, hwT, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have hvv : v' = v := Option.some.inj (hv'.symm.trans hv)
  have hkd : LpKind v := by rw [← hvv]; exact hkd'
  obtain ⟨hcp, hk1, hk2, hkids⟩ := harm
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h143]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [h153]; exact h15
  have hbxs : s.regs.rbx.toBitVec = x.R := by rw [hbx3]; exact hbx
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hrs]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hrs]; bv_omega
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hrs]; bv_omega
  have e2 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; bv_omega
  have e3 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := hrs.symm
  have hlive := ConLecheX86.F2.Prove.F9.Lp.rd_live2 hwf har hv
  have hu := ConLecheX86.F2.Prove.F9.Lp.compound_units hcp
  have hw2 : 2 ≤ v.words := by unfold Node.words; split <;> (try split) <;> omega
  have hh : s.regs.rbp.toBitVec.toNat < x.us.length := by rw [hbp]; simp only [Handle] at *; omega
  have hh2 : s.regs.rbp.toBitVec.toNat + 2 < x.us.length := by rw [hbp]; simp only [Handle] at *; omega
  have hh3 : s.regs.rbp.toBitVec.toNat + 3 < x.us.length := by rw [hbp]; simp only [Handle] at *; omega
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; omega
  have hrB0 := hrB
  simp only [Mem3, UCells]
  rw [e1, e2, e3, e0, ← h15s]
  rw [← h15s] at hrB
  have hneed : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have harea : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hsa.below (n := 32) (by omega)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hrs]; bv_omega] at this
    exact this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hmem3 : ∀ (D : List Handle) (dw : List (BitVec 32)) (ws : List (BitVec 64)) m,
      m ⊨ UCells x D dw ws s.regs.rsp.toBitVec ∗ ArmFr R ra t s → m ⊨ Mem3 x R ra t D dw ws := by
    intro D dw ws m hm
    simp only [Mem3, UCells, ArmFr] at hm ⊢
    rw [e1, e2, e3, e0]
    xsep hm
  have hfr : ∀ s2 : MachineData, s2.regs.rsp = s.regs.rsp → s2.regs.rbx = s.regs.rbx →
      s2.regs.r14 = s.regs.r14 → s2.regs.r15 = s.regs.r15 → s2.regs.rbp = s.regs.rbp →
      s2.df = false → Fr3 x t s2 := by
    intro s2 h1 h2 h4 h5 h6 h7
    exact ⟨by rw [h1, hrs], h2.trans hbx3, h4.trans h143, h5.trans h153, by rw [h6]; exact hbp, h7, Kept.intro⟩
  xrun hk
  obtain ⟨hkid1r, hkid1lt⟩ := kid1_read hwf.toWF har hv hcp hk1
  have hkid1v := kid1_kind hwf.toWF hv hk1
  rw [hbp, hkid1r]
  refine wpS_callU (y := { x with h := kid1 v }) (F := ArmFr R ra t s)
    (by xtgt) hb ?_ ?_ ?_ hrB0 hrL hwR hwT hneed harea hal0 hdf ?_ ?_
  · simp only [UCells, ArmFr]
    rw [← h15s]
    xent
  · refine ⟨?_, ?_, ?_, ?_, hwf, har, hkid1v, hU, hinv, hdict, hwl, hlo, hRb⟩
    · simpa [callEntry, afterCall, Reg64s.get64, Reg64s.set64] using h14s
    · simpa [callEntry, afterCall, Reg64s.get64, Reg64s.set64] using h15s
    · simpa [callEntry, afterCall, Reg64s.get64, Reg64s.set64] using hbxs
    · show (BitVec.setWidth 64 (BitVec.ofNat 32 (kid1 v))).toNat = kid1 v
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      simp only [Handle] at hkid1lt hh32 ⊢; omega
  · show kid1 v < x.h
    exact hkid1lt
  · intro s2 D' dw' ws' hpost
    obtain ⟨hpre', hdict', hwl', hinv', hcl'⟩ := hpost
    simp only [UCells, ArmFr]
    rw [← h15s]
    xrun hk
    obtain ⟨hkid2r, hkid2lt⟩ := kid2_read hwf.toWF har hv hcp hk2
    have hkid2v := kid2_kind hwf.toWF hv hk2
    rw [hbp, hkid2r]
    refine wpS_callU (y := { x with h := kid2 v, D := D', dw := dw', ws := ws' }) (F := ArmFr R ra t s)
      (by xtgt) hb ?_ ?_ ?_ hrB0 hrL hwR hwT hneed harea hal0 rfl ?_ ?_
    · simp only [UCells, ArmFr]
      rw [← h15s]
      xent
    · refine ⟨?_, ?_, ?_, ?_, hwf, har, hkid2v, hU, hinv', hdict', hwl', hlo, hRb⟩
      · simpa [callEntry, afterCall, Reg64s.get64, Reg64s.set64] using h14s
      · simpa [callEntry, afterCall, Reg64s.get64, Reg64s.set64] using h15s
      · simpa [callEntry, afterCall, Reg64s.get64, Reg64s.set64] using hbxs
      · show (BitVec.setWidth 64 (BitVec.ofNat 32 (kid2 v))).toNat = kid2 v
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        simp only [Handle] at hkid2lt hh32 ⊢; omega
    · show kid2 v < x.h
      exact hkid2lt
    · intro s3 D'' dw'' ws'' hpost
      obtain ⟨hpre'', hdict'', hwl'', hinv'', hcl''⟩ := hpost
      simp only [UCells, ArmFr]
      rw [← h15s]
      xrun hk
      xcut (.mark v D'' dw'' ws'')
      · refine ⟨hfr _ rfl rfl rfl rfl rfl rfl, hent, hv, hr12, ⟨hpre'.trans hpre'', hdict'', hwl'', hinv''⟩, ?_⟩
        rw [UsedSpec.step hU hv hkd hlp, stepU_compound hcp, hkids, uAll, uAll_single]
        exact Claim.cat (hcl'.prefix hpre'' hinv''.nodup) hcl''
      · exact hmem3 D'' dw'' ws'' m (by simp only [UCells, ArmFr]; rw [← h15s]; xsep hm)
    · intro ra' a' s' hg ha hm'
      exact Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg h143 h153 hkept, ha⟩,
        armAnyFr hm'⟩))
  · intro ra' a' s' hg ha hm'
    exact Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg h143 h153 hkept, ha⟩,
      armAnyFr hm'⟩))

set_option maxHeartbeats 1000000 in
/-- **`lpu_go__let`**: the children at units `h + 2`, `h + 3`, `h + 6`. -/
theorem r_lett {k : Nat} (hk : XInfixAt codeL k) (x : UArgs)
    (hb : (lpuQ fun y _ => y.h < x.h).Meets 0 (Kraken.Labels.label! "lpu_go")) (R : SepProp) (ra : Int64)
    (t : MachineData) (v : Node) :
    (ucuts x R ra t).Region (lpuC.Outcome 0 x R ra t) (.lett v) := by
  have hk : XInfixAt codeLArms k := hk
  xenter hk
  obtain ⟨⟨hrs, hbx3, h143, h153, hbp, hdf, hkept⟩, hent, hv, hlp, harm, hr12, hr13⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, hdi, hwf, har, ⟨v', hv', hkd'⟩, hU, hinv, hdict, hwl, hlo, hRb⟩,
    ⟨hrB, hrL, hwR, hwT, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have hvv : v' = v := Option.some.inj (hv'.symm.trans hv)
  have hkd : LpKind v := by rw [← hvv]; exact hkd'
  obtain ⟨hcp, hk1, hk2, hlet, hkids⟩ := harm
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h143]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [h153]; exact h15
  have hbxs : s.regs.rbx.toBitVec = x.R := by rw [hbx3]; exact hbx
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hrs]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hrs]; bv_omega
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hrs]; bv_omega
  have e2 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; bv_omega
  have e3 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := hrs.symm
  have hlive := ConLecheX86.F2.Prove.F9.Lp.rd_live2 hwf har hv
  have hu := ConLecheX86.F2.Prove.F9.Lp.compound_units hcp
  have hw2 : 2 ≤ v.words := by unfold Node.words; split <;> (try split) <;> omega
  have hh : s.regs.rbp.toBitVec.toNat < x.us.length := by rw [hbp]; simp only [Handle] at *; omega
  have hh2 : s.regs.rbp.toBitVec.toNat + 2 < x.us.length := by rw [hbp]; simp only [Handle] at *; omega
  have hh3 : s.regs.rbp.toBitVec.toNat + 3 < x.us.length := by rw [hbp]; simp only [Handle] at *; omega
  have hw4 : 4 ≤ v.words := let_words4 hlet
  have hh6 : s.regs.rbp.toBitVec.toNat + 6 < x.us.length := by rw [hbp]; simp only [Handle] at *; omega
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; omega
  have hrB0 := hrB
  simp only [Mem3, UCells]
  rw [e1, e2, e3, e0, ← h15s]
  rw [← h15s] at hrB
  have hneed : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have harea : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := hsa.below (n := 32) (by omega)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hrs]; bv_omega] at this
    exact this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hmem3 : ∀ (D : List Handle) (dw : List (BitVec 32)) (ws : List (BitVec 64)) m,
      m ⊨ UCells x D dw ws s.regs.rsp.toBitVec ∗ ArmFr R ra t s → m ⊨ Mem3 x R ra t D dw ws := by
    intro D dw ws m hm
    simp only [Mem3, UCells, ArmFr] at hm ⊢
    rw [e1, e2, e3, e0]
    xsep hm
  have hfr : ∀ s2 : MachineData, s2.regs.rsp = s.regs.rsp → s2.regs.rbx = s.regs.rbx →
      s2.regs.r14 = s.regs.r14 → s2.regs.r15 = s.regs.r15 → s2.regs.rbp = s.regs.rbp →
      s2.df = false → Fr3 x t s2 := by
    intro s2 h1 h2 h4 h5 h6 h7
    exact ⟨by rw [h1, hrs], h2.trans hbx3, h4.trans h143, h5.trans h153, by rw [h6]; exact hbp, h7, Kept.intro⟩
  xrun hk
  obtain ⟨hkid1r, hkid1lt⟩ := kid1_read hwf.toWF har hv hcp hk1
  have hkid1v := kid1_kind hwf.toWF hv hk1
  rw [hbp, hkid1r]
  refine wpS_callU (y := { x with h := kid1 v }) (F := ArmFr R ra t s)
    (by xtgt) hb ?_ ?_ ?_ hrB0 hrL hwR hwT hneed harea hal0 hdf ?_ ?_
  · simp only [UCells, ArmFr]
    rw [← h15s]
    xent
  · refine ⟨?_, ?_, ?_, ?_, hwf, har, hkid1v, hU, hinv, hdict, hwl, hlo, hRb⟩
    · simpa [callEntry, afterCall, Reg64s.get64, Reg64s.set64] using h14s
    · simpa [callEntry, afterCall, Reg64s.get64, Reg64s.set64] using h15s
    · simpa [callEntry, afterCall, Reg64s.get64, Reg64s.set64] using hbxs
    · show (BitVec.setWidth 64 (BitVec.ofNat 32 (kid1 v))).toNat = kid1 v
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      simp only [Handle] at hkid1lt hh32 ⊢; omega
  · show kid1 v < x.h
    exact hkid1lt
  · intro s2 D' dw' ws' hpost
    obtain ⟨hpre', hdict', hwl', hinv', hcl'⟩ := hpost
    simp only [UCells, ArmFr]
    rw [← h15s]
    xrun hk
    obtain ⟨hkid2r, hkid2lt⟩ := kid2_read hwf.toWF har hv hcp hk2
    have hkid2v := kid2_kind hwf.toWF hv hk2
    rw [hbp, hkid2r]
    refine wpS_callU (y := { x with h := kid2 v, D := D', dw := dw', ws := ws' }) (F := ArmFr R ra t s)
      (by xtgt) hb ?_ ?_ ?_ hrB0 hrL hwR hwT hneed harea hal0 rfl ?_ ?_
    · simp only [UCells, ArmFr]
      rw [← h15s]
      xent
    · refine ⟨?_, ?_, ?_, ?_, hwf, har, hkid2v, hU, hinv', hdict', hwl', hlo, hRb⟩
      · simpa [callEntry, afterCall, Reg64s.get64, Reg64s.set64] using h14s
      · simpa [callEntry, afterCall, Reg64s.get64, Reg64s.set64] using h15s
      · simpa [callEntry, afterCall, Reg64s.get64, Reg64s.set64] using hbxs
      · show (BitVec.setWidth 64 (BitVec.ofNat 32 (kid2 v))).toNat = kid2 v
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        simp only [Handle] at hkid2lt hh32 ⊢; omega
    · show kid2 v < x.h
      exact hkid2lt
    · intro s3 D'' dw'' ws'' hpost
      obtain ⟨hpre'', hdict'', hwl'', hinv'', hcl''⟩ := hpost
      simp only [UCells, ArmFr]
      rw [← h15s]
      xrun hk
      obtain ⟨hkid3r, hkid3lt⟩ := kid3_read hwf.toWF har hv hlet
      have hkid3v := kid3_kind hwf.toWF hv hlet
      rw [hbp, hkid3r]
      refine wpS_callU (y := { x with h := kid3 v, D := D'', dw := dw'', ws := ws'' }) (F := ArmFr R ra t s)
        (by xtgt) hb ?_ ?_ ?_ hrB0 hrL hwR hwT hneed harea hal0 rfl ?_ ?_
      · simp only [UCells, ArmFr]
        rw [← h15s]
        xent
      · refine ⟨?_, ?_, ?_, ?_, hwf, har, hkid3v, hU, hinv'', hdict'', hwl'', hlo, hRb⟩
        · simpa [callEntry, afterCall, Reg64s.get64, Reg64s.set64] using h14s
        · simpa [callEntry, afterCall, Reg64s.get64, Reg64s.set64] using h15s
        · simpa [callEntry, afterCall, Reg64s.get64, Reg64s.set64] using hbxs
        · show (BitVec.setWidth 64 (BitVec.ofNat 32 (kid3 v))).toNat = kid3 v
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          simp only [Handle] at hkid3lt hh32 ⊢; omega
      · show kid3 v < x.h
        exact hkid3lt
      · intro s4 D''' dw''' ws''' hpost
        obtain ⟨hpre''', hdict''', hwl''', hinv''', hcl'''⟩ := hpost
        simp only [UCells, ArmFr]
        rw [← h15s]
        xrun hk
        xcut (.mark v D''' dw''' ws''')
        · refine ⟨hfr _ rfl rfl rfl rfl rfl rfl, hent, hv, hr12,
            ⟨(hpre'.trans hpre'').trans hpre''', hdict''', hwl''', hinv'''⟩, ?_⟩
          rw [UsedSpec.step hU hv hkd hlp, stepU_compound hcp, hkids, uAll, uAll, uAll_single, ← cat2_assoc]
          exact Claim.cat (Claim.cat ((hcl'.prefix hpre'' hinv''.nodup).prefix hpre''' hinv'''.nodup)
            (hcl''.prefix hpre''' hinv'''.nodup)) hcl'''
        · exact hmem3 D''' dw''' ws''' m (by simp only [UCells, ArmFr]; rw [← h15s]; xsep hm)
      · intro ra' a' s' hg ha hm'
        exact Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg h143 h153 hkept, ha⟩,
          armAnyFr hm'⟩))
    · intro ra' a' s' hg ha hm'
      exact Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg h143 h153 hkept, ha⟩,
        armAnyFr hm'⟩))
  · intro ra' a' s' hg ha hm'
    exact Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg h143 h153 hkept, ha⟩,
      armAnyFr hm'⟩))

end ConLecheX86.Hand.Prove.Lpu
