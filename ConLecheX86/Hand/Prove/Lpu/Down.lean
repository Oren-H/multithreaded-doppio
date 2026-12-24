import ConLecheX86.Hand.Prove.Lpu.Arms

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Lp
open ConLecheX86.Prove.F9.Lp (LpKind kid1 kid2 kid3 K1 K2 isLet kid1_kind kid2_kind kid3_kind)
open ConLecheX86.F2.Prove.F9.Lp (Compound kid1_read kid2_read kid3_read)

namespace ConLecheX86.Hand.Prove.Lpu

open ConLecheX86.Hand.Prove.Lpu.Code

variable [XHost]

set_option maxHeartbeats 1000000 in
/-- **`lpu_go__down`**: the one child at unit `h + 3`, the handle alone pushed. -/
theorem r_down {k : Nat} (hk : XInfixAt codeL k) (x : UArgs)
    (hb : (lpuQ fun y _ => y.h < x.h).Meets 0 (Kraken.Labels.label! "lpu_go")) (R : SepProp) (ra : Int64)
    (t : MachineData) (v : Node) :
    (ucuts x R ra t).Region (lpuC.Outcome 0 x R ra t) (.down v) := by
  have hk : XInfixAt codeLArms k := hk
  xenter hk
  obtain ⟨⟨hrs, hsaved, hdf, hkept, hdiT⟩, hent, hv, hlp, harm⟩ := hpre
  obtain ⟨hbx3, hbpT, h12T, h13T, h143, h153⟩ := id hsaved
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
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hrs]
  rw [e0] at hrsp hlim hal16 hsa
  have hsN : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hneed : x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat := by lia
  have harea : StackArea x.lo (s.regs.rsp.toBitVec - 8#64 - 8#64) := by
    have := hsa.below (n := 16) (by lia)
    rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  have hal0 : (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0 := by lia
  have hW8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := (StackArea.guard (slack := 24) hsa (by lia)).2.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hsplit : memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by lia), hsN]
  have hbp : s.regs.rdi.toBitVec.toNat = x.h := by rw [hdiT]; exact hdi
  have hlive := ConLecheX86.F2.Prove.F9.Lp.rd_live2 hwf har hv
  have hu := ConLecheX86.F2.Prove.F9.Lp.compound_units hcp
  have hw2 : 2 ≤ v.words := by unfold Node.words; split <;> (try split) <;> lia
  have hh3 : s.regs.rdi.toBitVec.toNat + 3 < x.us.length := by rw [hbp]; simp only [Handle] at *; lia
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; lia
  have hrB0 := hrB
  simp only [Mem0, UCells]
  rw [memRegion_zero, e0, ← h15s, hsplit]
  rw [← h15s] at hrB
  xrun hk
  obtain ⟨hk2r, hk2lt⟩ := kid2_read hwf.toWF har hv hcp hk2
  have hkv := kid2_kind hwf.toWF hv hk2
  rw [hbp, hk2r]
  refine wpS_callU (y := { x with h := kid2 v })
    (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdi.toBitVec) ∗ R)
    (by xtgt) hb ?_ ?_ ?_ hrB0 hrL hwR hwT hneed harea hal0 hdf ?_ ?_
  · simp only [UCells]
    rw [← h15s]
    xent
  · refine ⟨?_, ?_, ?_, ?_, hwf, har, hkv, hU, hinv, hdict, hwl, hlo, hRb⟩
    · simpa [callEntry, Reg64s.get64, Reg64s.set64] using h14s
    · simpa [callEntry, Reg64s.get64, Reg64s.set64] using h15s
    · simpa [callEntry, Reg64s.get64, Reg64s.set64] using hbxs
    · show (BitVec.setWidth 64 (BitVec.ofNat 32 (kid2 v))).toNat = kid2 v
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      simp only [Handle] at hk2lt hh32 ⊢; lia
  · show kid2 v < x.h
    exact hk2lt
  · intro s2 D' dw' ws' hpost
    obtain ⟨hpre', hdict', hwl', hinv', hcl⟩ := hpost
    xrun hk
    xcut (.put v D' dw' ws')
    · refine ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [e0], ⟨hbx3, hbpT, h12T, h13T, h143, h153⟩, rfl, Kept.intro⟩, hent, hv, ⟨hpre', hdict', hwl', hinv'⟩, ?_⟩
      rw [UsedSpec.step hU hv hkd hlp, stepU_compound hcp, hkids, uAll_single]
      exact hcl
    · simp only [Mem1, UCells] at hm ⊢
      rw [e0, ← hdiT]
      xsep hm
  · intro ra' a' s' hg ha hm'
    exact Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg h143 h153 hkept, ha⟩,
      armAny (armAny hm')⟩))

def LetFr (R : SepProp) (ra : Int64) (r h m : BitVec 64) : SepProp :=
  (r ↦₆₄ ra.toBitVec) ∗ ((r - 8#64) ↦₆₄ h) ∗ ((r - 16#64) ↦₆₄ m) ∗ memRegion (r - 24#64) 8 ∗ R

omit [XHost] in
theorem letAny {R : SepProp} {ra : Int64} {r h c : BitVec 64} {m : Mem 64} (hm : m ⊨ anyHeap ∗ LetFr R ra r h c) : m ⊨ anyHeap ∗ R := by
  simp only [LetFr] at hm; exact armAny (armAny (armAny (armAny hm)))

set_option maxHeartbeats 2000000 in
/-- **`lpu_go__let`**: the children at units `h + 2`, `h + 3`, `h + 6`. -/
theorem r_lett {k : Nat} (hk : XInfixAt codeL k) (x : UArgs)
    (hb : (lpuQ fun y _ => y.h < x.h).Meets 0 (Kraken.Labels.label! "lpu_go")) (R : SepProp) (ra : Int64)
    (t : MachineData) (v : Node) :
    (ucuts x R ra t).Region (lpuC.Outcome 0 x R ra t) (.lett v) := by
  have hk : XInfixAt codeLArms k := hk
  xenter hk
  obtain ⟨⟨hrs, hsaved, hdf, hkept, hdiT⟩, hent, hv, hlp, harm⟩ := hpre
  obtain ⟨hbx3, hbpT, h12T, h13T, h143, h153⟩ := id hsaved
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
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hrs]
  rw [e0] at hrsp hlim hal16 hsa
  have hsN : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hsN24 : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hneed : x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat := by lia
  have hneed2 : x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat := by lia
  have harea : StackArea x.lo (s.regs.rsp.toBitVec - 8#64 - 8#64) := by
    have := hsa.below (n := 16) (by lia)
    rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  have harea2 : StackArea x.lo (s.regs.rsp.toBitVec - 24#64 - 8#64) := by
    have := hsa.below (n := 32) (by lia)
    rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 24#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    exact this
  have hal0 : (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0 := by lia
  have hal2 : (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0 := by lia
  have hW := (StackArea.guard (slack := 24) hsa (by lia)).2
  have hW8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hW.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hW16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := hW.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hR8 : RdOK (s.regs.rsp.toBitVec - 8#64) 8 := RdOK.of_wr hW8
  have hR16 : RdOK (s.regs.rsp.toBitVec - 16#64) 8 := RdOK.of_wr hW16
  have hsplit : memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by lia), hsN]
  have hsplit2 : memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ memRegion x.lo ((s.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat)) := by
    have hsN16 : (s.regs.rsp.toBitVec - 16#64).toNat = s.regs.rsp.toBitVec.toNat - 16 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    rw [memRegion_split_below (r := s.regs.rsp.toBitVec - 8#64) (n := 8) (by lia), show s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show (s.regs.rsp.toBitVec - 8#64).toNat - 8 = (s.regs.rsp.toBitVec - 16#64).toNat by lia,
      memRegion_split_below (r := s.regs.rsp.toBitVec - 16#64) (n := 8) (by lia), show s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show (s.regs.rsp.toBitVec - 16#64).toNat - 8 = (s.regs.rsp.toBitVec - 24#64).toNat by lia]
  have hbp : s.regs.rdi.toBitVec.toNat = x.h := by rw [hdiT]; exact hdi
  have hlive := ConLecheX86.F2.Prove.F9.Lp.rd_live2 hwf har hv
  have hu := ConLecheX86.F2.Prove.F9.Lp.compound_units hcp
  have hw4 : 4 ≤ v.words := let_words4 hlet
  have hh2 : s.regs.rdi.toBitVec.toNat + 2 < x.us.length := by rw [hbp]; simp only [Handle] at *; lia
  have hh3 : s.regs.rdi.toBitVec.toNat + 3 < x.us.length := by rw [hbp]; simp only [Handle] at *; lia
  have hh6 : s.regs.rdi.toBitVec.toNat + 6 < x.us.length := by rw [hbp]; simp only [Handle] at *; lia
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; lia
  have hrB0 := hrB
  simp only [Mem0, UCells]
  rw [memRegion_zero, e0, ← h15s, hsplit]
  rw [← h15s] at hrB
  xrun hk
  obtain ⟨hkid1r, hkid1lt⟩ := kid1_read hwf.toWF har hv hcp hk1
  have hkid1v := kid1_kind hwf.toWF hv hk1
  rw [hbp, hkid1r]
  refine wpS_callU (y := { x with h := kid1 v })
    (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdi.toBitVec) ∗ R)
    (by xtgt) hb ?_ ?_ ?_ hrB0 hrL hwR hwT hneed harea hal0 hdf ?_ ?_
  · simp only [UCells]
    rw [← h15s]
    xent
  · refine ⟨?_, ?_, ?_, ?_, hwf, har, hkid1v, hU, hinv, hdict, hwl, hlo, hRb⟩
    · simpa [callEntry, afterCall, Reg64s.get64, Reg64s.set64] using h14s
    · simpa [callEntry, afterCall, Reg64s.get64, Reg64s.set64] using h15s
    · simpa [callEntry, afterCall, Reg64s.get64, Reg64s.set64] using hbxs
    · show (BitVec.setWidth 64 (BitVec.ofNat 32 (kid1 v))).toNat = kid1 v
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      simp only [Handle] at hkid1lt hh32 ⊢; lia
  · show kid1 v < x.h
    exact hkid1lt
  · intro s2 D' dw' ws' hpost
    obtain ⟨hpre', hdict', hwl', hinv', hcl'⟩ := hpost
    simp only [UCells]
    rw [← h15s, hsplit2]
    xrun hk
    obtain ⟨hkid2r, hkid2lt⟩ := kid2_read hwf.toWF har hv hcp hk2
    have hkid2v := kid2_kind hwf.toWF hv hk2
    rw [hbp, hkid2r]
    refine wpS_callU (y := { x with h := kid2 v, D := D', dw := dw', ws := ws' }) (F := LetFr R ra s.regs.rsp.toBitVec s.regs.rdi.toBitVec s2.regs.rax.toBitVec)
      (by xtgt) hb ?_ ?_ ?_ hrB0 hrL hwR hwT hneed2 harea2 hal2 rfl ?_ ?_
    · simp only [UCells, LetFr]
      rw [← h15s]
      xent
    · refine ⟨?_, ?_, ?_, ?_, hwf, har, hkid2v, hU, hinv', hdict', hwl', hlo, hRb⟩
      · simpa [callEntry, afterCall, Reg64s.get64, Reg64s.set64] using h14s
      · simpa [callEntry, afterCall, Reg64s.get64, Reg64s.set64] using h15s
      · simpa [callEntry, afterCall, Reg64s.get64, Reg64s.set64] using hbxs
      · show (BitVec.setWidth 64 (BitVec.ofNat 32 (kid2 v))).toNat = kid2 v
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        simp only [Handle] at hkid2lt hh32 ⊢; lia
    · show kid2 v < x.h
      exact hkid2lt
    · intro s3 D'' dw'' ws'' hpost
      obtain ⟨hpre'', hdict'', hwl'', hinv'', hcl''⟩ := hpost
      simp only [UCells, LetFr]
      rw [← h15s]
      xrun hk
      obtain ⟨hkid3r, hkid3lt⟩ := kid3_read hwf.toWF har hv hlet
      have hkid3v := kid3_kind hwf.toWF hv hlet
      rw [hbp, hkid3r]
      refine wpS_callU (y := { x with h := kid3 v, D := D'', dw := dw'', ws := ws'' }) (F := LetFr R ra s.regs.rsp.toBitVec s.regs.rdi.toBitVec (s2.regs.rax.toBitVec ||| s3.regs.rax.toBitVec))
        (by xtgt) hb ?_ ?_ ?_ hrB0 hrL hwR hwT hneed2 harea2 hal2 rfl ?_ ?_
      · simp only [UCells, LetFr]
        rw [← h15s]
        xent
      · refine ⟨?_, ?_, ?_, ?_, hwf, har, hkid3v, hU, hinv'', hdict'', hwl'', hlo, hRb⟩
        · simpa [callEntry, afterCall, Reg64s.get64, Reg64s.set64] using h14s
        · simpa [callEntry, afterCall, Reg64s.get64, Reg64s.set64] using h15s
        · simpa [callEntry, afterCall, Reg64s.get64, Reg64s.set64] using hbxs
        · show (BitVec.setWidth 64 (BitVec.ofNat 32 (kid3 v))).toNat = kid3 v
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          simp only [Handle] at hkid3lt hh32 ⊢; lia
      · show kid3 v < x.h
        exact hkid3lt
      · intro s4 D''' dw''' ws''' hpost
        obtain ⟨hpre''', hdict''', hwl''', hinv''', hcl'''⟩ := hpost
        simp only [UCells, LetFr]
        rw [← h15s]
        xrun hk
        xcut (.put v D''' dw''' ws''')
        · refine ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [e0], ⟨hbx3, hbpT, h12T, h13T, h143, h153⟩, rfl, Kept.intro⟩, hent, hv,
            ⟨(hpre'.trans hpre'').trans hpre''', hdict''', hwl''', hinv'''⟩, ?_⟩
          rw [UsedSpec.step hU hv hkd hlp, stepU_compound hcp, hkids, uAll, uAll, uAll_single, ← cat2_assoc]
          have h := Claim.cat (Claim.cat ((hcl'.prefix hpre'' hinv''.nodup).prefix hpre''' hinv'''.nodup)
            (hcl''.prefix hpre''' hinv'''.nodup)) hcl'''
          first
            | exact h
            | (show Claim _ _ (_ ||| _); rw [BitVec.or_comm]; exact h)
        · simp only [Mem1, UCells]
          rw [e0, ← hdiT, hsplit2, ← h15s]
          have hm3 := SepProp.Satisfies.mono (SepProp.sepConj_mono_left (pointsTo64_memRegion (s.regs.rsp.toBitVec - 16#64) (s2.regs.rax.toBitVec ||| s3.regs.rax.toBitVec))) (show m ⊨ ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ (s2.regs.rax.toBitVec ||| s3.regs.rax.toBitVec)) ∗ _ by xsep hm)
          xsep hm3
      · intro ra' a' s' hg ha hm'
        exact Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg h143 h153 hkept, ha⟩, letAny hm'⟩))
    · intro ra' a' s' hg ha hm'
      exact Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg h143 h153 hkept, ha⟩, letAny hm'⟩))
  · intro ra' a' s' hg ha hm'
    exact Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg h143 h153 hkept, ha⟩,
      armAny (armAny hm')⟩))

end ConLecheX86.Hand.Prove.Lpu
