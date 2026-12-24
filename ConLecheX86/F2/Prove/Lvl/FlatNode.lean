import ConLecheX86.F2.Prove.Lvl.FlatNum

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Flat
open ConLecheX86.Prove.Lvl.Zeroness (tagNe)
open ConLecheX86.F2.Prove.Lvl.Zeroness (lnode kids_units)

namespace ConLecheX86.F2.Prove.Lvl.Flat

variable [XHost]

section
variable {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (hE : Env x t)
include hk hE

set_option maxHeartbeats 1000000 in
theorem r_out (o : G) : (cuts x R ra t).Region (flatC.Outcome 0 x R ra t) (.out o) := by
  xenter hk
  obtain ⟨hsp, h15, h14, hdf, hkept, hax, hT, hA, hB, hw⟩ := hpre
  have hF := hE.fp_toNat
  have hW := hE.wr
  have e : t.regs.rsp.toBitVec = fp t + 5224#64 := by unfold fp; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [Mem]
  rw [← hsp] at hF hW ⊢
  xrun hk
  xend
  refine Or.inl ⟨rfl, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, h14, h15⟩, sysv_ret_mem (by decide) ?_⟩, hkept, hax⟩
  · rw [e, ← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · rw [memRegion_zero, emp_sepConj]
    have hb := mem_back (R := R) (ra := ra) hE hT hA hB hw
    refine Satisfies.mono (entails_trans ?_ (entails_trans hb (sepConj_mono_left (pointsTo64_memRegion _ _)))) hm
    simp only [Mem]
    rw [← hsp]
    xent

set_option maxHeartbeats 2000000 in
/-- A zero notes itself. -/
theorem r_zero (o : G) (S : List (Level × Nat))  (n : Nat) : (cuts x R ra t).Region (flatC.Outcome 0 x R ra t) (.node o S .zero n) := by
  xenter hk
  obtain ⟨hG, hcN, hdh, hsi, hno, hrun⟩ := hpre
  have hwf := hE.wf
  have har := hE.ar
  have hW := hE.wr
  have hrB := hE.rd
  have hB : x.B = s.regs.r15.toBitVec := by rw [hG.r15]; exact hE.r15.symm
  have hcap := hwf.cap_le
  have hlenc := har.len
  have hsp := hG.sp
  have hbp := hG.rbp
  have hroom := hG.room
  rw [← hsp] at hW
  simp only [Mem]
  rw [← hsp]
  rw [hB] at hrB ⊢
  have hv := decodeL_inv hdh
  obtain ⟨hlen, htag, hfo⟩ := lnode hwf har hv
  have hj : s.regs.rdi.toBitVec.toNat < x.us.length := by lia
  have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = BitVec.ofNat 32 16 := tagXu htag
  have n18 := tagNe hX 18; have n20 := tagNe hX 20; have n17 := tagNe hX 17
  xrun hk
  xcut (.pop { o with N := (none, n) :: o.N, c := max o.c n } S)
  · refine ⟨{ hG with rbx := max_word hG.rbx hsi hG.cb (by lia), eA := ?_, eB := ?_, cb := Nat.max_le.2 ⟨hG.cb, by lia⟩ }, hcN.note none n, ?_⟩
    · have := hG.eA; revert this; cases o.rt
      · exact fun h => h.zero n
      · exact fun h => h
    · have := hG.eB; revert this; cases o.rt
      · exact fun h => h
      · exact fun h => h.zero n
    · rw [walk] at hrun; exact hrun
  · simp only [Mem]
    rw [← hsp, hB]
    xsep hm
  · show base o + _ < base o + _; lia

set_option maxHeartbeats 2000000 in
/-- A succ: its child, one more. -/
theorem r_succ (o : G) (S : List (Level × Nat)) (l1 : Level) (n : Nat) : (cuts x R ra t).Region (flatC.Outcome 0 x R ra t) (.node o S (.succ l1) n) := by
  xenter hk
  obtain ⟨hG, hcN, hdh, hsi, hno, hrun⟩ := hpre
  have hwf := hE.wf
  have har := hE.ar
  have hW := hE.wr
  have hrB := hE.rd
  have hB : x.B = s.regs.r15.toBitVec := by rw [hG.r15]; exact hE.r15.symm
  have hcap := hwf.cap_le
  have hlenc := har.len
  have hsp := hG.sp
  have hbp := hG.rbp
  have hroom := hG.room
  rw [← hsp] at hW
  simp only [Mem]
  rw [← hsp]
  rw [hB] at hrB ⊢
  obtain ⟨a, hv, ha, hda⟩ := decodeL_inv hdh
  obtain ⟨hlen, htag, hfo⟩ := lnode hwf har hv
  have hj : s.regs.rdi.toBitVec.toNat < x.us.length := by lia
  have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = BitVec.ofNat 32 17 := tagXu htag
  have n18 := tagNe hX 18; have n20 := tagNe hX 20
  replace hfo : u64At x.us (s.regs.rdi.toBitVec.toNat + 2) = pack a 0 := hfo
  obtain ⟨hka, -⟩ := kids_units hfo (Nat.lt_trans ha (by lia)) (by decide)
  xrun hk
  · obtain ⟨n', hn'⟩ := step_some hbp (by lia) ‹(BitVec.setWidth 32 s.regs.rbp.toBitVec).ult 1#32 = false›
    xcut (.node { o with n := n' } S l1 (n + 1))
    · have hof : ∀ q ∈ S, q.2 + n' ≤ 600 := fun q hq => by have := hG.offs q hq; lia
      refine ⟨{ hG with rbp := step_word hbp (by lia) hn', room := by show n' + _ ≤ 600; lia, offs := hof }, hcN, ?_, succ_word hsi (by lia), by show n + 1 + n' ≤ 600; lia, ?_⟩
      · show x.st.decodeL (BitVec.setWidth 64 _).toNat = some l1
        rw [hka]; exact hda
      · rw [hn', walk] at hrun; exact hrun
    · simp only [Mem]
      rw [← hsp, hB]
      xsep hm
    · show base o + 100 * (4 * n' + 2 * S.length + 1) < base o + 100 * (4 * o.n + 2 * S.length + 1); lia
  · have hn0 := step_none hbp (by lia) ‹(BitVec.setWidth 32 s.regs.rbp.toBitVec).ult 1#32 = true›
    xcut (.out o)
    · exact ⟨hsp, hG.r15, hG.r14, hG.df, hG.kept, code_none hrun (by rw [hn0, walk]), hG.tab.len, hG.eA.len, hG.eB.len, hG.wsl⟩
    · simp only [Mem]
      rw [← hsp, hB]
      xsep hm
    · show 1 < base o + _; unfold base; split <;> lia

set_option maxHeartbeats 2000000 in
/-- An imax stops the walk. -/
theorem r_imax (o : G) (S : List (Level × Nat)) (l1 l2 : Level) (n : Nat) : (cuts x R ra t).Region (flatC.Outcome 0 x R ra t) (.node o S (.imax l1 l2) n) := by
  xenter hk
  obtain ⟨hG, hcN, hdh, hsi, hno, hrun⟩ := hpre
  have hwf := hE.wf
  have har := hE.ar
  have hW := hE.wr
  have hrB := hE.rd
  have hB : x.B = s.regs.r15.toBitVec := by rw [hG.r15]; exact hE.r15.symm
  have hcap := hwf.cap_le
  have hlenc := har.len
  have hsp := hG.sp
  have hbp := hG.rbp
  have hroom := hG.room
  rw [← hsp] at hW
  simp only [Mem]
  rw [← hsp]
  rw [hB] at hrB ⊢
  obtain ⟨a, b, hv, ha, hb, hda, hdb⟩ := decodeL_inv hdh
  obtain ⟨hlen, htag, hfo⟩ := lnode hwf har hv
  have hj : s.regs.rdi.toBitVec.toNat < x.us.length := by lia
  have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = BitVec.ofNat 32 19 := tagXu htag
  have n18 := tagNe hX 18; have n20 := tagNe hX 20; have n17 := tagNe hX 17; have n16 := tagNe hX 16
  xrun hk
  xcut (.out o)
  · exact ⟨hsp, hG.r15, hG.r14, hG.df, hG.kept, code_none hrun (by rw [walk]), hG.tab.len, hG.eA.len, hG.eB.len, hG.wsl⟩
  · simp only [Mem]
    rw [← hsp, hB]
    xsep hm
  · show 1 < base o + _; unfold base; split <;> lia

set_option maxHeartbeats 2000000 in
/-- A parameter: to the look-up, if its offset is at most 7. -/
theorem r_param (o : G) (S : List (Level × Nat)) (q : Name) (n : Nat) : (cuts x R ra t).Region (flatC.Outcome 0 x R ra t) (.node o S (.param q) n) := by
  xenter hk
  obtain ⟨hG, hcN, hdh, hsi, hno, hrun⟩ := hpre
  have hwf := hE.wf
  have har := hE.ar
  have hW := hE.wr
  have hrB := hE.rd
  have hB : x.B = s.regs.r15.toBitVec := by rw [hG.r15]; exact hE.r15.symm
  have hcap := hwf.cap_le
  have hlenc := har.len
  have hsp := hG.sp
  have hbp := hG.rbp
  have hroom := hG.room
  rw [← hsp] at hW
  simp only [Mem]
  rw [← hsp]
  rw [hB] at hrB ⊢
  obtain ⟨qa, hv, -, hdq⟩ := decodeL_inv hdh
  obtain ⟨hlen, htag, hfo⟩ := lnode hwf har hv
  have hj : s.regs.rdi.toBitVec.toNat < x.us.length := by lia
  have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = BitVec.ofNat 32 20 := tagXu htag
  have n18 := tagNe hX 18
  have hr10 := hG.r10
  have h32 := low32 hsi (by lia)
  xrun hk
  · have hn7 := off_le (n := n) h32 ‹(7#32).ult (BitVec.setWidth 32 s.regs.rsi.toBitVec) = false›
    xcut (.probe { o with c := max o.c n } S q n 0)
    · refine ⟨{ hG with rbx := max_word hG.rbx hsi hG.cb (by lia), cb := Nat.max_le.2 ⟨hG.cb, by lia⟩ }, hcN.note (some q) n, hdh, hsi, hn7, ?_, by decide, fun j hj => absurd hj (Nat.not_lt_zero _), hrun⟩
      show ((s.regs.rdi.toBitVec * s.regs.r10.toBitVec) >>> 58).toNat = _
      rw [hr10]; exact first_place _
    · simp only [Mem]
      rw [← hsp, hB]
      xsep hm
    · show base o + 100 * (4 * o.n + 2 * S.length) + 1 + 64 < base o + 100 * (4 * o.n + 2 * S.length + 1); lia
  · have hn7 := off_gt (n := n) h32 ‹(7#32).ult (BitVec.setWidth 32 s.regs.rsi.toBitVec) = true›
    xcut (.out o)
    · exact ⟨hsp, hG.r15, hG.r14, hG.df, hG.kept, code_none hrun (by rw [walk, ite_eq_left hn7]), hG.tab.len, hG.eA.len, hG.eB.len, hG.wsl⟩
    · simp only [Mem]
      rw [← hsp, hB]
      xsep hm
    · show 1 < base o + _; unfold base; split <;> lia

end

end ConLecheX86.F2.Prove.Lvl.Flat
