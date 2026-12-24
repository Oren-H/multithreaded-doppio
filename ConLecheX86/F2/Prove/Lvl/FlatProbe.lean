import ConLecheX86.F2.Prove.Lvl.FlatNum

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Flat

namespace ConLecheX86.F2.Prove.Lvl.Flat

variable [XHost]

section
variable {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (hE : Env x t)
include hk hE

set_option maxHeartbeats 4000000 in
/-- The look-up on the first side. -/
theorem r_probe_l (o : G) (hrt : o.rt = false) (S : List (Level × Nat)) (y : Name) (n d : Nat) : (cuts x R ra t).Region (flatC.Outcome 0 x R ra t) (.probe o S y n d) := by
  xenter hk
  obtain ⟨hG, hcN, hdh, hsi, hn8, hcx, hd64, hseek, hrun⟩ := hpre
  have hwf := hE.wf.toWF
  have hW := hE.wr
  have hsp := hG.sp
  have hr8 := hG.r8
  have hdl := hG.tab.seek_lt hseek hd64
  have hi := place_lt s.regs.rdi.toBitVec.toNat d
  have hTl := hG.tab.len
  have eA := hG.eA
  have eB := hG.eB
  rw [hrt] at eA eB
  have hEl := eA.len
  have hr11 : s.regs.r11.toBitVec = s.regs.rsp.toBitVec + BitVec.ofNat 64 264 := by rw [hG.r11, hrt]; rfl
  have hsh := shift_place hcx hi
  have hh32 : s.regs.rdi.toBitVec.toNat < 2 ^ 32 := by
    obtain ⟨ent, hent⟩ := ConLecheX86.Prove.Lvl.Zww.view_of_decodeL hdh
    have := (ConLecheX86.F2.Prove.Lvl.Zeroness.lnode hE.wf hE.ar hent).1
    have := hE.wf.cap_le; have := hE.ar.len; omega
  have hw32 : (BitVec.setWidth 32 s.regs.rdi.toBitVec).toNat = s.regs.rdi.toBitVec.toNat := by rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt hh32
  rw [← hsp] at hW
  obtain ⟨t1, t2⟩ := tab_at (sp := s.regs.rsp.toBitVec) hcx hi
  obtain ⟨e1, e2⟩ := set_at (sp := s.regs.rsp.toBitVec) hsi hn8 hr11 (by decide)
  have w1 : WrOK (s.regs.rsp.toBitVec + s.regs.rcx.toBitVec * 4#64 + 8#64) 4 := hW.within (by rw [t2]; omega)
  have w2 : WrOK (s.regs.r11.toBitVec + s.regs.rsi.toBitVec * 8#64) 8 := hW.within (by rw [e2]; omega)
  have r1 := RdOK.of_wr w1
  have r2 := RdOK.of_wr w2
  have hiT : place s.regs.rdi.toBitVec.toNat d < o.T.length := by omega
  have hnE : n < o.A.length := by omega
  simp only [Mem]
  rw [← hsp]
  rw [cell32 hiT t1, cell64 (a := s.regs.rsp.toBitVec + 264#64) hnE e1]
  have K := fun (_ : Unit) => And.intro t1 (And.intro e1 (And.intro hcx (And.intro hsi hsh)))
  clear t1 t2 e1 e2 hr11 hcx hsi hsh
  xrun hk
  ·
    obtain ⟨t1, e1, hcx, hsi, hsh⟩ := K ()
    have h1 := ‹(s.regs.r8.toBitVec &&& 1#64 <<< ((BitVec.extractLsb' 0 8 s.regs.rcx.toBitVec).toNat &&& 63) == 0#64) = false›
    have h2 := ‹(o.T.getD (place s.regs.rdi.toBitVec.toNat d) 0#32 == BitVec.setWidth 32 s.regs.rdi.toBitVec) = false›
    rw [hsh, hr8] at h1
    have hbit : o.g.getLsbD (place s.regs.rdi.toBitVec.toNat d) = true := by
      cases hb : o.g.getLsbD (place s.regs.rdi.toBitVec.toNat d)
      · rw [(bit_zero hi).2 hb] at h1; simp at h1
      · rfl
    have hseek' : Seek o.T o.g s.regs.rdi.toBitVec.toNat (d + 1) := fun j hj => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact hseek j hj
      · exact ⟨hbit, fun e => by rw [BitVec.eq_of_toNat_eq (e.trans hw32.symm)] at h2; simp at h2⟩
    xcut (.probe o S y n (d + 1))
    · exact ⟨{ hG with df := hG.df }, hcN, hdh, hsi, hn8, next_place hcx, by omega, hseek', hrun⟩
    · simp only [Mem]
      rw [← hsp, cell32 hiT t1, cell64 (a := s.regs.rsp.toBitVec + 264#64) hnE e1]
      xsep hm
    · show base o + 100 * (4 * o.n + 2 * S.length) + 1 + (63 - d) < base o + 100 * (4 * o.n + 2 * S.length) + 1 + (64 - d); omega
  ·
    obtain ⟨t1, e1, hcx, hsi, hsh⟩ := K ()
    have h1 := ‹s.regs.r8.toBitVec &&& 1#64 <<< ((BitVec.extractLsb' 0 8 s.regs.rcx.toBitVec).toNat &&& 63) = 0#64›
    have h2 := ‹s.regs.r8.toBitVec ||| 1#64 <<< ((BitVec.extractLsb' 0 8 s.regs.rcx.toBitVec).toNat &&& 63) = 18446744073709551615#64›
    rw [hsh, hr8] at h1 h2
    have hbit := (bit_zero hi).1 h1
    have hyP := hG.tab.not_mem hwf hseek hdh hbit
    have hfull := (hG.tab.full hi hbit).1 h2
    xcut (.out o)
    · exact ⟨hsp, hG.r15, hG.r14, hG.df, hG.kept, code_none hrun (by rw [walk_param hn8, ite_eq_right hyP, ite_eq_left hfull]), hG.tab.len, hG.eA.len, hG.eB.len, hG.wsl⟩
    · simp only [Mem]
      rw [← hsp, cell32 hiT t1, cell64 (a := s.regs.rsp.toBitVec + 264#64) hnE e1]
      xsep hm
    · show 1 < base o + 100 * (4 * o.n + 2 * S.length) + 1 + (64 - d); omega
  ·
    obtain ⟨t1, e1, hcx, hsi, hsh⟩ := K ()
    have h1 := ‹s.regs.r8.toBitVec &&& 1#64 <<< ((BitVec.extractLsb' 0 8 s.regs.rcx.toBitVec).toNat &&& 63) = 0#64›
    have h2 := ‹(s.regs.r8.toBitVec ||| 1#64 <<< ((BitVec.extractLsb' 0 8 s.regs.rcx.toBitVec).toNat &&& 63) == 18446744073709551615#64) = false›
    rw [hsh, hr8] at h1 h2
    have hbit := (bit_zero hi).1 h1
    have hyP := hG.tab.not_mem hwf hseek hdh hbit
    have hlt : ¬ 63 ≤ o.P.length := fun h => by rw [(hG.tab.full hi hbit).2 h] at h2; exact absurd h2 (by decide)
    have hdw : x.st.decodeL (BitVec.setWidth 32 s.regs.rdi.toBitVec).toNat = some (.param y) := by rw [hw32]; exact hdh
    have hadd := hG.tab.add hwf hdl hseek hdh hw32 hbit (Nat.lt_of_not_le hlt)
    have hbit2 : (o.g ||| 1#64 <<< place s.regs.rdi.toBitVec.toNat d).getLsbD (place s.regs.rdi.toBitVec.toNat d) = true := by rw [bit_or o.g hi hi]; simp
    have hdT2 : x.st.decodeL ((o.T.set (place s.regs.rdi.toBitVec.toNat d) (BitVec.setWidth 32 s.regs.rdi.toBitVec)).getD (place s.regs.rdi.toBitVec.toNat d) 0#32).toNat = some (.param y) := by
      rw [getD_set_self hiT]; exact hdw
    xcut (.pop { o with T := o.T.set (place s.regs.rdi.toBitVec.toNat d) (BitVec.setWidth 32 s.regs.rdi.toBitVec), g := o.g ||| 1#64 <<< place s.regs.rdi.toBitVec.toNat d, P := y :: o.P,
                        N := (some y, n) :: o.N, A := o.A.set n (o.A.getD n 0#64 ||| 1#64 <<< place s.regs.rdi.toBitVec.toNat d) } S)
    · refine ⟨{ hG with r8 := by show s.regs.r8.toBitVec ||| _ = _; rw [hsh, hr8], tab := hadd, eA := ?_, eB := ?_ }, hcN, ?_⟩
      · show EOK x.st _ _ (if o.rt = true then _ else _) _ _
        rw [hrt]; exact (eA.add hG.tab.len hi hbit hdw hyP).note hwf hadd hi hn8 hbit2 hdT2 List.mem_cons_self
      · show EOK x.st _ _ (if o.rt = true then _ else _) _ _
        rw [hrt]; exact eB.add hG.tab.len hi hbit hdw hyP
      · rw [walk_param hn8, ite_eq_right hyP, ite_eq_right hlt] at hrun; exact hrun
    · simp only [Mem]
      rw [← hsp, cell32_set hiT t1, cell64_set (a := s.regs.rsp.toBitVec + 264#64) hnE e1]
      rw [hsh] at hm
      xsep hm
    · show base o + 100 * (4 * o.n + 2 * S.length) < base o + 100 * (4 * o.n + 2 * S.length) + 1 + (64 - d); omega
  ·
    obtain ⟨t1, e1, hcx, hsi, hsh⟩ := K ()
    have h1 := ‹(s.regs.r8.toBitVec &&& 1#64 <<< ((BitVec.extractLsb' 0 8 s.regs.rcx.toBitVec).toNat &&& 63) == 0#64) = false›
    have h2 := ‹o.T.getD (place s.regs.rdi.toBitVec.toNat d) 0#32 = BitVec.setWidth 32 s.regs.rdi.toBitVec›
    rw [hsh, hr8] at h1
    have hbit : o.g.getLsbD (place s.regs.rdi.toBitVec.toNat d) = true := by
      cases hb : o.g.getLsbD (place s.regs.rdi.toBitVec.toNat d)
      · rw [(bit_zero hi).2 hb] at h1; simp at h1
      · rfl
    have hTn : (o.T.getD (place s.regs.rdi.toBitVec.toNat d) 0#32).toNat = s.regs.rdi.toBitVec.toNat := by rw [h2, hw32]
    have hyP := hG.tab.found hi hdh hbit hTn
    have hdT : x.st.decodeL (o.T.getD (place s.regs.rdi.toBitVec.toNat d) 0#32).toNat = some (.param y) := by rw [hTn]; exact hdh
    xcut (.pop { o with N := (some y, n) :: o.N, A := o.A.set n (o.A.getD n 0#64 ||| 1#64 <<< place s.regs.rdi.toBitVec.toNat d) } S)
    · refine ⟨{ hG with eA := ?_, eB := ?_ }, hcN, ?_⟩
      · show EOK x.st _ _ (if o.rt = true then _ else _) _ _
        rw [hrt]; exact eA.note hwf hG.tab hi hn8 hbit hdT hyP
      · show EOK x.st _ _ (if o.rt = true then _ else _) _ _
        rw [hrt]; exact eB
      · rw [walk_param hn8, ite_eq_left hyP] at hrun; exact hrun
    · simp only [Mem]
      rw [← hsp, cell32 hiT t1, cell64_set (a := s.regs.rsp.toBitVec + 264#64) hnE e1]
      rw [hsh] at hm
      xsep hm
    · show base o + 100 * (4 * o.n + 2 * S.length) < base o + 100 * (4 * o.n + 2 * S.length) + 1 + (64 - d); omega

end

end ConLecheX86.F2.Prove.Lvl.Flat
