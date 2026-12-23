import ConLecheX86.F2.Prove.F1.PsLines3Tail

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsLines (off Win)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

set_option maxHeartbeats 4000000 in
theorem x_nmade {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    {T : MachineState → Prop} (hWd : X86WP.RdOK (t.regs.r14.toBitVec + 2425088#64) 152)
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (e : ExprRec) (h : Handle) (p' : PState) (q' : PImg V (withTab W)) :
    (xcuts LG room dc x R ra t n).Region (fun st => Runs st.pc st.data T) (.nmade j p q g e h p' q') := by
  xenter hk
  obtain ⟨hC, hM, hnc, hj1, hw, hbx, hrax, h10, hd, hl0, hl1, hcn⟩ := hpre
  obtain ⟨-, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, -, -, -⟩ := id hC
  have hsz := hok.1.ex.size
  have hlen := hok.1.ex.len
  have hcap := hok.1.cap
  have hids := hM.ids
  have hS := hacc.1.state
  rw [← h14] at hS
  have hEx := hacc.2.2.1.2.2
  have e8 : (t.regs.r14.toBitVec + 2425096#64 - (t.regs.r14.toBitVec + 2425088#64)).toNat = 8 := by
    rw [show t.regs.r14.toBitVec + 2425096#64 = t.regs.r14.toBitVec + 2425088#64 + 8#64 by rw [BitVec.add_assoc]; rfl, X86WP.bv_add_sub_cancel_left]; rfl
  have e16 : (t.regs.r14.toBitVec + 2425104#64 - (t.regs.r14.toBitVec + 2425088#64)).toNat = 16 := by
    rw [show t.regs.r14.toBitVec + 2425104#64 = t.regs.r14.toBitVec + 2425088#64 + 16#64 by rw [BitVec.add_assoc]; rfl, X86WP.bv_add_sub_cancel_left]; rfl
  have w1 : X86WP.RdOK (s.regs.r14.toBitVec + 2425096#64) 8 := by rw [h14]; exact hWd.within (by rw [e8]; decide)
  have w2 : X86WP.RdOK (s.regs.r14.toBitVec + 2425104#64) 8 := by rw [h14]; exact hWd.within (by rw [e16]; decide)
  clear hWd e8 e16
  simp only [LoopMem, PCells, IdCells, toW, hids]
  rw [← h14]
  xstep 3
  refine X86WP.wpS_conseq (M' := Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ R) ra t (qNe q' q.ids.ne) g s.regs.rsp.toBitVec)) ?_
    (ltail_wpS (nd := n) (N := p.exprs.size) (q := q) (q' := q') (c0 := q.ids.ne) h14 rfl (by show BitVec.ofNat 64 q.ids.ne = _; rw [hsz]) hids hsz.symm hnc hcap hlen hEx w1 ?_)
  · intro m hm
    simp only [LoopMem, PCells, IdCells, toW, hids]
    rw [← h14]; xsep hm
  intro s' hT
  have hs14 : s'.regs.r14 = s.regs.r14 := hT.r14
  have hT0 : TailR n p.exprs.size q s s' := ⟨hT.rsp, hT.r14, hT.r15, hT.df, hT.kept, hT.rbp, hT.rbx, hT.r10, hT.r8, hT.r9, hT.r11, hT.r12, hT.r13⟩
  rw [← hs14] at w2
  have hmem' : ∀ (r : BitVec 64) (m : DataMem), r = s.regs.rsp.toBitVec →
      Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ R) ra t (qNe (exPush q' (BitVec.setWidth 32 s.regs.rax.toBitVec)) q.ids.ne) g s.regs.rsp.toBitVec) m →
      Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ R) ra t (qNe (exPush q' (BitVec.setWidth 32 s.regs.rax.toBitVec)) q.ids.ne) g r) m := by
    intro r m e hm; subst e; exact hm
  have hrd : X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ R) ra t (qNe (exPush q' (BitVec.setWidth 32 s.regs.rax.toBitVec)) q.ids.ne) g
      s.regs.rsp.toBitVec)) (s'.regs.r14.toBitVec + 2425104#64) .W64 4179340454199820288#64 := by
    rw [hs14, h14]
    exact MemRd.of_pts64 (by simp only [LoopMem, LpWords]; xent)
  xrun hk stops ["ps_lines__x_on", "ps_lines__x_wrap"]
  · rename_i hu
    have hon := lp_on (nd := n) hC hM hnc hj1 hw hbx hrax h10 hd (by omega) hl0 hl1 hcn hT0 hu
    xcut (.on (j + 1) p' (exPush q' (BitVec.setWidth 32 s.regs.rax.toBitVec)) g q.ids.ne)
    · exact ⟨hon.core.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hon.lt, hon.win, hon.rbx, hon.r8, hon.r9, hon.r10, hon.r11, hon.due, hon.last, hon.low, hon.cnt⟩
    · exact hmem' _ _ (by show s'.regs.rsp.toBitVec = _; rw [hT.rsp]) hm
    · show (2 ^ 33 + 40) * (x.ls.length - (j + 1)) + 20 < (2 ^ 33 + 40) * (x.ls.length - j) - 2 ^ 33 - 2
      omega
  · rename_i hu
    obtain ⟨⟨a1, a2⟩, b1, b2, b3, b4⟩ := lp_wrap (nd := n) hC hM hnc hj1 hw hbx hrax h10 hd (by omega) hcn hT0 hu
    xcut (.wrap (j + 1) p' (exPush q' (BitVec.setWidth 32 s.regs.rax.toBitVec)) g q.ids.ne)
    · exact ⟨⟨a1.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, a2⟩, b1, b2, b3, hl0, hl1, b4⟩
    · exact hmem' _ _ (by show s'.regs.rsp.toBitVec = _; rw [hT.rsp]) hm
    · show (2 ^ 33 + 40) * (x.ls.length - (j + 1)) + 22 < (2 ^ 33 + 40) * (x.ls.length - j) - 2 ^ 33 - 2
      omega

set_option maxHeartbeats 4000000 in
theorem z_nmade {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (w : BitVec 32) (v : BitVec 64)
    {T : MachineState → Prop} (hWd : X86WP.RdOK (t.regs.r14.toBitVec + 2425088#64) 152)
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (e : ExprRec) (h : Handle) (p' : PState) (q' : PImg V (withTab W)) :
    (zcuts LG room dc x R ra t w v).Region (fun st => Runs st.pc st.data T) (.nmade j p q g e h p' q') := by
  xenter hk
  obtain ⟨hC, hM, hnc, hj1, hw, hbx, hrax, h10, hd, hl0, hl1, hcn⟩ := hpre
  obtain ⟨-, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, -, -, -⟩ := id hC
  have hsz := hok.1.ex.size
  have hlen := hok.1.ex.len
  have hcap := hok.1.cap
  have hids := hM.ids
  have hS := hacc.1.state
  rw [← h14] at hS
  have hEx := hacc.2.2.1.2.2
  have e8 : (t.regs.r14.toBitVec + 2425096#64 - (t.regs.r14.toBitVec + 2425088#64)).toNat = 8 := by
    rw [show t.regs.r14.toBitVec + 2425096#64 = t.regs.r14.toBitVec + 2425088#64 + 8#64 by rw [BitVec.add_assoc]; rfl, X86WP.bv_add_sub_cancel_left]; rfl
  have e16 : (t.regs.r14.toBitVec + 2425104#64 - (t.regs.r14.toBitVec + 2425088#64)).toNat = 16 := by
    rw [show t.regs.r14.toBitVec + 2425104#64 = t.regs.r14.toBitVec + 2425088#64 + 16#64 by rw [BitVec.add_assoc]; rfl, X86WP.bv_add_sub_cancel_left]; rfl
  have w1 : X86WP.RdOK (s.regs.r14.toBitVec + 2425096#64) 8 := by rw [h14]; exact hWd.within (by rw [e8]; decide)
  have w2 : X86WP.RdOK (s.regs.r14.toBitVec + 2425104#64) 8 := by rw [h14]; exact hWd.within (by rw [e16]; decide)
  clear hWd e8 e16
  simp only [LoopMem, PCells, IdCells, toW, hids]
  rw [← h14]
  xstep 3
  refine X86WP.wpS_conseq (M' := Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qNe q' q.ids.ne) g s.regs.rsp.toBitVec)) ?_
    (ltail_wpS (nd := 9) (N := p.exprs.size) (q := q) (q' := q') (c0 := q.ids.ne) h14 rfl (by show BitVec.ofNat 64 q.ids.ne = _; rw [hsz]) hids hsz.symm hnc hcap hlen hEx w1 ?_)
  · intro m hm
    simp only [LoopMem, PCells, IdCells, toW, hids]
    rw [← h14]; xsep hm
  intro s' hT
  have hs14 : s'.regs.r14 = s.regs.r14 := hT.r14
  have hT0 : TailR 9 p.exprs.size q s s' := ⟨hT.rsp, hT.r14, hT.r15, hT.df, hT.kept, hT.rbp, hT.rbx, hT.r10, hT.r8, hT.r9, hT.r11, hT.r12, hT.r13⟩
  rw [← hs14] at w2
  have hmem' : ∀ (r : BitVec 64) (m : DataMem), r = s.regs.rsp.toBitVec →
      Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qNe (exPush q' (BitVec.setWidth 32 s.regs.rax.toBitVec)) q.ids.ne) g s.regs.rsp.toBitVec) m →
      Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qNe (exPush q' (BitVec.setWidth 32 s.regs.rax.toBitVec)) q.ids.ne) g r) m := by
    intro r m e hm; subst e; exact hm
  have hrd : X86WP.MemRd (Satisfies (LoopMem dc x (LpWords t.regs.r14.toBitVec w v ∗ R) ra t (qNe (exPush q' (BitVec.setWidth 32 s.regs.rax.toBitVec)) q.ids.ne) g
      s.regs.rsp.toBitVec)) (s'.regs.r14.toBitVec + 2425104#64) .W64 4179340454199820288#64 := by
    rw [hs14, h14]
    exact MemRd.of_pts64 (by simp only [LoopMem, LpWords]; xent)
  xrun hk stops ["ps_lines__z_on", "ps_lines__z_wrap"]
  · rename_i hu
    have hon := lp_on (nd := 9) hC hM hnc hj1 hw hbx hrax h10 hd (by omega) hl0 hl1 hcn hT0 hu
    xcut (.on (j + 1) p' (exPush q' (BitVec.setWidth 32 s.regs.rax.toBitVec)) g q.ids.ne)
    · exact ⟨hon.core.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hon.lt, hon.win, hon.rbx, hon.r8, hon.r9, hon.r10, hon.r11, hon.due, hon.last, hon.low, hon.cnt⟩
    · exact hmem' _ _ (by show s'.regs.rsp.toBitVec = _; rw [hT.rsp]) hm
    · show (2 ^ 33 + 40) * (x.ls.length - (j + 1)) + 20 < (2 ^ 33 + 40) * (x.ls.length - j) - 2 ^ 33 - 2
      omega
  · rename_i hu
    obtain ⟨⟨a1, a2⟩, b1, b2, b3, b4⟩ := lp_wrap (nd := 9) hC hM hnc hj1 hw hbx hrax h10 hd (by omega) hcn hT0 hu
    xcut (.wrap (j + 1) p' (exPush q' (BitVec.setWidth 32 s.regs.rax.toBitVec)) g q.ids.ne)
    · exact ⟨⟨a1.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, a2⟩, b1, b2, b3, hl0, hl1, b4⟩
    · exact hmem' _ _ (by show s'.regs.rsp.toBitVec = _; rw [hT.rsp]) hm
    · show (2 ^ 33 + 40) * (x.ls.length - (j + 1)) + 22 < (2 ^ 33 + 40) * (x.ls.length - j) - 2 ^ 33 - 2
      omega

end ConLecheX86.F2.Prove.F1.PsLines2
