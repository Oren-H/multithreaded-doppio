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

/-- **`one`**: the last child. -/
theorem r_one {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : G) (c : Handle) :
    (cuts ans x R ra t).Region ((lpMarkC ans).Outcome 0 x R ra t) (.one g c) := by
  xenter hk
  obtain ⟨hC, hdi, hI⟩ := hpre
  obtain ⟨e14, e15, -, -, hB, -, -⟩ := hC.facts
  obtain ⟨l1, -, l3⟩ := hC.live hI List.mem_cons_self
  rw [← hdi] at l1 l3
  simp only [Handle] at l1 l3
  show wpS _ _ _ _ (Satisfies (WMem x R ra t g))
  unfold WMem
  rw [← e15]
  xrun hk
  ·
    xcut (.node g c)
    · exact ⟨hC.to ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hdi, hI⟩
    · unfold WMem; rw [← e15]; xsep hm
    · show turns g s + 4 < turns g s + 5
      lia
  · xcut (.pop g)
    · exact ⟨hC.to ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hI.skip (by rw [← hdi]; exact l3.mp (by assumption)) hC.st.args.2.2.2.2.2.2.2.2.1⟩
    · unfold WMem; rw [← e15]; xsep hm
    · show turns g s + 1 < turns g s + 5
      lia

/-- **`both`**: is there a second child? -/
theorem r_both {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : G) (c c2 : Handle) :
    (cuts ans x R ra t).Region ((lpMarkC ans).Outcome 0 x R ra t) (.both g c c2) := by
  xenter hk
  obtain ⟨hC, hdi, hcx, hI, hlt⟩ := hpre
  obtain ⟨e14, e15, -, -, hB, -, -⟩ := hC.facts
  obtain ⟨l1, -, l3⟩ := hC.live hI (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [← hcx] at l1 l3
  simp only [Handle] at l1 l3
  show wpS _ _ _ _ (Satisfies (WMem x R ra t g))
  unfold WMem
  rw [← e15]
  xrun hk
  · xcut (.second g c c2)
    · exact ⟨hC.to ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hdi, hcx, hI, hlt⟩
    · unfold WMem; rw [← e15]; xsep hm
    · show turns g s + 9 < turns g s + 10
      lia
  · xcut (.one g c)
    · have hp : WInv x g.V (c2 :: c :: g.W) := hI.perm (fun k h => by simp only [List.mem_cons] at h ⊢; exact or_left_comm.mp h) (fun k h => by simp only [List.mem_cons] at h ⊢; exact or_left_comm.mp h)
      exact ⟨hC.to ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hdi, hp.skip (by rw [← hcx]; exact l3.mp (by assumption)) hC.st.args.2.2.2.2.2.2.2.2.1⟩
    · unfold WMem; rw [← e15]; xsep hm
    · show turns g s + 5 < turns g s + 10
      lia

/-- **`only`**: the second child alone. -/
theorem r_only {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : G) (c : Handle) :
    (cuts ans x R ra t).Region ((lpMarkC ans).Outcome 0 x R ra t) (.only g c) := by
  xenter hk
  obtain ⟨hC, hcx, hI⟩ := hpre
  obtain ⟨-, l2, -⟩ := hC.live hI List.mem_cons_self
  show wpS _ _ _ _ (Satisfies (WMem x R ra t g))
  xrun hk
  xcut (.node g c)
  · refine ⟨hC.to ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, hI⟩
    show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat = c
    simp only [BitVec.toNat_setWidth, hcx]
    simp only [Handle] at *; lia
  · exact hm
  · show turns g s + 4 < turns g s + 5
    lia

/-- **`no`**: the stack pointer of the entry is taken back. -/
theorem r_no {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : G) :
    (cuts ans x R ra t).Region ((lpMarkC ans).Outcome 0 x R ra t) (.no g) := by
  xenter hk
  have hC : Com ans x t s g g.V := hpre
  have hr := hC.rk
  have e : s.regs.rdx.toBitVec = t.regs.rsp.toBitVec := by rw [hr.rdx]
  have hlo : x.lo.toNat ≤ t.regs.rsp.toBitVec.toNat := hC.st.acc.2.2.2.2.2.1
  have hR : RdOK s.regs.rdx.toBitVec 8 := by rw [e]; exact RdOK.of_wr (hC.st.wr hlo (Nat.le_refl _))
  refine X86WP.wpS_conseq (M' := Satisfies _) (fun m hm => Satisfies.mono (wmem_back hr.top hr.low) hm) ?_
  rw [← e]
  xrun hk
  xend
  refine m_ret (aws := g.aws) ?_ hr.df ⟨hr.rbx, hr.rbp, hr.r12, hr.r13, hr.r14, hr.r15⟩ hC.tab.1 (.inr rfl) ?_
  · show s.regs.rdx.toBitVec + 8#64 = _
    rw [e]
  · rw [← e]; exact hm

/-- **`second`**: two children: the second waits. -/
theorem r_second {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : G) (c c2 : Handle) :
    (cuts ans x R ra t).Region ((lpMarkC ans).Outcome 0 x R ra t) (.second g c c2) := by
  xenter hk
  obtain ⟨hC, hdi, hcx, hI, hlt⟩ := hpre
  obtain ⟨e14, e15, -, -, hB, hL, -⟩ := hC.facts
  obtain ⟨l1, -, l3⟩ := hC.live hI List.mem_cons_self
  have l3' := l3
  rw [← hdi] at l1 l3
  simp only [Handle] at l1 l3
  show wpS _ _ _ _ (Satisfies (WMem x R ra t g))
  unfold WMem
  rw [← e15, ← e14]
  xrun hk
  ·
    xcut (.only g c2)
    · exact ⟨hC.to ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hcx, hI.skip (l3'.mp (by rw [← hdi]; assumption)) hC.st.args.2.2.2.2.2.2.2.2.1⟩
    · unfold WMem; rw [← e15, ← e14]; xsep hm
    · show turns g s + 5 < turns g s + 9
      lia
  · xcut (.no g)
    · exact hC.to ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · unfold WMem; rw [← e15, ← e14]; xsep hm
    · exact Nat.succ_pos _
  · obtain ⟨hlo, hw⟩ := hC.room (by assumption)
    have ep := hC.rk.rsp
    have ec : BitVec.ofNat 64 c2 = s.regs.rcx.toBitVec := by rw [← hcx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [free_split hlo, ← ep]
    xrun hk
    xcut (.node (g.put c2) c)
    · exact ⟨hC.put hlt hlo (by show s.regs.rsp.toBitVec - 8#64 = _; rw [ep]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hdi, hI⟩
    · rw [wmem_put, ← ep, ec, ← e15, ← e14]
      xsep hm
    · show 16 * s.regs.r10.toBitVec.toNat + 4 * (c2 :: g.W).length + 4 < 16 * s.regs.r10.toBitVec.toNat + 4 * g.W.length + 9
      rw [List.length_cons]; lia

/-- **`pop`**: nothing but the nodes that wait. -/
theorem r_pop {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : G) :
    (cuts ans x R ra t).Region ((lpMarkC ans).Outcome 0 x R ra t) (.pop g) := by
  xenter hk
  obtain ⟨hC, hI⟩ := hpre
  have hr := hC.rk
  obtain ⟨V, W, aws, p⟩ := g
  have ep : s.regs.rsp.toBitVec = p := hr.rsp
  have htop : p.toNat + 8 * W.length + 8 = t.regs.rsp.toBitVec.toNat := hr.top
  have hl := t.regs.rsp.toBitVec.isLt
  have hRd : RdOK s.regs.rsp.toBitVec 8 := by rw [ep]; exact RdOK.of_wr (hC.st.wr hr.low (by lia))
  show wpS _ _ _ _ (Satisfies (WMem x R ra t ⟨V, W, aws, p⟩))
  cases W with
  | nil =>
    have e0 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec := by rw [ep]; simp only [List.length_nil] at htop; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e1 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by rw [← e0, BitVec.sub_add_cancel]
    have hR0 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := by rw [← e1]; exact RdOK.of_wr (hC.st.wr hC.st.acc.2.2.2.2.2.1 (Nat.le_refl _))
    have hsi : s.regs.rsi.toBitVec = t.regs.rdi.toBitVec := by rw [hr.rsi]
    unfold WMem
    rw [List.map_nil, X86WP.Heap.pointsToWords64_nil, emp_sepConj, e0, e1]
    xrun hk
    · exfalso
      have h : (t.regs.rdi.toBitVec == s.regs.rsi.toBitVec) = false := by assumption
      rw [hsi] at h; simp at h
    · xend
      refine m_ret (aws := aws) ?_ hr.df ⟨hr.rbx, hr.rbp, hr.r12, hr.r13, hr.r14, hr.r15⟩ hC.tab.1 (.inl ⟨rfl, hI.yes hC.st.args.2.2.2.2.2.1.toWF hC.st.args.2.2.2.2.2.2.2.2.2.2.1⟩) ?_
      · show s.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec + 8#64
        rw [e1, BitVec.add_assoc]; rfl
      · refine Satisfies.mono (wmem_back (g := ⟨V, [], aws, p⟩) hr.top hr.low) ?_
        unfold WMem
        rw [List.map_nil, X86WP.Heap.pointsToWords64_nil, emp_sepConj, e0, e1]
        xsep hm
  | cons c W =>
    have hc : c < x.h := hC.low c List.mem_cons_self
    obtain ⟨-, l2, -⟩ := hC.live hI List.mem_cons_self
    have ec : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; simp only [Handle] at *; lia
    have hsi : s.regs.rsi.toBitVec.toNat = x.h := by rw [hr.rsi]; exact hC.st.args.2.2.2.2.1
    unfold WMem
    rw [List.map_cons, X86WP.Heap.pointsToWords64_cons, ← ep]
    xrun hk
    · have e8 : (p + 8#64).toNat = p.toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      simp only [List.length_cons] at htop
      xcut (.node ⟨V, W, aws, p + 8#64⟩ c)
      · refine ⟨⟨hC.st, ⟨by show s.regs.rsp.toBitVec + 8#64 = p + 8#64; rw [ep], ?_, ?_, hr.rdx, hr.rsi, hr.r8, hr.rbx, hr.rbp, hr.r12, hr.r13, hr.r14, hr.r15, hr.df⟩, hC.tab, fun k hk => hC.low k (List.mem_cons_of_mem _ hk)⟩, ec, hI⟩
        · show (p + 8#64).toNat + 8 * W.length + 8 = _
          lia
        · show x.lo.toNat ≤ (p + 8#64).toNat
          have : x.lo.toNat ≤ p.toNat := hr.low
          lia
      · unfold WMem
        dsimp only
        rw [free_split (p := p + 8#64) (by have : x.lo.toNat ≤ p.toNat := hr.low; lia), show p + 8#64 - 8#64 = p by rw [BitVec.add_sub_cancel], ← ep]
        have hm2 : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 c) ∗ ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((X86WP.Heap.pointsToWords32 x.B x.us) ∗ (ConLecheX86.Prove.F9.pointsToWords32RO x.ps x.pv ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗
            (((x.S + 532#64) ↦₃₂ x.gen) ∗ ((x.A ↦₆₄* aws) ∗ (memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ (((s.regs.rsp.toBitVec + 8#64) ↦₆₄* (W.map (BitVec.ofNat 64))) ∗
              (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ R))))))))) := by xsep hm
        have hm3 := Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _)) hm2
        xsep hm3
      · show 16 * s.regs.r10.toBitVec.toNat + 4 * W.length + 4 < 16 * s.regs.r10.toBitVec.toNat + 4 * (c :: W).length + 1
        rw [List.length_cons]; lia
    · exfalso
      have h : BitVec.ofNat 64 c = s.regs.rsi.toBitVec := by assumption
      have h' := congrArg BitVec.toNat h
      rw [ec, hsi] at h'
      exact absurd h' (Nat.ne_of_lt hc)

/-- **`hi`**: one child, in the upper half of the first field. -/
theorem r_hi {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : G) (c c1 : Handle) :
    (cuts ans x R ra t).Region ((lpMarkC ans).Outcome 0 x R ra t) (.hi g c c1) := by
  xenter hk
  obtain ⟨hC, hdi, hI, f1, f2, f3⟩ := hpre
  obtain ⟨e14, e15, -, -, hB, -, -⟩ := hC.facts
  rw [← hdi] at f1 f2
  show wpS _ _ _ _ (Satisfies (WMem x R ra t g))
  unfold WMem
  rw [← e15]
  xrun hk
  xcut (.one g c1)
  · exact ⟨hC.to ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fld_val f2 f3, hI⟩
  · unfold WMem; rw [← e15]; xsep hm
  · show turns g s + 5 < turns g s + 6
    lia

/-- **`lo`**: one child, in the lower half. -/
theorem r_lo {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : G) (c c1 : Handle) :
    (cuts ans x R ra t).Region ((lpMarkC ans).Outcome 0 x R ra t) (.lo g c c1) := by
  xenter hk
  obtain ⟨hC, hdi, hI, f1, f2, f3⟩ := hpre
  obtain ⟨e14, e15, -, -, hB, -, -⟩ := hC.facts
  rw [← hdi] at f1 f2
  show wpS _ _ _ _ (Satisfies (WMem x R ra t g))
  unfold WMem
  rw [← e15]
  xrun hk
  xcut (.one g c1)
  · exact ⟨hC.to ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fld_val f2 f3, hI⟩
  · unfold WMem; rw [← e15]; xsep hm
  · show turns g s + 5 < turns g s + 6
    lia

/-- **`max`**: two children, in the first field. -/
theorem r_max {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : G) (c c1 c2 : Handle) :
    (cuts ans x R ra t).Region ((lpMarkC ans).Outcome 0 x R ra t) (.max g c c1 c2) := by
  xenter hk
  obtain ⟨hC, hdi, hI, ⟨⟨f1, f2, f3⟩, u1, u2, u3⟩, hlt⟩ := hpre
  obtain ⟨e14, e15, -, -, hB, -, -⟩ := hC.facts
  rw [← hdi] at f1 f2 u1 u2
  show wpS _ _ _ _ (Satisfies (WMem x R ra t g))
  unfold WMem
  rw [← e15]
  xrun hk
  xcut (.both g c1 c2)
  · exact ⟨hC.to ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fld_val f2 f3, fld_val u2 u3, hI, hlt⟩
  · unfold WMem; rw [← e15]; xsep hm
  · show turns g s + 10 < turns g s + 11
    lia

/-- **`two`**: two children, behind the header. -/
theorem r_two {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : G) (c c1 c2 : Handle) :
    (cuts ans x R ra t).Region ((lpMarkC ans).Outcome 0 x R ra t) (.two g c c1 c2) := by
  xenter hk
  obtain ⟨hC, hdi, hI, ⟨⟨f1, f2, f3⟩, u1, u2, u3⟩, hlt⟩ := hpre
  obtain ⟨e14, e15, -, -, hB, -, -⟩ := hC.facts
  rw [← hdi] at f1 f2 u1 u2
  show wpS _ _ _ _ (Satisfies (WMem x R ra t g))
  unfold WMem
  rw [← e15]
  xrun hk
  xcut (.both g c1 c2)
  · exact ⟨hC.to ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fld_val f2 f3, fld_val u2 u3, hI, hlt⟩
  · unfold WMem; rw [← e15]; xsep hm
  · show turns g s + 10 < turns g s + 11
    lia

/-- **`let`**: the body waits, where it has a level name. -/
theorem r_let {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : G) (c c1 c2 c3 : Handle) :
    (cuts ans x R ra t).Region ((lpMarkC ans).Outcome 0 x R ra t) (.let g c c1 c2 c3) := by
  xenter hk
  obtain ⟨hC, hdi, hI, ⟨hf1, hf2, f1, f2, f3⟩, hlt2, hlt3⟩ := hpre
  obtain ⟨e14, e15, -, -, hB, hL, -⟩ := hC.facts
  have hp : WInv x g.V (c3 :: c1 :: c2 :: g.W) := hI.perm (fun k h => by simp only [List.mem_cons] at h ⊢; rcases h with h | h | h | h <;> simp [h]) (fun k h => by simp only [List.mem_cons] at h ⊢; rcases h with h | h | h | h <;> simp [h])
  obtain ⟨l1, -, l3⟩ := hC.live hp List.mem_cons_self
  rw [← hdi] at f1 f2
  simp only [Handle] at f1 f2 l1 l3
  obtain ⟨y, hy⟩ : ∃ y, BitVec.setWidth 64 (x.us.getD (s.regs.rdi.toBitVec.toNat + 6) 0#32) = y := ⟨_, rfl⟩
  have hyn : y.toNat = c3 := by rw [← hy]; exact fld_val f2 f3
  have l3' := l3
  rw [← hyn] at l1 l3
  show wpS _ _ _ _ (Satisfies (WMem x R ra t g))
  unfold WMem
  rw [← e15, ← e14]
  xstep 2
  rw [hy]
  xrun hk
  ·
    xcut (.max g c c1 c2)
    · exact ⟨hC.to ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hdi, hp.skip (l3'.mp (by rw [← hyn]; assumption)) hC.st.args.2.2.2.2.2.2.2.2.1, ⟨hf1, hf2⟩, hlt2⟩
    · unfold WMem; rw [← e15, ← e14]; xsep hm
    · show turns g s + 11 < turns g s + 16
      lia
  · xcut (.no g)
    · exact hC.to ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · unfold WMem; rw [← e15, ← e14]; xsep hm
    · exact Nat.succ_pos _
  · obtain ⟨hlo, hw⟩ := hC.room (by assumption)
    have ep := hC.rk.rsp
    have ec : BitVec.ofNat 64 c3 = y := by rw [← hyn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [free_split hlo, ← ep]
    xrun hk
    xcut (.max (g.put c3) c c1 c2)
    · exact ⟨hC.put hlt3 hlo (by show s.regs.rsp.toBitVec - 8#64 = _; rw [ep]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hdi, hI, ⟨hf1, hf2⟩, hlt2⟩
    · rw [wmem_put, ← ep, ec, ← e15, ← e14]
      xsep hm
    · show 16 * s.regs.r10.toBitVec.toNat + 4 * (c3 :: g.W).length + 11 < 16 * s.regs.r10.toBitVec.toNat + 4 * g.W.length + 16
      rw [List.length_cons]; lia

end ConLecheX86.Hand.F2.Prove.Kept.LpMark
