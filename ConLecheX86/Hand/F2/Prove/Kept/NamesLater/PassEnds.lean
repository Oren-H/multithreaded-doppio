import ConLecheX86.Hand.F2.Prove.Kept.NamesLater.PassCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Prove.Lpu (RCells tOff tWords)
open ConLecheX86.Hand.Prove.Lpu2 (R2Cells d2Off sOff sWords)
open ConLecheX86.Hand.Prove.Lpu.Top (rOff RInv)
open ConLecheX86.Hand.Prove.Lpu2.Top (RInv2)
open ConLecheX86.Hand.Kept

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesLater

variable [XHost]

set_option maxHeartbeats 2000000 in
/-- **The answer 8**: the list has its new number. -/
theorem pn_put {k : Nat} (hk : XInfixAt passCode k) (x : PLArgs) (R : SepProp) (ra : Int64) (t : MachineData) (q : FrLater.Img) (m0 : BitVec 64) :
    (pcuts x R ra t).Region (passLaterC.Outcome 0 x R ra t) (.put q m0) := by
  xenter hk
  obtain ⟨hI, hax, hb, hq⟩ := hpre
  have hF := hI.fix
  have h14 : s.regs.r14.toBitVec = x.S := by rw [hI.r14]; exact hF.r14
  have hw : WrOK (s.regs.r14.toBitVec + 58265664#64) 8 := by rw [h14]; exact hF.acc.2.2.2.2.2.2.1.1.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hrs : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hI.rsp]
  have hR0 : RdOK s.regs.rsp.toBitVec 8 := by rw [hrs]; exact hI.fix.ret
  show wpS _ _ _ _ (Satisfies (PMem x R ra t x.v q))
  rw [pmem_split, ← h14, ← hrs]
  xrun hk
  xend
  refine pn_ret (v := x.v) (q := { q with n := m0 }) true ?_ hI.df ⟨hI.rbx, hI.rbp, hI.r12, hI.r13, hI.r14, hI.r15⟩ ⟨⟨hF.ok.ok.tabs, Tabs.Le.refl _⟩, hq⟩ (fun _ => hb) rfl ?_
  · show s.regs.rsp.toBitVec + 8#64 = _
    rw [hrs]
  · rw [pmem_split, ← h14, ← hrs, ← hax]
    xsep hm

set_option maxHeartbeats 2000000 in
/-- **The answer 0.** -/
theorem pn_zero {k : Nat} (hk : XInfixAt passCode k) (x : PLArgs) (R : SepProp) (ra : Int64) (t : MachineData) (v : Tabs) (q : FrLater.Img) :
    (pcuts x R ra t).Region (passLaterC.Outcome 0 x R ra t) (.zero v q) := by
  xenter hk
  obtain ⟨hI, hv, hq⟩ := hpre
  have hrs : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hI.rsp]
  have hR0 : RdOK s.regs.rsp.toBitVec 8 := by rw [hrs]; exact hI.fix.ret
  show wpS _ _ _ _ (Satisfies (PMem x R ra t v q))
  unfold PMem
  rw [← hrs]
  xrun hk
  xend
  refine pn_ret (v := v) (q := q) false ?_ hI.df ⟨hI.rbx, hI.rbp, hI.r12, hI.r13, hI.r14, hI.r15⟩ ⟨hv, hq⟩ (fun h => by cases h) rfl ?_
  · show s.regs.rsp.toBitVec + 8#64 = _
    rw [hrs]
  · unfold PMem
    rw [← hrs]
    xsep hm

/-- The ghost of the call of `names_replay`. -/
def PLArgs.replay (x : PLArgs) (q : FrLater.Img) : LArgs := { x.toLArgs with q := q }

omit [XHost] in
theorem replay_ok {x : PLArgs} (h : PLOK x) {q : FrLater.Img} (hq : QOK x q) : LOK (x.replay q) := ⟨h.ok.wf, h.ok.arena, h.ok.tabs, hq.1, h.ok.top, h.ok.lim⟩

set_option maxHeartbeats 4000000 in
/-- **No room for two**: every question of the list is asked now. -/
theorem pn_full {k : Nat} (hk : XInfixAt passCode k) (hrep : replayC.Meets 0 (Kraken.Labels.label! "names_replay")) (x : PLArgs) (R : SepProp) (ra : Int64) (t : MachineData) (q : FrLater.Img)
    : (pcuts x R ra t).Region (passLaterC.Outcome 0 x R ra t) (.full q) := by
  xenter hk
  obtain ⟨hI, hq⟩ := hpre
  have hF := hI.fix
  have hroom := hF.room
  have hal := hF.al
  have hl := t.regs.rsp.toBitVec.isLt
  have h14 : s.regs.r14.toBitVec = x.S := by rw [hI.r14]; exact hF.r14
  have h15 : s.regs.r15.toBitVec = x.B := by rw [hI.r15]; exact hF.r15
  have hrs : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hI.rsp]
  obtain ⟨hrB, hrL, hwR, hwT, hwD, hwS, hQ, harea⟩ := hF.acc
  have hN8 : (t.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - 8 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hN16 : (t.regs.rsp.toBitVec - 16#64).toNat = t.regs.rsp.toBitVec.toNat - 16 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have harea16 : StackArea x.lo (t.regs.rsp.toBitVec - 16#64) := harea.below (n := 16) (by lia)
  have hcut : memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) = memRegion (t.regs.rsp.toBitVec - 8#64) 8 ∗ (memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗
      memRegion x.lo ((t.regs.rsp.toBitVec - 16#64).toNat - x.lo.toNat)) := by
    rw [area_cut (lo := x.lo) (r := t.regs.rsp.toBitVec) (by lia), area_cut (lo := x.lo) (r := t.regs.rsp.toBitVec - 8#64) (by lia), show t.regs.rsp.toBitVec - 8#64 - 8#64 = t.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  have hsame : q.ws.length = x.q.ws.length := hq.2
  have hacc : LAcc (x.replay q) (t.regs.rsp.toBitVec - 16#64) :=
    ⟨hrB, hrL, hwR, hwT, hwD, hwS, ⟨hQ.1, by show WrOK _ (4 * q.ws.length); rw [hsame]; exact hQ.2.1, hQ.2.2⟩, harea16⟩
  show wpS _ _ _ _ (Satisfies (PMem x R ra t x.v q))
  rw [pmem_split]
  unfold PRest
  rw [hcut, ← hrs]
  rw [← hrs] at hacc hN8 hN16 hal hroom harea16
  xstep 2
  have hl' := s.regs.rsp.toBitVec.isLt
  have hW8 : StackAt 0 (s.regs.rsp.toBitVec - 16#64) := harea16.guard (slack := 0) (by lia)
  refine wpS_callR' (by xtgt) hrep (x := x.replay q) (D := 8) (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ R))
    (by lia) (by decide) ?_ ?_ hI.df ⟨h14, h15, replay_ok hF.ok hq, ?_⟩ ?_ ?_ ?_ ?_
  · have e16 : s.regs.rsp.toBitVec - 8#64 - 8#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - 8#64 - 8#64) 8 ∗ (LCells (x.replay q) x.v q (s.regs.rsp.toBitVec - 8#64 - 8#64) ∗ _)
    rw [e16]
    simp only [LCells, PLArgs.replay, FrLater.cells]
    xent
  · show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
    lia
  · show x.lo.toNat + 32 ≤ (s.regs.rsp.toBitVec - 8#64 - 8#64).toNat
    rw [show s.regs.rsp.toBitVec - 8#64 - 8#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    lia
  rotate_left 2
  · show LAcc (x.replay q) (s.regs.rsp.toBitVec - 8#64 - 8#64)
    rw [show s.regs.rsp.toBitVec - 8#64 - 8#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact hacc
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64 - 8#64)
    rw [show s.regs.rsp.toBitVec - 8#64 - 8#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact hW8
  ·
    intro s2 _ mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [replayC, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨v', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨hv', hle⟩, hh1⟩ := hh1
    refine (show wpS _ _ _ _ (Satisfies _) from ?_) mm ⟨hh, hh1, hh2⟩
    simp only [LCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, PLArgs.replay]
    xrun hk
    xcut (.zero v' (FrLater.zero q))
    · exact ⟨⟨hF, hI.rsp, hI.rbx, hI.rbp, hI.r12, hI.r13, hI.r14, hI.r15, rfl⟩, ⟨hv', hle⟩, FrLater.Holds.none hq.1.1 rfl, hq.2⟩
    · rw [pmem_split]
      unfold PRest
      rw [hcut, ← hrs]
      simp only [FrLater.cells] at hm
      xsep hm
  ·
    intro ra' a' s2 hg hm
    have h1 : s.regs.r14 = t.regs.r14 := hI.r14
    have h2 : s.regs.r15 = t.regs.r15 := hI.r15
    exact Runs.done (.inl (.inr ⟨⟨⟨hg.1.1, hg.1.2.1.trans h1, hg.1.2.2.1.trans h2, hg.1.2.2.2.1, ⟨rfl, rfl, rfl, rfl⟩⟩, hg.2⟩, any1 (any1 hm)⟩))

end ConLecheX86.Hand.F2.Prove.Kept.NamesLater
