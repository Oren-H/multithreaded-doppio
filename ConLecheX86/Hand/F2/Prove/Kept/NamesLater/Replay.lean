import ConLecheX86.Hand.F2.Prove.Kept.NamesLater.ReplayC
import ConLecheX86.Hand.F2.Prove.Kept.NamesLater.ReplayCode
import ConLecheX86.Hand.Prove.Lpu.Call
import ConLecheX86.Hand.Prove.Lpu2.Call
import ConLecheX86.Hand.Lp.Used2Grow
import ConLecheX86.Hand.F2.Prove.Kept.NamesConsts.Mem

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Hand.Lp (usedN usedN_spec UsedSpec LpInvU LpInv2 DictOK)
open ConLecheX86.Hand.Prove.Lpu (UArgs UCells RCells tOff tWords lpuSetC wpS_callU)
open ConLecheX86.Hand.Prove.Lpu2 (R2Cells U2Args U2Cells d2Off sOff sWords lpu2C wpS_callU2)
open ConLecheX86.Hand.Prove.Lpu.Top (rOff RInv)
open ConLecheX86.Hand.Prove.Lpu2.Top (RInv2)
open ConLecheX86.Hand.F2.Prove.Kept.NamesConsts (kid_kind)
open ConLecheX86.F2.Prove.Kept.Fresh.E (any_front)
open ConLecheX86.Hand.Kept

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesLater

variable [XHost]

inductive RCut
  | entry
  | loop (i : Nat) (v : Tabs)
  | next (i : Nat) (v : Tabs)
  | done (v : Tabs)

/-- What holds from the entry on. -/
structure RFix (x : LArgs) (t : MachineData) : Prop where
  r14 : t.regs.r14.toBitVec = x.S
  r15 : t.regs.r15.toBitVec = x.B
  ok : LOK x
  room : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat
  acc : LAcc x t.regs.rsp.toBitVec
  al : t.regs.rsp.toBitVec.toNat % 16 = 8

/-- What holds in the loop with the tables `v`. -/
structure RIn (x : LArgs) (t s : MachineData) (v : Tabs) : Prop where
  fix : RFix x t
  tabs : v.OK x.st
  le : x.v.Le v
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64
  rbx : s.regs.rbx.toBitVec = x.S + rOff
  rbp : s.regs.rbp = t.regs.rbp
  r13 : s.regs.r13 = t.regs.r13
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  df : s.df = false

/-- The memory of the loop. -/
def RMem (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (v : Tabs) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    (memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗ (LCells x v x.q (t.regs.rsp.toBitVec - 24#64) ∗ R))))

/-- The table of the cuts. -/
def rcuts (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts RCut where
  lab
    | .entry => "names_replay" | .loop .. => "names_replay__loop" | .next .. => "names_replay__next" | .done .. => "names_replay__done"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ RFix x t
    | .loop i v => fun s => RIn x t s v ∧ s.regs.r12.toBitVec.toNat = i ∧ i ≤ x.q.n.toNat
    | .next i v => fun s => RIn x t s v ∧ s.regs.r12.toBitVec.toNat = i ∧ i < x.q.n.toNat
    | .done v => fun s => RIn x t s v
  mem
    | .entry => fun _ => Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (LCells x x.v x.q t.regs.rsp.toBitVec ∗ R))
    | .loop _ v | .next _ v | .done v => fun _ => Satisfies (RMem x R ra t v)
  meas
    | .entry => fun _ => 2 * x.q.n.toNat + 3
    | .loop i _ => fun _ => 2 * (x.q.n.toNat - i) + 2
    | .next i _ => fun _ => 2 * (x.q.n.toNat - i) + 1
    | .done _ => fun _ => 0

omit [XHost] in
/-- The stack area below `r` with three words apart. -/
theorem stack3 {lo r : BitVec 64} (hlo : lo.toNat + 24 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗
      memRegion (r - 24#64) 8 ∗ memRegion lo ((r - 24#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e24 : (r - 24#64).toNat = r.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [memRegion_split_below (n := 24) hlo, e24]
  have s1 := memRegion_split (r - 24#64) 8 16 (by lia)
  have s2 := memRegion_split (r - 24#64 + BitVec.ofNat 64 8) 8 8 (by lia)
  have e1 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e0 : r - BitVec.ofNat 64 24 = r - 24#64 := rfl
  rw [e1, e2] at s2
  rw [e1, s2] at s1
  rw [e0, s1]
  simp only [sepConj_assoc]
  rw [sepConj_left_comm (memRegion (r - 16#64) 8) (memRegion (r - 8#64) 8),
    sepConj_left_comm (memRegion (r - 24#64) 8) (memRegion (r - 8#64) 8),
    sepConj_left_comm (memRegion (r - 24#64) 8) (memRegion (r - 16#64) 8)]

omit [XHost] in
theorem subs_toNat {p lo : BitVec 64} (h : lo.toNat + 32 ≤ p.toNat) : (p - 24#64).toNat = p.toNat - 24 ∧ (p - 32#64).toNat = p.toNat - 32 := by
  have := p.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

set_option maxHeartbeats 2000000 in
theorem rp_entry {k : Nat} (hk : XInfixAt replayCode k) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (rcuts x R ra t).Region (replayC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hr, hdf, hF⟩ := hpre
  have hroom := hF.room
  obtain ⟨hN24, hN32⟩ := subs_toNat hroom
  have harea := hF.acc.2.2.2.2.2.2.2
  have hW : ∀ k : Nat, k ≤ 32 → WrOK (t.regs.rsp.toBitVec - BitVec.ofNat 64 k) 8 := by
    intro k hk
    have hl := t.regs.rsp.toBitVec.isLt
    refine (harea.guard (slack := 32) (by lia)).2.within ?_
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 k - (t.regs.rsp.toBitVec - BitVec.ofNat 64 32) = BitVec.ofNat 64 (32 - k) by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia, BitVec.toNat_ofNat]
    lia
  have hW8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by rw [hr]; exact hW 8 (by lia)
  have hW16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := by rw [hr]; exact hW 16 (by lia)
  show wpS _ _ _ _ (Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (LCells x x.v x.q t.regs.rsp.toBitVec ∗ R)))
  rw [← hr] at hroom hN24 ⊢
  unfold LCells
  rw [stack3 (lo := x.lo) (r := s.regs.rsp.toBitVec) (by lia)]
  xrun hk
  obtain ⟨G, hG⟩ : ∃ G, s.regs.r14.toBitVec + 276824064#64 = G := ⟨_, rfl⟩
  rw [hG]
  xcut (.loop 0 x.v)
  · have h4 : s.regs.rbp = t.regs.rbp ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 := by rw [hr]; exact ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨⟨hF, hF.ok.tabs, Tabs.Le.refl _, by show s.regs.rsp.toBitVec - 24#64 = _; rw [hr], by show G = _; rw [← hG, hr, hF.r14], h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, hdf⟩, trivial, Nat.zero_le _⟩
  · unfold RMem LCells
    rw [← hr]
    xsep hm
  · show 2 * (x.q.n.toNat - 0) + 2 < 2 * x.q.n.toNat + 3
    lia

/-- **A give-up below a call.** -/
theorem rp_give {x : LArgs} {R : SepProp} {ra ra' : Int64} {t s0 s' : MachineData} {a : Int64} (h14 : s0.regs.r14 = t.regs.r14) (h15 : s0.regs.r15 = t.regs.r15)
    (hg : GiveUpAt (callEntry s0 ra').noMem a s'.noMem) (ha : a = Kraken.Labels.label! "cl_exhausted") (hm : s'.dmem ⊨ anyHeap ∗ R) : replayC.Outcome 0 x R ra t ⟨s', a⟩ :=
  .inr ⟨⟨⟨hg.1, hg.2.1.trans h14, hg.2.2.1.trans h15, hg.2.2.2.1, ⟨rfl, rfl, rfl, rfl⟩⟩, ha⟩, hm⟩

/-- **A return.** -/
theorem rp_ret {x : LArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {v : Tabs} (h1 : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (h2 : s.df = false)
    (h3 : Kraken.X64.SysV.SavedRegs t s) (h4 : v.OK x.st ∧ x.v.Le v) (hm : s.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ (LCells x v (FrLater.zero x.q) t.regs.rsp.toBitVec ∗ R)) :
    replayC.Outcome 0 x R ra t ⟨s, ra⟩ := by
  refine .inl ⟨rfl, ⟨h1, h2, h3, ?_⟩, Kept.intro, trivial⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left ?_)) hm
  exact fun h hp => ⟨v, (pure_intro h4) h hp⟩

set_option maxHeartbeats 2000000 in
/-- **The next place.** -/
theorem rp_next {k : Nat} (hk : XInfixAt replayCode k) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) (v : Tabs) :
    (rcuts x R ra t).Region (replayC.Outcome 0 x R ra t) (.next i v) := by
  xenter hk
  obtain ⟨hI, h12, hi⟩ := hpre
  have hC := FrLater.CAP_eq
  have hn := hI.fix.ok.later.2.1
  xrun hk
  xcut (.loop (i + 1) v)
  · refine ⟨⟨hI.fix, hI.tabs, hI.le, hI.rsp, hI.rbx, hI.rbp, hI.r13, hI.r14, hI.r15, hI.df⟩, ?_, by lia⟩
    show (s.regs.r12.toBitVec + 1#64).toNat = i + 1
    rw [BitVec.toNat_add, h12]
    show (i + 1) % 2 ^ 64 = i + 1
    lia
  · exact hm
  · show 2 * (x.q.n.toNat - (i + 1)) + 2 < 2 * (x.q.n.toNat - i) + 1
    lia

set_option maxHeartbeats 2000000 in
/-- **The end**: the list is empty. -/
theorem rp_done {k : Nat} (hk : XInfixAt replayCode k) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (v : Tabs) :
    (rcuts x R ra t).Region (replayC.Outcome 0 x R ra t) (.done v) := by
  xenter hk
  have hI : RIn x t s v := hpre
  have hF := hI.fix
  have hroom := hF.room
  obtain ⟨hN24, hN32⟩ := subs_toNat hroom
  have harea := hF.acc.2.2.2.2.2.2.2
  have hQ := hF.acc.2.2.2.2.2.2.1
  have h14 : s.regs.r14.toBitVec = x.S := by rw [hI.r14]; exact hF.r14
  have hR : ∀ k : Nat, k ≤ 24 → RdOK (s.regs.rsp.toBitVec + BitVec.ofNat 64 k) 8 := by
    intro k hk
    have hl := t.regs.rsp.toBitVec.isLt
    refine (harea.guard (slack := 24) (by lia)).1.within ?_
    rw [hI.rsp, show t.regs.rsp.toBitVec - 24#64 + BitVec.ofNat 64 k - (t.regs.rsp.toBitVec - BitVec.ofNat 64 24) = BitVec.ofNat 64 k by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), BitVec.toNat_ofNat]
    lia
  have hR8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := hR 8 (by lia)
  have hR16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := hR 16 (by lia)
  have hR24 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := hR 24 (by lia)
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hI.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hI.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hI.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hw : WrOK (s.regs.r14.toBitVec + 58265664#64) 24 := by rw [h14]; exact hQ.1
  have hw1 : WrOK (s.regs.r14.toBitVec + 58265664#64) 8 := hw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw2 : WrOK (s.regs.r14.toBitVec + 58265672#64) 8 := hw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  show wpS _ _ _ _ (Satisfies (RMem x R ra t v))
  unfold RMem
  rw [← hI.rsp, e1, e2, e0]
  unfold LCells FrLater.cells
  rw [← h14]
  xrun hk
  xend
  refine rp_ret (v := v) (by show s.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec + 8#64; rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hI.df ⟨rfl, hI.rbp, rfl, hI.r13, hI.r14, hI.r15⟩ ⟨hI.tabs, hI.le⟩ ?_
  refine Satisfies.mono ?_ hm
  have hw3 : ∀ {W : SepProp}, ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ (((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗ W)) ⊢
      memRegion (s.regs.rsp.toBitVec + 24#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec + 8#64) 8 ∗ W)) := fun {W} =>
    sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))
  have hc : LCells x v (FrLater.zero x.q) t.regs.rsp.toBitVec = memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec + 8#64) 8 ∗ (memRegion s.regs.rsp.toBitVec 8 ∗
      LCells x v (FrLater.zero x.q) s.regs.rsp.toBitVec)) := by
    unfold LCells
    rw [stack3 (lo := x.lo) (r := t.regs.rsp.toBitVec) (by lia), ← hI.rsp, e1, e2]
    ac_rfl
  rw [hc, e0]
  refine entails_trans ?_ (entails_trans (hw3 (W := memRegion s.regs.rsp.toBitVec 8 ∗ (LCells x v (FrLater.zero x.q) s.regs.rsp.toBitVec ∗ R))) ?_)
  · unfold LCells FrLater.cells FrLater.zero
    rw [← h14]
    xent
  · xent

/-- The memory of a goal under a name. -/
theorem wpS_name {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {M : SepProp} (h : ∀ P, P = M → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies M) := h M rfl

/-- **The load of an entry.** -/
theorem entry_rd {P F : SepProp} {S r : BitVec 64} {ws : List (BitVec 32)} {i : Nat} (hP : P ⊢ (X86WP.Heap.pointsToWords32 (S + 58720320#64) ws) ∗ F) (h : r.toNat = i) (hi : i < ws.length) (hl : ws.length < 2 ^ 32) :
    X86WP.MemRd (Satisfies P) (S + r * 4#64 + 58720320#64) .W32 (ws.getD i 0#32) := by
  have ha : (S + r * 4#64 + 58720320#64 - (S + 58720320#64)).toNat = 4 * i := by
    rw [show S + r * 4#64 + 58720320#64 = S + 58720320#64 + r * 4#64 by ac_rfl, X86WP.bv_add_sub_cancel_left, BitVec.toNat_mul, h, BitVec.toNat_ofNat]
    lia
  have h1 := X86WP.Heap.MemRd.of_words32_in (P := P) (a := S + 58720320#64) (vs := ws) hP ha (by lia) (by lia)
  rwa [show 4 * i / 4 = i by lia] at h1

/-- Its access. -/
theorem entry_ok {S r : BitVec 64} {n i : Nat} (hw : WrOK (S + 58720320#64) (4 * n)) (h : r.toNat = i) (hi : i < n) (hl : n < 2 ^ 32) : RdOK (S + r * 4#64 + 58720320#64) 4 := by
  refine RdOK.of_wr (hw.within ?_)
  rw [show S + r * 4#64 + 58720320#64 = S + 58720320#64 + r * 4#64 by ac_rfl, X86WP.bv_add_sub_cancel_left, BitVec.toNat_mul, h, BitVec.toNat_ofNat]
  lia

set_option maxHeartbeats 4000000 in
/-- **One term is asked.** -/
theorem rp_loop {k : Nat} (hk : XInfixAt replayCode k) (hset : lpuSetC.Meets 0 (Kraken.Labels.label! "lpu_go_set")) (hgo2 : lpu2C.Meets 0 (Kraken.Labels.label! "lpu2_go"))
    (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) (v : Tabs) : (rcuts x R ra t).Region (replayC.Outcome 0 x R ra t) (.loop i v) := by
  xenter hk
  obtain ⟨hI, h12, hin⟩ := hpre
  have hF := hI.fix
  have hok := hF.ok
  have hroom := hF.room
  have hal := hF.al
  obtain ⟨hN24, hN32⟩ := subs_toNat hroom
  obtain ⟨hrB, hrL, hwR, hwT, hwD, hwS, hQ, harea⟩ := hF.acc
  have hC := FrLater.CAP_eq
  obtain ⟨hql, hqn, -⟩ := id hok.later
  have h14 : s.regs.r14.toBitVec = x.S := by rw [hI.r14]; exact hF.r14
  have h15 : s.regs.r15.toBitVec = x.B := by rw [hI.r15]; exact hF.r15
  have hN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by rw [hI.rsp]; exact hN24
  have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 32) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hI.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hw : WrOK (s.regs.r14.toBitVec + 58265664#64) 24 := by rw [h14]; exact hQ.1
  have hr1 : RdOK (s.regs.r14.toBitVec + 58265664#64) 8 := RdOK.of_wr (hw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)))
  have hwE : WrOK (s.regs.r14.toBitVec + 58720320#64) (4 * x.q.ws.length) := by rw [h14]; exact hQ.2.1
  have hS := hQ.2.2
  show wpS _ _ _ _ (Satisfies (RMem x R ra t v))
  unfold RMem
  rw [← hI.rsp]
  unfold LCells FrLater.cells
  rw [← h14, ← h15]
  xrun hk
  ·
    xcut (.done v)
    · exact ⟨hI.fix, hI.tabs, hI.le, hI.rsp, hI.rbx, hI.rbp, hI.r13, hI.r14, hI.r15, hI.df⟩
    · unfold RMem LCells FrLater.cells
      rw [← hI.rsp, ← h14, ← h15]
      xsep hm
    · show 0 < 2 * (x.q.n.toNat - i) + 2
      lia
  rename_i hlt
  have hlt' : i < x.q.n.toNat := by
    have := hlt
    simp only [BitVec.ult, decide_eq_true_eq, decide_eq_false_iff_not] at this
    lia
  have hb4 : (s.regs.r12.toBitVec * 4#64).toNat = 4 * i := by rw [BitVec.toNat_mul, h12]; show i * 4 % 2 ^ 64 = 4 * i; lia
  obtain ⟨hde, hlp⟩ := hok.later.get hlt'
  obtain ⟨h, hh⟩ : ∃ h : BitVec 32, x.q.ws.getD i 0#32 = h := ⟨_, rfl⟩
  rw [hh] at hde hlp
  obtain ⟨Uf, hUf⟩ : ∃ Uf : Handle → Option (List Handle), Uf = usedN x.st := ⟨_, rfl⟩
  have hUs : UsedSpec x.st Uf := by rw [hUf]; exact usedN_spec hok.wf.toWF
  have hI1 : LpInvU x.st Uf v.D v.ws := by rw [hUf]; exact hI.tabs.1.2.2
  have hI2 : LpInv2 x.st Uf v.D v.D2 v.ws2 := by rw [hUf]; exact hI.tabs.2.2.2
  have hbx : s.regs.rbx.toBitVec = s.regs.r14.toBitVec + rOff := by rw [hI.rbx, h14]
  have hzx : (BitVec.setWidth 64 h).toNat = h.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := h.isLt; lia)]
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hneed : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hrB' : RdOK s.regs.r15.toBitVec (4 * x.us.length) := by rw [h15]; exact hrB
  have hrL' : RdOK (s.regs.r14.toBitVec + 56#64) 8 := by rw [h14]; exact hrL
  have hwR' : WrOK (s.regs.r14.toBitVec + rOff) 260 := by rw [h14]; exact hwR
  have hwT' : WrOK (s.regs.r14.toBitVec + rOff + tOff) (8 * tWords) := by rw [h14]; exact hwT
  have htop : (s.regs.r14.toBitVec + rOff).toNat + sOff.toNat + 8 * sWords ≤ 2 ^ 64 := by rw [h14]; exact hok.top
  have htop1 : (s.regs.r14.toBitVec + rOff).toNat + tOff.toNat + 8 * tWords ≤ 2 ^ 64 := by
    refine Nat.le_trans ?_ htop
    have : tOff.toNat + 8 * tWords ≤ sOff.toNat + 8 * sWords := by decide
    omega
  have k0 : RdOK (s.regs.r14.toBitVec + s.regs.r12.toBitVec * 4#64 + 58720320#64) 4 := entry_ok hwE h12 (by lia) (by lia)
  refine wpS_name fun P hP => ?_
  have m0 := entry_rd (P := P) (S := s.regs.r14.toBitVec) (ws := x.q.ws) (by rw [hP]; xent) h12 (by lia) (by lia)
  rw [hh] at m0
  xstep 1
  clear m0
  subst hP
  refine wpS_callU (F := ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      (memRegion s.regs.rsp.toBitVec 8 ∗ (R2Cells (s.regs.r14.toBitVec + rOff) v.D2 v.dw2 v.ws2 ∗ ((((s.regs.r14.toBitVec + 58265664#64) ↦₆₄ x.q.n) ∗ ((s.regs.r14.toBitVec + 58265672#64) ↦₆₄ x.q.sum) ∗ ((s.regs.r14.toBitVec + 58265680#64) ↦₆₄ x.q.cnt) ∗ (X86WP.Heap.pointsToWords32 (s.regs.r14.toBitVec + 58720320#64) x.q.ws)) ∗ R)))))))
    (by xtgt) hset ⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, x.st, x.us, s.regs.r14.toBitVec + rOff, Uf, v.D, v.dw, v.ws, x.lo, x.lim, h.toNat⟩ ?_
    ⟨rfl, rfl, hbx, hzx, hok.wf, hok.arena, kid_kind hde, hUs, hI1, hI.tabs.1.1, hI.tabs.1.2.1, by have := hok.lim; show x.lo.toNat + 32 ≤ x.lim.toNat; lia, htop1⟩ ⟨hlp, trivial⟩ hrB' hrL' hwR' hwT' hneed harea8 hal0
    hI.df ?_ ?_
  · unfold UCells
    xent
  · intro s1 D1 dw1 ws1 hp
    obtain ⟨p1, p2, p3, p4, -⟩ := hp
    have hI2' : LpInv2 x.st Uf D1 v.D2 v.ws2 := hI2.prefix1 p1 p4.nodup
    have hv1 : ({ v with D := D1, dw := dw1, ws := ws1 } : Tabs).OK x.st := ⟨⟨p2, p3, by rw [← hUf]; exact p4⟩, hI.tabs.2.1, hI.tabs.2.2.1, by rw [← hUf]; exact hI2'⟩
    have hl1 : x.v.Le { v with D := D1, dw := dw1, ws := ws1 } := hI.le.trans ⟨p1, List.prefix_refl _⟩
    unfold UCells
    dsimp only
    xstep 2
    ·
      xcut (.next i { v with D := D1, dw := dw1, ws := ws1 })
      · exact ⟨⟨hI.fix, hv1, hl1, hI.rsp, hI.rbx, hI.rbp, hI.r13, hI.r14, hI.r15, rfl⟩, h12, hlt'⟩
      · unfold RMem LCells FrLater.cells
        rw [← hI.rsp, ← h14, ← h15]
        xsep hm
      · show 2 * (x.q.n.toNat - i) + 1 < 2 * (x.q.n.toNat - i) + 2
        lia
    refine wpS_name fun P hP => ?_
    have m0 := entry_rd (P := P) (S := s.regs.r14.toBitVec) (ws := x.q.ws) (by rw [hP]; xent) h12 (by lia) (by lia)
    rw [hh] at m0
    xstep 1
    clear m0
    subst hP
    refine wpS_callU2 (Rq := fun _ _ => True) (F := ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        (memRegion s.regs.rsp.toBitVec 8 ∗ (((s.regs.r14.toBitVec + 58265664#64) ↦₆₄ x.q.n) ∗ ((s.regs.r14.toBitVec + 58265672#64) ↦₆₄ x.q.sum) ∗ ((s.regs.r14.toBitVec + 58265680#64) ↦₆₄ x.q.cnt) ∗ (X86WP.Heap.pointsToWords32 (s.regs.r14.toBitVec + 58720320#64) x.q.ws)) ∗ R)))))
      (by xtgt) hgo2 ⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, x.st, x.us, s.regs.r14.toBitVec + rOff, Uf, D1, dw1, ws1, v.D2, v.dw2, v.ws2, x.lo, x.lim, h.toNat⟩ ?_
      ⟨rfl, rfl, hbx, hzx, hok.wf, hok.arena, kid_kind hde, hlp, hUs, p4, p2, p3, hI2', hI.tabs.2.1, hI.tabs.2.2.1, hok.lim, htop⟩ trivial hrB' hrL' (RdOK.of_wr hwR') (RdOK.of_wr hwT')
      (by rw [h14]; exact hwD) (by rw [h14]; exact hwS) hneed harea8 hal0 rfl ?_ ?_
    · unfold U2Cells
      xent
    · intro s2 D2 dw2 ws2 hp2
      obtain ⟨q1, q2, q3, q4, -⟩ := hp2
      have hv2 : (⟨D1, dw1, ws1, D2, dw2, ws2⟩ : Tabs).OK x.st := ⟨hv1.1, q2, q3, by rw [← hUf]; exact q4⟩
      have hl2 : x.v.Le ⟨D1, dw1, ws1, D2, dw2, ws2⟩ := hl1.trans ⟨List.prefix_refl _, q1⟩
      unfold U2Cells
      dsimp only
      xrun hk
      xcut (.next i ⟨D1, dw1, ws1, D2, dw2, ws2⟩)
      · exact ⟨⟨hI.fix, hv2, hl2, hI.rsp, hI.rbx, hI.rbp, hI.r13, hI.r14, hI.r15, rfl⟩, h12, hlt'⟩
      · unfold RMem LCells FrLater.cells
        rw [← hI.rsp, ← h14, ← h15]
        xsep hm
      · show 2 * (x.q.n.toNat - i) + 1 < 2 * (x.q.n.toNat - i) + 2
        lia
    · intro ra' a' s' hg ha hm
      exact Runs.done (.inl (rp_give (ra' := ra') (by exact hI.r14) (by exact hI.r15) hg ha (any_front (any_front (any_front (any_front (any_front hm)))))))
  · intro ra' a' s' hg ha hm
    exact Runs.done (.inl (rp_give (ra' := ra') (by exact hI.r14) (by exact hI.r15) hg ha (any_front (any_front (any_front (any_front (any_front (any_front hm))))))))

/-- **`names_replay` meets its contract**, over the two walks of the masks. -/
theorem names_replay_meets {k : Nat} (hk : XInfixAt replayCode k) (hset : lpuSetC.Meets 0 (Kraken.Labels.label! "lpu_go_set")) (hgo2 : lpu2C.Meets 0 (Kraken.Labels.label! "lpu2_go")) :
    replayC.Meets 0 (Kraken.Labels.label! "names_replay") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  rw [memRegion_zero, emp_sepConj] at hmem
  obtain ⟨h14, h15, hok, hroom⟩ := hargs
  exact (rcuts x R ra t).runs_label (fun i => match i with
    | .entry => rp_entry hk x R ra t
    | .loop i v => rp_loop hk hset hgo2 x R ra t i v
    | .next i v => rp_next hk x R ra t i v
    | .done v => rp_done hk x R ra t v) .entry rfl ⟨rfl, hdf, ⟨h14, h15, hok, hroom, hacc, hal⟩⟩ hmem

end ConLecheX86.Hand.F2.Prove.Kept.NamesLater
