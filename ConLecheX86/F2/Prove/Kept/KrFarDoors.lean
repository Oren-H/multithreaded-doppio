import ConLecheX86.F2.Prove.Kept.KrFarCode
import ConLecheX86.F2.Prove.Kept.KrFarX

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.Kept.KrFarX (farC FarArgs FarCells FarOK)

namespace ConLecheX86.F2.Prove.Kept.KrFar

/-! ## One path, two names -/

theorem powH_mulK {h : Nat} (hh : h < 2 ^ 32) : ∀ k, (Path.powH h k).toNat = mulK h k
  | 0 => by
    rw [mulK_zero hh]
    show (BitVec.ofNat 64 h).toNat = h
    rw [BitVec.toNat_ofNat]
    lia
  | k + 1 => by
    show (Path.powH h k * HSH).toNat = _
    rw [mulK_succ, BitVec.toNat_mul, powH_mulK hh k]
    rfl

theorem grp_grp {h : Nat} (hh : h < 2 ^ 32) (m k : Nat) : Path.grp m h k = 16 * grp m h k := by
  unfold Path.grp grp
  rw [powH_mulK hh k]
  generalize mulK h k = p
  have e0 : p / 2 ^ 20 = p / 2 ^ 17 / 8 := by rw [Nat.div_div_eq_div_mul]
  rw [e0]
  generalize p / 2 ^ 17 = a
  have e : a % 2 ^ (m + 3) / 8 = a / 8 % 2 ^ m := by
    rw [Nat.pow_add, Nat.mul_comm, show (2 : Nat) ^ 3 = 8 from rfl, Nat.mod_mul_right_div_self]
  rw [← e]
  lia

/-- **Step `i` of `kr_far` is place `i` behind the first group.** -/
theorem farAt_place {X : XImg} {h : Nat} (hh : h < 2 ^ 32) (hord : ∃ c, X.ord = some c) (h4 : 4 ≤ X.lg) (i : Nat) :
    farAt X.lg h i = X.place h (Path.head X.turn X.lg h + i) := by
  obtain ⟨c, hord⟩ := hord
  show _ = Path.place X.ord X.lg h _
  rw [XImg.turn_of hord, hord]
  unfold farAt
  split
  · rename_i hi
    have e := Path.node_grp (c := c) (lg := X.lg) (h := h) h4 (k := i / 16) (r := i % 16) (by lia) (by lia)
    rw [show Path.head c X.lg h + 16 * (i / 16) + i % 16 = Path.head c X.lg h + i by lia] at e
    rw [e, grp_grp hh]
  · rename_i hi
    have e := Path.node_ring c X.lg h (i - 1024)
    rw [show Path.head c X.lg h + 1024 + (i - 1024) = Path.head c X.lg h + i by lia] at e
    rw [e, grp_grp hh]

theorem key_lo32 (X : XImg) (p : Nat) : key X.slots p = lo32 (X.slot p) := by
  show ((X.slot p).setWidth 32).toNat = X86WP.Heap.fld (X.slot p).toNat 0 32
  simp [X86WP.Heap.fld]

variable {X : XImg} {h i : Nat}

/-- `kr_far` ends at a step exactly where no other node stands. -/
theorem stop_iff (hh : h < 2 ^ 32) (hok : FarOK X) : Stop ⟨X.slots, X.lg, h⟩ i ↔ ¬ X.Other h (X.place h (Path.head X.turn X.lg h + i)) := by
  rw [XImg.not_other, ← farAt_place hh hok.ord hok.lg_pos]
  unfold Stop
  simp only [key_lo32]
  have hlt : farAt X.lg h i < X.n := far_lt hok.lg_pos h i
  constructor
  · rintro (h0 | h1)
    · exact .inl (Classical.byContradiction fun hc => hok.key _ hlt hc h0)
    · exact .inr h1
  · rintro (h0 | h1)
    · exact .inl (by rw [h0]; rfl)
    · exact .inr h1

/-- Some place of the table is empty. -/
theorem free_key (hok : FarOK X) : ∃ p, p < 2 ^ X.lg ∧ key X.slots p = 0 := by
  obtain ⟨p, hp, h0⟩ := hok.free
  exact ⟨p, hp, by rw [key_lo32, h0]; rfl⟩

/-- **The first step that `kr_far` ends at is the place where the walk stops.** -/
theorem stop_farAt (hh : h < 2 ^ 32) (hok : FarOK X) (hbh : X.Behind h) (hs : Stop ⟨X.slots, X.lg, h⟩ i) (hno : ∀ j, j < i → ¬ Stop ⟨X.slots, X.lg, h⟩ j) :
    farAt X.lg h i = X.stop h := by
  have hi : i < 1024 + X.n := by
    refine Classical.byContradiction fun hc => ?_
    obtain ⟨p, hp, h0⟩ := free_key hok
    obtain ⟨e, he, h1⟩ := Path.ring_surj (Path.grp X.lg h 64 + 16) hp
    refine hno (1024 + e) (by have : X.n = 2 ^ X.lg := rfl; lia) (.inl ?_)
    show key X.slots (farAt X.lg h (1024 + e)) = 0
    have e2 : farAt X.lg h (1024 + e) = p := by
      unfold farAt
      rw [ite_eq_right (by lia), Nat.add_sub_cancel_left, ← grp_grp hh]
      exact h1
    rw [e2]; exact h0
  rw [farAt_place hh hok.ord hok.lg_pos]
  exact (XImg.stop_far hbh hi (fun j hj => Classical.byContradiction fun hc => hno j hj ((stop_iff hh hok).mpr hc)) ((stop_iff hh hok).mp hs)).symm

/-! ## The doors -/

variable [XHost]

/-- The state behind a call of `kr_far` from `s` that came back in `s1`. -/
def leafAfter (s s1 : MachineData) : MachineData := { s with regs := { s.regs with rax := s1.regs.rax }, zmms := s1.zmms, status := s1.status, dmem := s1.dmem }

/-- **Behind the call of `kr_far`**: the answer's facts as a premise, the state said by the caller's own. -/
theorem leaf_back {x : Args} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s s1 : MachineData} {A B F : SepProp} (hdf : s.df = false)
    (h : (∃ i, Stop x i ∧ (∀ j, j < i → ¬ Stop x j) ∧ s1.regs.rax.toBitVec.toNat = 8 * farAt x.m x.h i) →
      wpS p Q E (leafAfter s s1) (Satisfies (A ∗ B ∗ (s.regs.r8.toBitVec ↦₆₄* x.ws) ∗ F))) :
    wpS p Q E (afterCall s s1) (Satisfies (A ∗ B ∗ krFarC.post x (callEntry s 0).noMem (afterCall s s1).noMem ∗ F)) := by
  intro m hm
  simp only [krFarC] at hm
  rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, sepConj_pure_left_comm] at hm
  obtain ⟨m0, hm0, hu⟩ := hm
  rw [pure_sepConj] at hm0
  obtain ⟨⟨hax, hr⟩, hm0⟩ := hm0
  have hm : m ⊨ _ := ⟨m0, hm0, hu⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hr
  simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hax e1 e2 e3 e4 e5 e6 e7 e8 hm
  have hst : afterCall s s1 = leafAfter s s1 := by simp only [afterCall, leafAfter, e1, e2, e3, e4, e5, e6, e7, e8, hdf]
  rw [hst]
  exact h hax m hm

inductive DCut | entry

/-- The one cut of a door: its label `l`. -/
def dcuts (l : String) (oB oM : BitVec 64) (x : FarArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts DCut where
  lab | .entry => l
  pre | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s
  mem | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 56#64) 56 ∗ (FarCells oB oM s.regs.r14.toBitVec x.X ∗ R))
  meas | .entry => fun _ => 1

omit [XHost] in
/-- The 40 bytes below a door's two pushes. -/
theorem room40 (r : BitVec 64) : memRegion (r - 56#64) 40 = (memRegion (r - 56#64) 24 ∗ memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) 8) := by
  rw [show (40 : Nat) = 24 + 16 from rfl, memRegion_split _ 24 16 (by decide), show r - 56#64 + BitVec.ofNat 64 24 = r - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split (r - 32#64) 8 8 (by decide), show r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

omit [XHost] in
/-- The reservation out of its five pieces. -/
theorem room56 (r a b : BitVec 64) : (memRegion (r - 56#64) 24 ∗ memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) 8 ∗ ((r - 16#64) ↦₆₄ a) ∗ ((r - 8#64) ↦₆₄ b)) ⊢ memRegion (r - 56#64) 56 := by
  rw [show (56 : Nat) = 40 + 16 from rfl, memRegion_split _ 40 16 (by decide), show r - 56#64 + BitVec.ofNat 64 40 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), room40,
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split (r - 16#64) 8 8 (by decide), show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  refine entails_trans (Q := memRegion (r - 56#64) 24 ∗ memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8)) ?_ (X86WP.Heap.Entails.of_eq (by ac_rfl))
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _))))

/-- **A door's return**, said by the state `s` at its label. -/
theorem door_ret {oB oM : BitVec 64} {x : FarArgs} {R : SepProp} {ra : Int64} {t s st : MachineData} {a b : BitVec 64} (hreg : s.regs = t.regs) (hk0 : Kept t s)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false) (hsaved : Kraken.X64.SysV.SavedRegs s st) (hkept : Kept s st)
    (hax : st.regs.rax.toBitVec.toNat = 8 * x.X.stop x.h) (hr : KrFarX.KeptR s st)
    (hm : st.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (s.regs.rsp.toBitVec - 56#64) 24 ∗ memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗
      ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ a) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ b)) ∗ (FarCells oB oM s.regs.r14.toBitVec x.X ∗ R)) :
    (farC oB oM).Outcome 56 x R ra t ⟨st, ra⟩ := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := hr
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsaved
  obtain ⟨k1, k2, k3, k4⟩ := hk0
  obtain ⟨j1, j2, j3, j4⟩ := hkept
  rw [hreg] at hrsp r1 r2 r3 r4 r5 r6 r7 r8 g1 g2 g3 g4 g5 g6 hm
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, ⟨g1, g2, g3, g4, g5, g6⟩, ?_⟩, ⟨j1.trans k1, j2.trans k2, j3.trans k3, j4.trans k4⟩, trivial⟩
  apply sysv_ret_mem (by lia)
  simp only [farC]
  exact SepProp.Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (room56 _ _ _) (sepConj_mono_left (SepProp.pure_intro ⟨hax, ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩⟩)))) hm

set_option maxHeartbeats 4000000 in
theorem r_t1m {k : Nat} (hk : XInfixAt doorT1M k) (hf : krFarC.Meets 24 (Kraken.Labels.label! "kr_far")) (x : FarArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hal : Kraken.X64.Stack.EntryAligned t) (hargs : (farC 1536#64 1544#64).args x t) (hacc : (farC 1536#64 1544#64).acc x t) (hstk : StackOK 56 t) :
    (dcuts "kr_far_t1m" 1536#64 1544#64 x R ra t).Region ((farC 1536#64 1544#64).Outcome 56 x R ra t) .entry := by
  xenter hk
  obtain ⟨hdi, hh, hok, hbh⟩ := hargs
  obtain ⟨hS, hM⟩ := hacc
  obtain ⟨hreg, hdf, hk0⟩ := hpre
  obtain ⟨hsr, hsw⟩ := hstk
  unfold Kraken.X64.Stack.EntryAligned at hal
  rw [← hreg] at hdi hS hsr hsw hal
  have hn : x.X.n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hok.lg_le
  have hn1 : x.X.n = 2 ^ x.X.lg := rfl
  simp only [FarCells]
  xrun hk
  rw [room40]
  xcallHe hf with (⟨x.X.slots, x.X.lg, x.h⟩ : Args) (frame := F)
  case hd => decide
  case hmem =>
    simp only [krFarC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show s.regs.rsp.toBitVec - 32#64 - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec - 56#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xent
  case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hacc => exact hM
  case hstk =>
    show StackAt 24 (s.regs.rsp.toBitVec - 24#64 - 8)
    rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact ⟨hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hsw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
  case hargs =>
    refine ⟨hdi, hh, hok.lg_pos, hok.lg_le, hok.len, ?_, free_key hok⟩
    show (BitVec.ofNat 64 ((x.X.n - 1) * 8)).toNat = (2 ^ x.X.lg - 1) * 8
    rw [BitVec.toNat_ofNat, ← hn1]
    lia
  case hend => intro _ _ _ hends _; exact hends.elim
  case hret =>
    intro s1 _
    refine leaf_back hdf (fun hax => ?_)
    obtain ⟨i, hs, hno, hax⟩ := hax
    rw [stop_farAt hh hok hbh hs hno] at hax
    simp only [leafAfter]
    xrun hk
    xend
    refine door_ret (a := s.regs.r9.toBitVec) (b := s.regs.r8.toBitVec) hreg hk0 rfl hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ hax ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
    simp only [FarCells]
    xsep hm

/-- **`kr_far_t1m` meets its contract** at every placement of this text of `kr_far.s`. -/
theorem kr_far_t1m_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.kr_far k) : (farC 1536#64 1544#64).Meets 56 (Kraken.Labels.label! "kr_far_t1m") := by
  have hf := kr_far_meets hk
  rw [← code_eq_text] at hk
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (dcuts "kr_far_t1m" 1536#64 1544#64 x R ra t).runs_label (fun | .entry => r_t1m hk.append_left.append_left.append_right hf x R ra t hal hargs hacc hstk) .entry rfl ⟨rfl, hdf, rfl, rfl, rfl, rfl⟩ hmem

set_option maxHeartbeats 4000000 in
theorem r_t2m {k : Nat} (hk : XInfixAt doorT2M k) (hf : krFarC.Meets 24 (Kraken.Labels.label! "kr_far")) (x : FarArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hal : Kraken.X64.Stack.EntryAligned t) (hargs : (farC 1496#64 1504#64).args x t) (hacc : (farC 1496#64 1504#64).acc x t) (hstk : StackOK 56 t) :
    (dcuts "kr_far_t2m" 1496#64 1504#64 x R ra t).Region ((farC 1496#64 1504#64).Outcome 56 x R ra t) .entry := by
  xenter hk
  obtain ⟨hdi, hh, hok, hbh⟩ := hargs
  obtain ⟨hS, hM⟩ := hacc
  obtain ⟨hreg, hdf, hk0⟩ := hpre
  obtain ⟨hsr, hsw⟩ := hstk
  unfold Kraken.X64.Stack.EntryAligned at hal
  rw [← hreg] at hdi hS hsr hsw hal
  have hn : x.X.n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hok.lg_le
  have hn1 : x.X.n = 2 ^ x.X.lg := rfl
  simp only [FarCells]
  xrun hk
  rw [room40]
  xcallHe hf with (⟨x.X.slots, x.X.lg, x.h⟩ : Args) (frame := F)
  case hd => decide
  case hmem =>
    simp only [krFarC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show s.regs.rsp.toBitVec - 32#64 - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec - 56#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xent
  case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hacc => exact hM
  case hstk =>
    show StackAt 24 (s.regs.rsp.toBitVec - 24#64 - 8)
    rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact ⟨hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hsw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
  case hargs =>
    refine ⟨hdi, hh, hok.lg_pos, hok.lg_le, hok.len, ?_, free_key hok⟩
    show (BitVec.ofNat 64 ((x.X.n - 1) * 8)).toNat = (2 ^ x.X.lg - 1) * 8
    rw [BitVec.toNat_ofNat, ← hn1]
    lia
  case hend => intro _ _ _ hends _; exact hends.elim
  case hret =>
    intro s1 _
    refine leaf_back hdf (fun hax => ?_)
    obtain ⟨i, hs, hno, hax⟩ := hax
    rw [stop_farAt hh hok hbh hs hno] at hax
    simp only [leafAfter]
    xrun hk
    xend
    refine door_ret (a := s.regs.r9.toBitVec) (b := s.regs.r8.toBitVec) hreg hk0 rfl hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ hax ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
    simp only [FarCells]
    xsep hm

/-- **`kr_far_t2m` meets its contract** at every placement of this text of `kr_far.s`. -/
theorem kr_far_t2m_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.kr_far k) : (farC 1496#64 1504#64).Meets 56 (Kraken.Labels.label! "kr_far_t2m") := by
  have hf := kr_far_meets hk
  rw [← code_eq_text] at hk
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (dcuts "kr_far_t2m" 1496#64 1504#64 x R ra t).runs_label (fun | .entry => r_t2m hk.append_left.append_right hf x R ra t hal hargs hacc hstk) .entry rfl ⟨rfl, hdf, rfl, rfl, rfl, rfl⟩ hmem

set_option maxHeartbeats 4000000 in
theorem r_x {k : Nat} (hk : XInfixAt doorX k) (hf : krFarC.Meets 24 (Kraken.Labels.label! "kr_far")) (x : FarArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hal : Kraken.X64.Stack.EntryAligned t) (hargs : (farC 880#64 560#64).args x t) (hacc : (farC 880#64 560#64).acc x t) (hstk : StackOK 56 t) :
    (dcuts "kr_far_x" 880#64 560#64 x R ra t).Region ((farC 880#64 560#64).Outcome 56 x R ra t) .entry := by
  xenter hk
  obtain ⟨hdi, hh, hok, hbh⟩ := hargs
  obtain ⟨hS, hM⟩ := hacc
  obtain ⟨hreg, hdf, hk0⟩ := hpre
  obtain ⟨hsr, hsw⟩ := hstk
  unfold Kraken.X64.Stack.EntryAligned at hal
  rw [← hreg] at hdi hS hsr hsw hal
  have hn : x.X.n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hok.lg_le
  have hn1 : x.X.n = 2 ^ x.X.lg := rfl
  simp only [FarCells]
  xrun hk
  rw [room40]
  xcallHe hf with (⟨x.X.slots, x.X.lg, x.h⟩ : Args) (frame := F)
  case hd => decide
  case hmem =>
    simp only [krFarC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show s.regs.rsp.toBitVec - 32#64 - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec - 56#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xent
  case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hacc => exact hM
  case hstk =>
    show StackAt 24 (s.regs.rsp.toBitVec - 24#64 - 8)
    rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact ⟨hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hsw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
  case hargs =>
    refine ⟨hdi, hh, hok.lg_pos, hok.lg_le, hok.len, ?_, free_key hok⟩
    show (BitVec.ofNat 64 ((x.X.n - 1) * 8)).toNat = (2 ^ x.X.lg - 1) * 8
    rw [BitVec.toNat_ofNat, ← hn1]
    lia
  case hend => intro _ _ _ hends _; exact hends.elim
  case hret =>
    intro s1 _
    refine leaf_back hdf (fun hax => ?_)
    obtain ⟨i, hs, hno, hax⟩ := hax
    rw [stop_farAt hh hok hbh hs hno] at hax
    simp only [leafAfter]
    xrun hk
    xend
    refine door_ret (a := s.regs.r9.toBitVec) (b := s.regs.r8.toBitVec) hreg hk0 rfl hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ hax ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
    simp only [FarCells]
    xsep hm

/-- **`kr_far_x` meets its contract** at every placement of this text of `kr_far.s`. -/
theorem kr_far_x_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.kr_far k) : (farC 880#64 560#64).Meets 56 (Kraken.Labels.label! "kr_far_x") := by
  have hf := kr_far_meets hk
  rw [← code_eq_text] at hk
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (dcuts "kr_far_x" 880#64 560#64 x R ra t).runs_label (fun | .entry => r_x hk.append_right hf x R ra t hal hargs hacc hstk) .entry rfl ⟨rfl, hdf, rfl, rfl, rfl, rfl⟩ hmem

end ConLecheX86.F2.Prove.Kept.KrFar
