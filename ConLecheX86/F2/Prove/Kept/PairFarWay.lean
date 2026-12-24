import ConLecheX86.F2.Prove.Kept.PairFarWords

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Kept.Keep ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Store (HC HCK foldW)

namespace ConLecheX86.F2.Prove.Kept.PairFar

open ConLecheX86.F2.Prove.Kept.PairHome

variable [XHost]

/-! ## The cuts -/

inductive WCut | entry | home (i : Nat) | look (d : Nat) | next (d : Nat) | ret (d : Nat)

/-- What holds of the registers everywhere behind the pushes. -/
def WRegs (x : WayArgs) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 16#64 ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rcx = t.regs.rcx ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9 ∧ s.regs.r10 = t.regs.r10 ∧ s.regs.rsi.toBitVec = x.h.base ∧
  wayC.args x t ∧ wayC.acc x t ∧ StackOK 16 t

/-- A walk at the place `d`. -/
def WAt (x : WayArgs) (d : Nat) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec.toNat = 16 * way hLg x.k d ∧ s.regs.rdi.toBitVec.toNat = homeNo d ∧ s.regs.r11.toBitVec.toNat = leftNo d

def wcuts (x : WayArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts WCut where
  lab | .entry => "pm_way" | .home _ => "pm_way__home" | .look _ => "pm_way__look" | .next _ => "pm_way__next" | .ret _ => "pm_way__ret"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧ wayC.args x t ∧ wayC.acc x t ∧ StackOK 16 t
    | .home i => fun s => WRegs x t s ∧ s.regs.rdi.toBitVec.toNat = i ∧ 1 ≤ i ∧ i ≤ 65 ∧ At x.h.tab (way hLg) x.k (8 * i)
    | .look d => fun s => WRegs x t s ∧ WAt x d s ∧ At x.h.tab (way hLg) x.k d
    | .next d => fun s => WRegs x t s ∧ WAt x d s ∧ At x.h.tab (way hLg) x.k (d + 1)
    | .ret d => fun s => WRegs x t s ∧ s.regs.rax.toBitVec.toNat = 16 * way hLg x.k d ∧ WayEnd x.h x.k d
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 16 ∗ (HCells s.regs.r14.toBitVec x.h ∗ R))
    | _ => fun s => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rsi.toBitVec) ∗ (HCells s.regs.r14.toBitVec x.h ∗ R))
  meas
    | .entry => fun _ => 8 * wLen + 100
    | .home i => fun _ => 8 * (wLen - 8 * i) + 3
    | .look d => fun _ => 8 * (wLen - d) + 2
    | .next d => fun _ => 8 * (wLen - d) + 1
    | .ret _ => fun _ => 0

structure LookF (x : WayArgs) (d : Nat) (s : MachineData) : Prop where
  num : (BitVec.setWidth 32 (x.h.ws.getD ((s.regs.rax.toBitVec.toNat + 12) / 8) 0#64 >>> (8 * ((s.regs.rax.toBitVec.toNat + 12) % 8)))).toNat = stamp (x.h.word1 x.k d)
  key : x.h.ws.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = x.h.word0 x.k d
  tag : (BitVec.setWidth 8 (x.h.ws.getD ((s.regs.rax.toBitVec.toNat + 9) / 8) 0#64 >>> (8 * ((s.regs.rax.toBitVec.toNat + 9) % 8)))).toNat = (x.h.word1 x.k d).toNat / 2 ^ 8 % 2 ^ 8
  r9 : (BitVec.setWidth 32 s.regs.r9.toBitVec).toNat = x.h.num
  cl : (BitVec.setWidth 8 s.regs.rcx.toBitVec).toNat = x.k.2
  r8 : s.regs.r8.toBitVec = keyW x.k.1.1 x.k.1.2

structure HomeF (x : WayArgs) (i : Nat) (s : MachineData) : Prop where
  word : ((((s.regs.r8.toBitVec + s.regs.rdi.toBitVec) * 18446744072069020081#64 ^^^ ((s.regs.r8.toBitVec + s.regs.rdi.toBitVec) * 18446744072069020081#64) >>> 32) *
    11400714819323198485#64) >>> 36 &&& 18446744073709551600#64).toNat = 16 * hash 24 x.k i
  way : way 24 x.k (8 * i) = hash 24 x.k i

structure NextF (x : WayArgs) (d : Nat) (s : MachineData) : Prop where
  lt : d + 1 < wLen
  word : (s.regs.rax.toBitVec + 16#64 &&& 268435440#64).toNat = 16 * ((way 24 x.k d + 1) % 2 ^ 24)
  pos : 0 < leftNo d
  l32 : leftNo d < 2 ^ 32
  h66 : homeNo d ≤ 66
  r11 : (BitVec.setWidth 32 s.regs.r11.toBitVec).toNat = leftNo d
  di : (BitVec.setWidth 32 s.regs.rdi.toBitVec + 1#32).toNat = homeNo d + 1

set_option maxHeartbeats 4000000 in
theorem w_entry {k : Nat} (hk : XInfixAt codeW k) (x : WayArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (wcuts x R ra t).Region (wayC.Outcome 16 x R ra t) .entry := by
  xenter hk
  obtain ⟨hreg, hdf, hkept, hargs, hacc, hstk⟩ := hpre
  obtain ⟨hrel, hkey, hr8, hr9, hcl⟩ := id hargs
  obtain ⟨hS, hM⟩ := id hacc
  obtain ⟨hsr, hsw⟩ := id hstk
  rw [← hreg] at hS hsr hsw hr8
  simp only [HCells]
  have hx := near_word (tag := x.k.2) (first_word hkey.1 hkey.2.1)
  rw [← hr8] at hx
  xrun hk
  xcut (.look 0)
  · refine ⟨⟨?_, ?_, hdf, hkept, ?_, ?_, ?_, ?_, ?_, rfl, hargs, hacc, hstk⟩, ⟨?_, rfl, rfl⟩, at_zero _ _ _⟩
    · show s.regs.rsp.toBitVec - 16#64 = _; rw [hreg]
    · exact hreg ▸ (⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ : Kraken.X64.SysV.SavedRegs s s)
    all_goals first | (rw [← hreg]; done) | skip
    show _ = 16 * way 24 x.k 0
    rw [way_zero]; exact hx
  · rw [← hreg]
    simp only [HCells]
    xsep hm
  · show 8 * (wLen - 0) + 2 < 8 * wLen + 100
    lia

set_option maxHeartbeats 4000000 in
theorem w_home {k : Nat} (hk : XInfixAt codeW k) (x : WayArgs) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) :
    (wcuts x R ra t).Region (wayC.Outcome 16 x R ra t) (.home i) := by
  xenter hk
  obtain ⟨hw, hdi, hi1, hi2, hat⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hcx, hdx, h8, h9, h10, hsi, hargs, hacc, hstk⟩ := hw
  have hf : HomeF x i s := by
    obtain ⟨n, hn⟩ : ∃ n, 8 * i = n + 1 := ⟨8 * i - 1, by lia⟩
    have hdi' : s.regs.rdi.toBitVec = BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq; rw [hdi, BitVec.toNat_ofNat]; lia
    have hr8 : s.regs.r8.toBitVec = keyW x.k.1.1 x.k.1.2 := by rw [h8]; exact hargs.2.2.1
    refine ⟨?_, ?_⟩
    · rw [hr8]; exact hash_word (k := x.k) (fold_word (keyW x.k.1.1 x.k.1.2) s.regs.rdi.toBitVec i hdi')
    · rw [hn, way_far (by decide) (by lia) (by lia), show (n + 1) / 8 = i by lia]
  xrun hk
  obtain ⟨hword, hway⟩ := hf
  obtain ⟨W, hW⟩ : ∃ W : BitVec 64, ((((s.regs.r8.toBitVec + s.regs.rdi.toBitVec) * 18446744072069020081#64 ^^^ ((s.regs.r8.toBitVec + s.regs.rdi.toBitVec) * 18446744072069020081#64) >>> 32) *
    11400714819323198485#64) >>> 36 &&& 18446744073709551600#64) = W := ⟨_, rfl⟩
  rw [hW] at hword ⊢
  xcut (.look (8 * i))
  · refine ⟨⟨hsp, hsaved, hdf, hkept, hcx, hdx, h8, h9, h10, hsi, hargs, hacc, hstk⟩, ⟨?_, ?_, ?_⟩, hat⟩
    · show _ = 16 * way 24 x.k (8 * i)
      rw [hway]; exact hword
    · show s.regs.rdi.toBitVec.toNat = homeNo (8 * i)
      unfold homeNo; rw [ite_eq_left (by lia), hdi]; lia
    · show 8 = leftNo (8 * i)
      unfold leftNo; rw [ite_eq_left (by lia)]; lia
  · xsep hm
  · show 8 * (wLen - 8 * i) + 2 < 8 * (wLen - 8 * i) + 3
    lia

set_option maxHeartbeats 4000000 in
theorem w_look {k : Nat} (hk : XInfixAt codeW k) (x : WayArgs) (R : SepProp) (ra : Int64) (t : MachineData) (d : Nat) :
    (wcuts x R ra t).Region (wayC.Outcome 16 x R ra t) (.look d) := by
  xenter hk
  obtain ⟨hw, hwat, hat⟩ := hpre
  have hax := hwat.1
  obtain ⟨hsp, hsaved, hdf, hkept, hcx, hdx, h8, h9, h10, hsi, hargs, hacc, hstk⟩ := id hw
  obtain ⟨hrel, hkey, hr8, hr9, hcl⟩ := id hargs
  obtain ⟨hS, hM⟩ := id hacc
  have hT : RdOK x.h.base (8 * x.h.ws.length) := RdOK.of_wr hM
  have hwl := hrel.way_lt x.k d
  have hwr := hrel.wrap
  have hf : LookF x d s := ⟨load_num hax, load_key hax, load_tag hax, by rw [h9, hr9]; exact num32 hrel.num_lt, by rw [hcx, BitVec.toNat_setWidth]; exact hcl, by rw [h8]; exact hr8⟩
  simp only [HCells]
  rw [← hsi] at hT hwr ⊢
  xrun hk
  ·
    have h1 := ne_of_beq (show (BitVec.setWidth 32 _ == _) = false by assumption)
    rw [hf.num, hf.r9] at h1
    xcut (.ret d)
    · exact ⟨hw, hax, hat, fun h => absurd h h1⟩
    · simp only [HCells]; rw [hsi] at hm; xsep hm
    · show 0 < 8 * (wLen - d) + 2
      lia
  ·
    have h1 := congrArg BitVec.toNat (show BitVec.setWidth 32 _ = _ by assumption)
    have h2 := ne_of_beq (show (x.h.ws.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 == _) = false by assumption)
    rw [hf.num, hf.r9] at h1
    rw [hf.key, hf.r8] at h2
    xcut (.next d)
    · exact ⟨hw, hwat, hrel.next hat h1 (.inl fun e => h2 (congrArg BitVec.toNat e))⟩
    · simp only [HCells]; rw [hsi] at hm; xsep hm
    · show 8 * (wLen - d) + 1 < 8 * (wLen - d) + 2
      lia
  ·
    have h3 := congrArg BitVec.toNat (show BitVec.setWidth 8 _ = _ by assumption)
    have h2 : x.h.ws.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = s.regs.r8.toBitVec := by assumption
    rw [hf.tag, hf.cl] at h3
    rw [hf.key, hf.r8] at h2
    xcut (.ret d)
    · exact ⟨hw, hax, hat, fun _ => ⟨h2, h3⟩⟩
    · simp only [HCells]; rw [hsi] at hm; xsep hm
    · show 0 < 8 * (wLen - d) + 2
      lia
  ·
    have h1 := congrArg BitVec.toNat (show BitVec.setWidth 32 _ = _ by assumption)
    have h3 := ne_of_beq (show (BitVec.setWidth 8 _ == _) = false by assumption)
    rw [hf.num, hf.r9] at h1
    rw [hf.tag, hf.cl] at h3
    xcut (.next d)
    · exact ⟨hw, hwat, hrel.next hat h1 (.inr h3)⟩
    · simp only [HCells]; rw [hsi] at hm; xsep hm
    · show 8 * (wLen - d) + 1 < 8 * (wLen - d) + 2
      lia

set_option maxHeartbeats 4000000 in
theorem w_next {k : Nat} (hk : XInfixAt codeW k) (x : WayArgs) (R : SepProp) (ra : Int64) (t : MachineData) (d : Nat) :
    (wcuts x R ra t).Region (wayC.Outcome 16 x R ra t) (.next d) := by
  xenter hk
  obtain ⟨hw, ⟨hax, hdi, h11⟩, hat⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hcx, hdx, h8, h9, h10, hsi, hargs, hacc, hstk⟩ := hw
  have hf : NextF x d s := by
    have hlt : d + 1 < wLen := hargs.1.at_lt hat
    have hl32 : leftNo d < 2 ^ 32 := by unfold leftNo; split <;> lia
    have hh32 : homeNo d ≤ 66 := by unfold homeNo; split <;> lia
    exact ⟨hlt, next_word hax ((way_ok 24).lt x.k d), leftNo_pos (Nat.lt_of_succ_lt hlt), hl32, hh32, by rw [BitVec.toNat_setWidth, h11, Nat.mod_eq_of_lt hl32],
      by rw [BitVec.toNat_add, BitVec.toNat_setWidth, hdi, BitVec.toNat_ofNat]; lia⟩
  xrun hk
  ·
    obtain ⟨hlt, hx, hpos, hl32, hh32, h11', hdi'⟩ := hf
    have h1 := ne_of_beq (show (BitVec.setWidth 32 s.regs.r11.toBitVec == 1#32) = false by assumption)
    rw [h11'] at h1
    obtain ⟨e1, e2, e3⟩ := step_on hlt h1
    xcut (.look (d + 1))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hcx, hdx, h8, h9, h10, hsi, hargs, hacc, hstk⟩, ⟨?_, ?_, ?_⟩, hat⟩
      · show _ = 16 * way 24 x.k (d + 1)
        rw [way_on e3]; exact hx
      · rw [e2]; exact hdi
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r11.toBitVec - 1#32)).toNat = leftNo (d + 1)
        rw [e1, BitVec.toNat_setWidth, BitVec.toNat_sub, h11', show (1#32).toNat = 1 from rfl]; lia
    · xsep hm
    · show 8 * (wLen - (d + 1)) + 2 < 8 * (wLen - d) + 1
      lia
  ·
    obtain ⟨hlt, hx, hpos, hl32, hh32, h11', hdi'⟩ := hf
    have h1 := congrArg BitVec.toNat (show BitVec.setWidth 32 s.regs.r11.toBitVec = 1#32 by assumption)
    rw [h11'] at h1
    obtain ⟨e1, e2, e3⟩ := step_home hlt h1
    have h2 : (BitVec.setWidth 32 s.regs.rdi.toBitVec + 1#32).ult 66#32 = true := by assumption
    simp only [BitVec.ult, hdi', show (66#32).toNat = 66 from rfl, decide_eq_true_eq] at h2
    xcut (.home (homeNo d + 1))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hcx, hdx, h8, h9, h10, hsi, hargs, hacc, hstk⟩, ?_, trivial, by lia, ?_⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec + 1#32)).toNat = homeNo d + 1
        rw [BitVec.toNat_setWidth, hdi']; lia
      · rw [e3, show 8 * ((d + 1) / 8) = d + 1 by lia]; exact hat
    · xsep hm
    · show 8 * (wLen - 8 * (homeNo d + 1)) + 3 < 8 * (wLen - d) + 1
      lia
  ·
    obtain ⟨hlt, hx, hpos, hl32, hh32, h11', hdi'⟩ := hf
    have h1 := congrArg BitVec.toNat (show BitVec.setWidth 32 s.regs.r11.toBitVec = 1#32 by assumption)
    rw [h11'] at h1
    obtain ⟨e1, e2, e3⟩ := step_home hlt h1
    have h2 : (BitVec.setWidth 32 s.regs.rdi.toBitVec + 1#32).ult 66#32 = false := by assumption
    simp only [BitVec.ult, hdi', show (66#32).toNat = 66 from rfl, decide_eq_false_iff_not] at h2
    have hd : d = 527 := by lia
    xcut (.look (d + 1))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hcx, hdx, h8, h9, h10, hsi, hargs, hacc, hstk⟩, ⟨?_, ?_, ?_⟩, hat⟩
      · show _ = 16 * way 24 x.k (d + 1)
        rw [way_on (.inr (by lia))]; exact hx
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec + 1#32)).toNat = homeNo (d + 1)
        rw [BitVec.toNat_setWidth, hdi', hd]; rfl
      · rw [hd]; rfl
    · xsep hm
    · show 8 * (wLen - (d + 1)) + 2 < 8 * (wLen - d) + 1
      lia

set_option maxHeartbeats 4000000 in
theorem w_ret {k : Nat} (hk : XInfixAt codeW k) (x : WayArgs) (R : SepProp) (ra : Int64) (t : MachineData) (d : Nat) :
    (wcuts x R ra t).Region (wayC.Outcome 16 x R ra t) (.ret d) := by
  xenter hk
  obtain ⟨hw, hax, hend⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hcx, hdx, h8, h9, h10, hsi, hargs, hacc, hstk⟩ := hw
  obtain ⟨hsr, hsw⟩ := id hstk
  have e16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec := hsp.symm
  have e8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 16#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hr0 : RdOK s.regs.rsp.toBitVec 24 := by
    rw [hsp]
    exact hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  rw [e16, e8, e0]
  xrun hk
  xend
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsaved
  refine Or.inl ⟨rfl, ⟨?_, hdf, ⟨g1, g2, g3, g4, g5, g6⟩, ?_⟩, hkept, ⟨⟨d, hend, ?_⟩, hcx, hdx, rfl, rfl, h8, h9, h10⟩⟩
  · show s.regs.rsp.toBitVec + 24#64 = t.regs.rsp.toBitVec + 8#64
    rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · apply sysv_ret_mem (by lia)
    rw [e0, show s.regs.rsp.toBitVec + 16#64 - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
    show m ⊨ _ ∗ _ ∗ (HCells t.regs.r14.toBitVec x.h ∗ R)
    rw [← g5]
    refine SepProp.Satisfies.mono ?_ hm
    refine entails_trans (Q := (memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 8#64) 8 ∗ memRegion s.regs.rsp.toBitVec 8 ∗ (HCells s.regs.r14.toBitVec x.h ∗ R)))
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))) (X86WP.Heap.Entails.of_eq ?_)
    show _ = memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗ (memRegion s.regs.rsp.toBitVec 8 ∗ memRegion (s.regs.rsp.toBitVec + 8#64) 8) ∗ (HCells s.regs.r14.toBitVec x.h ∗ R)
    ac_rfl
  · show s.regs.rsi.toBitVec + s.regs.rax.toBitVec = _
    rw [hsi]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [hax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have : way hLg x.k d < 2 ^ 24 := (way_ok 24).lt x.k d
    lia

/-- **`pm_way` meets its contract.** -/
theorem pm_way_code {k : Nat} (hk : XInfixAt codeW k) : wayC.Meets 16 (Kraken.Labels.label! "pm_way") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (wcuts x R ra t).runs_label
    (fun | .entry => w_entry hk x R ra t | .home i => w_home hk x R ra t i | .look d => w_look hk x R ra t d | .next d => w_next hk x R ra t d | .ret d => w_ret hk x R ra t d)
    .entry rfl ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk⟩ hmem

end ConLecheX86.F2.Prove.Kept.PairFar
