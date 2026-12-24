import ConLecheX86.F2.Prove.F0.EntryLayoutX
import ConLecheX86.Hand.PinTie.KRfl

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (at' cellsAt cellsAt_append)
open ConLecheX86.F2.Prove.F0.LayoutMap (ofL)
open ConLecheX86.F2.Prove.F0.LayoutJoinM
open ConLecheX86.F2.Prove.F0.EntryLayoutX (ent_eq cells_pick any_absorb)

namespace ConLecheX86.F2.Prove.F0.WkEntry

def b0 : Program := ⸨prog|
wk_entry:
  subq $8, %rsp
  callq entry_layout_x
  addq $8, %rsp
  movq 1216(%r14), %rcx
  subq $16777216, %rcx
  movq %rcx, 96(%r14)
  movabsq $9223372036586340352, %rcx
  movq %rcx, 3976(%r14)
  cmpq $0, 2184(%r14)
  jne wk_entry__small
  movq $1, 96(%r14)
  movq $0, 3976(%r14)⸩

def b1 : Program := ⸨prog|
wk_entry__small:
  retq⸩

def code : Program := b0 ++ b1

/-! ## The lists -/

#kernel_rfl top_filter_fn (fun (M : LayoutMap.LMap) (W : BitVec 64) (inl L : Nat) => (writesXM M W inl L).filter (fun x => decide (x.1 = S_STACK_TOP)))
  (fun (M : LayoutMap.LMap) (W : BitVec 64) (_ _ : Nat) => [(S_STACK_TOP, at' W M.stackHi)])

theorem top_mem (M : LayoutMap.LMap) (W : BitVec 64) (inl L : Nat) : (S_STACK_TOP, at' W M.stackHi) ∈ writesXM M W inl L := by
  have h : (S_STACK_TOP, at' W M.stackHi) ∈ (writesXM M W inl L).filter (fun x => decide (x.1 = S_STACK_TOP)) := by
    rw [show (writesXM M W inl L).filter (fun x => decide (x.1 = S_STACK_TOP)) = [(S_STACK_TOP, at' W M.stackHi)] from congrFun (congrFun (congrFun (congrFun top_filter_fn M) W) inl) L]
    exact List.mem_cons_self
  exact (List.mem_filter.mp h).1

theorem small_mem (M : LayoutMap.LMap) (W : BitVec 64) (inl L : Nat) :
    (S_SMALL, BitVec.ofNat 64 (if W_END ≤ L then 0 else 1)) ∈ (writesXM M W inl L).erase (S_STACK_TOP, at' W M.stackHi) := by
  refine (List.mem_erase_of_ne fun e => ?_).mpr ?_
  · exact absurd (congrArg Prod.fst e) (show S_SMALL ≠ S_STACK_TOP by decide)
  · have h := EntryLayoutX.small_mem M W inl L
    unfold writesXM writesJoinB
    unfold writesBaseM at h
    generalize writesBaseB M W inl L = l at h ⊢
    exact (List.mem_append.mp h).elim (fun h => List.mem_append_left _ (List.mem_append_left _ h)) fun h => List.mem_append_right _ h

def PostRest (S : BitVec 64) (x : Args2) : SepProp :=
  readCells S x.toArgs ∗ cellsAt S (((writesXM (ofL x.L) x.W x.inl x.L).erase (S_STACK_TOP, at' x.W (ofL x.L).stackHi)).erase (S_SMALL, BitVec.ofNat 64 (if W_END ≤ x.L then 0 else 1))) ∗
    u32At S S_OVL_GEN (BitVec.ofNat 32 1) ∗ u32At S S_HSAT (BitVec.ofNat 32 HEIGHT_FIELD) ∗ b1Cell x 0#32

theorem swap3 (A V V2 E U : SepProp) : A ∗ ((V ∗ (V2 ∗ E)) ∗ U) = V ∗ (V2 ∗ (A ∗ (E ∗ U))) := by ac_rfl

theorem post_eq [XHost] (x : Args2) (a b : MachineData) : entryLayoutXJoinC.post x a b =
    ((a.regs.r14.toBitVec + 1216#64) ↦₆₄ at' x.W (ofL x.L).stackHi) ∗ (((a.regs.r14.toBitVec + 2184#64) ↦₆₄ BitVec.ofNat 64 (if W_END ≤ x.L then 0 else 1)) ∗ PostRest a.regs.r14.toBitVec x) := by
  show readCells _ _ ∗ cellsAt _ (writesXM (ofL x.L) x.W x.inl x.L) ∗ _ = _
  rw [cells_pick _ (top_mem (ofL x.L) x.W x.inl x.L), cells_pick _ (small_mem (ofL x.L) x.W x.inl x.L)]
  unfold PostRest
  exact swap3 _ _ _ _ _

theorem mark_eq (L : Nat) (W : BitVec 64) : markOf (ofL L) W = if W_END ≤ L then 1#64 else at' W (ofL L).stackHi - 16777216#64 := by
  unfold markOf ofL
  split
  · rfl
  · exact ite_eq_right (show W_STACK_HI_SM ≠ W_STACK_HI by decide)

theorem spent_eq (L : Nat) : spentOf (ofL L) = if W_END ≤ L then 0#64 else 9223372036586340352#64 := by
  unfold spentOf ofL
  split
  · rfl
  · exact ite_eq_right (show W_STACK_HI_SM ≠ W_STACK_HI by decide)

theorem swap4 (A C O P U : SepProp) : A ∗ ((C ∗ (O ∗ (P ∗ emp))) ∗ U) = (A ∗ (C ∗ U)) ∗ (O ∗ P) := by rw [sepConj_emp]; ac_rfl

theorem offs_join : offsJoinM = offsXM ++ [96, 3976] := by
  unfold offsJoinM writesJoinM offsXM
  rw [List.map_append]
  rfl

theorem pre_join [XHost] (x : Args2) (t : MachineData) : entryLayoutJoinC.pre x t = entryLayoutXJoinC.pre x t ∗ (((t.regs.r14.toBitVec + 96#64) ↦₆₄ x.old 96) ∗ ((t.regs.r14.toBitVec + 3976#64) ↦₆₄ x.old 3976)) := by
  simp only [entryLayoutJoinC, entryLayoutXJoinC]
  rw [offs_join, List.map_append, cellsAt_append]
  exact swap4 _ _ _ _ _

theorem post_join [XHost] (x : Args2) (t s : MachineData) : entryLayoutJoinC.post x t s =
    entryLayoutXJoinC.post x t s ∗ (((t.regs.r14.toBitVec + 96#64) ↦₆₄ markOf (ofL x.L) x.W) ∗ ((t.regs.r14.toBitVec + 3976#64) ↦₆₄ spentOf (ofL x.L))) := by
  simp only [entryLayoutJoinC, entryLayoutXJoinC, writesJoinM]
  rw [cellsAt_append]
  exact swap4 _ _ _ _ _

theorem pre_r14 [XHost] (x : Args2) {a b : MachineData} (h : a.regs.r14 = b.regs.r14) : entryLayoutXJoinC.pre x a = entryLayoutXJoinC.pre x b := by
  have e : a.regs.r14.toBitVec = b.regs.r14.toBitVec := by rw [h]
  show readCells a.regs.r14.toBitVec x.toArgs ∗ cellsAt a.regs.r14.toBitVec _ ∗ u32At a.regs.r14.toBitVec S_OVL_GEN _ ∗ u32At a.regs.r14.toBitVec S_HSAT _ ∗ _ = _
  rw [e]
  rfl

/-! ## The proof -/

variable [XHost]

inductive Cut where
  | entry | small

def cuts (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "wk_entry" | .small => "wk_entry__small"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ s.noMem = t.noMem ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ entryLayoutJoinC.args x s ∧ entryLayoutJoinC.acc x s ∧ StackAt 32 s.regs.rsp.toBitVec
    | .small => fun s => s.regs.rsp = t.regs.rsp ∧ s.df = false ∧ Kraken.X64.SysV.SavedRegs t s ∧ Kept t s ∧ W_SMALL_MIN ≤ x.L ∧ RdOK t.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 32) 32 ∗ (entryLayoutJoinC.pre x t.noMem ∗ R))
    | .small => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 32) 32 ∗ (entryLayoutJoinC.post x t t ∗ R))
  meas | .entry => fun _ => 1 | .small => fun _ => 0

omit [XHost] in
theorem stack_split (p : BitVec 64) : memRegion (p - 32#64) 32 = memRegion (p - 32#64) 16 ∗ (memRegion (p - 16#64) 8 ∗ memRegion (p - 8#64) 8) := by
  have h1 : memRegion (p - 32#64) 32 = memRegion (p - 32#64) 16 ∗ memRegion (p - 32#64 + BitVec.ofNat 64 16) 16 := memRegion_split _ 16 16 (by decide)
  have h2 : memRegion (p - 16#64) 16 = memRegion (p - 16#64) 8 ∗ memRegion (p - 16#64 + BitVec.ofNat 64 8) 8 := memRegion_split _ 8 8 (by decide)
  rw [show p - 32#64 + BitVec.ofNat 64 16 = p - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), h2, show p - 16#64 + BitVec.ofNat 64 8 = p - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h1
  exact h1

set_option maxHeartbeats 3976000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (hx : entryLayoutXJoinC.Meets 16 (Kraken.Labels.label! "entry_layout_x")) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (entryLayoutJoinC.Outcome 32 x R ra t) .entry := by
  xenter hk
  obtain ⟨hreg, hdf, hnm, hal, hargs, hacc, hstk⟩ := hpre
  have hwS : WrOK s.regs.r14.toBitVec 4096 := hacc.1
  have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := by
    have h := hstk.2.sub 16 8 (by lia)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 32 + BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
  have h14 : s.regs.r14 = t.regs.r14 := congrArg (·.r14) hreg
  rw [show BitVec.ofNat 64 32 = 32#64 from rfl, stack_split, pre_join]
  xstep 2
  xcallHe hx with x (frame := F)
  case F => exact (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (((t.regs.r14.toBitVec + 96#64) ↦₆₄ x.old 96) ∗ ((t.regs.r14.toBitVec + 3976#64) ↦₆₄ x.old 3976)) ∗ R
  case hd => lia
  case hmem =>
    refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (ent_eq (pre_r14 x (a := t.noMem) h14.symm)))))
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - 8#64 - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64 - 8#64 - BitVec.ofNat 64 16) 16 ∗ (_ ∗ ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (((t.regs.r14.toBitVec + 96#64) ↦₆₄ x.old 96) ∗ ((t.regs.r14.toBitVec + 3976#64) ↦₆₄ x.old 3976)) ∗ R))
    rw [show s.regs.rsp.toBitVec - 8#64 - 8#64 - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show s.regs.rsp.toBitVec - 8#64 - 8#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    refine ent_eq ?_
    ac_rfl
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs => exact hargs
  case hacc => exact hacc
  case hstk =>
    show StackAt 16 (s.regs.rsp.toBitVec - 8#64 - 8#64)
    have e : s.regs.rsp.toBitVec - 8#64 - 8#64 - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - BitVec.ofNat 64 32 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    unfold StackAt at hstk ⊢
    rw [e]
    exact ⟨hstk.1.within (by rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 32 - (s.regs.rsp.toBitVec - BitVec.ofNat 64 32) = 0#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide), fun j hj => hstk.2 j (by lia)⟩
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨⟨ha, e14, e15, edf, hk'⟩, hL⟩ := hends
    refine Runs.done (Or.inl (Or.inr ⟨⟨⟨ha, e14.trans h14, e15.trans (congrArg (·.r15) hreg), edf, ?_⟩, hL⟩, ?_⟩))
    · exact hk'
    · exact any_absorb (any_absorb (any_absorb hm'))
  case hret =>
    intro s' hres
    rw [post_eq]
    have hsv : ∀ q : MachineData, q.regs.rbx = s.regs.rbx → q.regs.rbp = s.regs.rbp → q.regs.r12 = s.regs.r12 → q.regs.r13 = s.regs.r13 →
        q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 → Kraken.X64.SysV.SavedRegs t q := by
      intro q h1 h2 h3 h4 h5 h6
      rw [hreg] at h1 h2 h3 h4 h5 h6
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    have hR0 : RdOK s.regs.rsp.toBitVec 8 := hstk.1.within (by rw [show s.regs.rsp.toBitVec - (s.regs.rsp.toBitVec - BitVec.ofNat 64 32) = 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
    have hsp : s.regs.rsp = t.regs.rsp := congrArg (·.rsp) hreg
    have hmk := mark_eq x.L x.W
    have hac := spent_eq x.L
    rw [← h14]
    xrun hk
    all_goals
      rename_i hz
      xcut .small
      case pre => exact ⟨hsp, rfl, hsv _ rfl rfl rfl rfl rfl rfl, ⟨rfl, rfl, rfl, rfl⟩, hres, hsp ▸ hR0⟩
      case mem =>
        rw [show BitVec.ofNat 64 32 = 32#64 from rfl, stack_split, post_join, post_eq, hmk, hac, ← h14]
        by_cases hL : W_END ≤ x.L
        · first
          | (exfalso; simp [hL] at hz; done)
          | (simp only [ite_eq_left hL] at hm ⊢
             xsep hm)
        · first
          | (exfalso; simp [hL] at hz; done)
          | (simp only [ite_eq_right hL] at hm ⊢
             xsep hm)
      all_goals decide

theorem r_small {k : Nat} (hk : XInfixAt code k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (entryLayoutJoinC.Outcome 32 x R ra t) .small := by
  xenter hk
  obtain ⟨hsp, hdf, hsv, hkept, hL, hR0⟩ := hpre
  rw [← hsp] at hR0
  xrun hk
  xend
  refine Or.inl ⟨rfl, ⟨by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]; rfl, hdf, hsv, ?_⟩, hkept, hL⟩
  apply sysv_ret_mem (by decide)
  refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
  rw [← hsp]
  exact hm

theorem wk_entry_meets {k : Nat} (hk : XInfixAt code k) (hx : entryLayoutXJoinC.Meets 16 (Kraken.Labels.label! "entry_layout_x")) :
    entryLayoutJoinC.Meets 32 (Kraken.Labels.label! "wk_entry") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk hx x R ra t | .small => r_small hk x R ra t) .entry rfl ⟨rfl, hdf, rfl, hal, hargs, hacc, hstk⟩ hmem

end ConLecheX86.F2.Prove.F0.WkEntry
