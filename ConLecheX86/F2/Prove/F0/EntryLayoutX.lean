import ConLecheX86.F2.Prove.F0.LayoutJoinM
import ConLecheX86.Prove.F0.LayoutCells
import ConLecheX86.Prove.Env.InstallV
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (cellsAt)
open ConLecheX86.F2.Prove.F0.LayoutMap (ofL)
open ConLecheX86.F2.Prove.F0.LayoutJoinM

namespace ConLecheX86.F2.Prove.F0.EntryLayoutX

/-! ## The text -/

def b0 : Program := ⸨prog|
entry_layout_x:
  subq $8, %rsp
  callq entry_layout
  addq $8, %rsp
  movabsq $6979325952, %rax
  cmpq $0, 2184(%r14)
  jne entry_layout_x__put
  movabsq $184952029184, %rax⸩

def b1 : Program := ⸨prog|
entry_layout_x__put:
  addq %r14, %rax
  movq %rax, 3880(%r14)
  movl $1, 3876(%r14)
  retq⸩

def code : Program := b0 ++ b1

/-! ## The contract -/

def x2At (L : Nat) : Nat := (ofL L).x2

theorem x2At_eq (L : Nat) : x2At L = if W_END ≤ L then 184952029184 else 6979325952 := by
  unfold x2At ofL; split <;> rfl

structure ArgsX extends Args2 where
  oTop : BitVec 32
  oBase : BitVec 64

def x2Cells (S : BitVec 64) (top : BitVec 32) (base : BitVec 64) : SepProp := ((S + 3876#64) ↦₃₂ top) ∗ ((S + 3880#64) ↦₆₄ base)

def entryLayoutXC [XHost] : Contract ArgsX where
  pre x t := entryLayoutBaseC.pre x.toArgs2 t ∗ x2Cells t.regs.r14.toBitVec x.oTop x.oBase
  args x t := entryLayoutBaseC.args x.toArgs2 t
  post x t s := entryLayoutBaseC.post x.toArgs2 t s ∗ x2Cells t.regs.r14.toBitVec 1#32 (t.regs.r14.toBitVec + BitVec.ofNat 64 (x2At x.L))
  res x t s := entryLayoutBaseC.res x.toArgs2 t s
  ends x t a s := ConLecheX86.Prove.Exit.LeaveAt t a s ∧ x.L < W_SMALL_MIN
  acc x t := entryLayoutBaseC.acc x.toArgs2 t

theorem small_mem (M : LayoutMap.LMap) (W : BitVec 64) (inl L : Nat) : (S_SMALL, BitVec.ofNat 64 (if W_END ≤ L then 0 else 1)) ∈ writesBaseM M W inl L := by
  have h : (S_SMALL, BitVec.ofNat 64 (if W_END ≤ L then 0 else 1)) ∈ LayoutCapM.newWordsM M W (BitVec.ofNat 64 (if W_END ≤ L then 0 else 1)) := by
    unfold LayoutCapM.newWordsM
    exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have h2 : (S_SMALL, BitVec.ofNat 64 (if W_END ≤ L then 0 else 1)) ∈ LayoutCapM.writesCapM M W inl L := by
    unfold LayoutCapM.writesCapM
    exact List.mem_append_right _ h
  unfold writesBaseM writesBaseB
  generalize LayoutCapM.writesCapM M W inl L = l at h2 ⊢
  repeat with_reducible refine List.mem_append_left _ ?_
  exact h2

theorem ent_eq {P Q : SepProp} (h : P = Q) : P ⊢ Q := h ▸ entails_refl _

theorem cells_pick (S : BitVec 64) {l : List (Nat × BitVec 64)} {p : Nat × BitVec 64} (h : p ∈ l) :
    cellsAt S l = ((S + BitVec.ofNat 64 p.1) ↦₆₄ p.2) ∗ cellsAt S (l.erase p) :=
  (ConLecheX86.Prove.F0.Layout.cellsAt_perm S (List.perm_cons_erase h)).trans rfl

def PostRest (S : BitVec 64) (x : Args2) : SepProp :=
  readCells S x.toArgs ∗ cellsAt S ((writesBaseM (ofL x.L) x.W x.inl x.L).erase (S_SMALL, BitVec.ofNat 64 (if W_END ≤ x.L then 0 else 1))) ∗
    u32At S S_OVL_GEN (BitVec.ofNat 32 1) ∗ u32At S S_HSAT (BitVec.ofNat 32 HEIGHT_FIELD) ∗ b1Cell x 0#32

theorem swap3 (A V E U : SepProp) : A ∗ ((V ∗ E) ∗ U) = V ∗ (A ∗ (E ∗ U)) := by ac_rfl

theorem post_eq [XHost] (x : Args2) (a b : MachineData) : entryLayoutBaseC.post x a b =
    ((a.regs.r14.toBitVec + 2184#64) ↦₆₄ BitVec.ofNat 64 (if W_END ≤ x.L then 0 else 1)) ∗ PostRest a.regs.r14.toBitVec x := by
  show readCells _ _ ∗ cellsAt _ (writesBaseM (ofL x.L) x.W x.inl x.L) ∗ _ = _
  rw [cells_pick _ (small_mem (ofL x.L) x.W x.inl x.L)]
  unfold PostRest
  exact swap3 _ _ _ _

theorem pre_r14 [XHost] (x : Args2) {a b : MachineData} (h : a.regs.r14 = b.regs.r14) : entryLayoutBaseC.pre x a = entryLayoutBaseC.pre x b := by
  have e : a.regs.r14.toBitVec = b.regs.r14.toBitVec := by rw [h]
  show readCells a.regs.r14.toBitVec x.toArgs ∗ cellsAt a.regs.r14.toBitVec _ ∗ u32At a.regs.r14.toBitVec S_OVL_GEN _ ∗ u32At a.regs.r14.toBitVec S_HSAT _ ∗ _ = _
  rw [e]
  rfl

theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

/-! ## The proof -/

inductive Cut where
  | entry | put

variable [XHost]

def cuts (x : ArgsX) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "entry_layout_x" | .put => "entry_layout_x__put"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ s.noMem = t.noMem ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ entryLayoutXC.args x s ∧ entryLayoutXC.acc x s ∧ StackAt 16 s.regs.rsp.toBitVec
    | .put => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 (x2At x.L) ∧
        W_SMALL_MIN ≤ x.L ∧ WrOK t.regs.r14.toBitVec 4096 ∧ RdOK t.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 16) 16 ∗ (entryLayoutXC.pre x t.noMem ∗ R))
    | .put => fun _ => Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 8#64) 8) ∗
        ((entryLayoutBaseC.post x.toArgs2 t.noMem t.noMem ∗ x2Cells t.regs.r14.toBitVec x.oTop x.oBase) ∗ R))
  meas | .entry => fun _ => 1 | .put => fun _ => 0

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (hel : entryLayoutBaseC.Meets 0 (Kraken.Labels.label! "entry_layout")) (x : ArgsX) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (entryLayoutXC.Outcome 16 x R ra t) .entry := by
  xenter hk
  obtain ⟨hreg, hdf, hnm, hal, hargs, hacc, hstk⟩ := hpre
  have hwS : WrOK s.regs.r14.toBitVec 4096 := hacc.1
  have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := fun j hj => hstk.2 j (by lia)
  have hr16 : RdOK (s.regs.rsp.toBitVec - 16#64) 8 := RdOK.of_wr hw16
  have h14 : s.regs.r14 = t.regs.r14 := congrArg (·.r14) hreg
  have hsplit : memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 16) 16 = memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 := by
    rw [show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
    congr 2
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hpre' : (entryLayoutXC.pre x t.noMem ∗ R) = ((entryLayoutBaseC.pre x.toArgs2 t.noMem ∗ x2Cells t.regs.r14.toBitVec x.oTop x.oBase) ∗ R) := rfl
  rw [hsplit, hpre']
  xstep 2
  xcallHe hel with x.toArgs2 (frame := F)
  case F => exact (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ x2Cells t.regs.r14.toBitVec x.oTop x.oBase ∗ R
  case hd => lia
  case hmem =>
    refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (ent_eq (pre_r14 x.toArgs2 (a := t.noMem) h14.symm)))))
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - 8#64 - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64 - 8#64 - BitVec.ofNat 64 0) 0 ∗ (_ ∗ ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ x2Cells t.regs.r14.toBitVec x.oTop x.oBase ∗ R))
    rw [show s.regs.rsp.toBitVec - 8#64 - 8#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), memRegion_zero, emp_sepConj]
    refine ent_eq ?_
    ac_rfl
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs => exact hargs
  case hacc => exact hacc
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64 - 8#64)
    rw [show s.regs.rsp.toBitVec - 8#64 - 8#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    refine ⟨?_, ?_⟩ <;> rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] <;> assumption
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨⟨ha, e14, e15, edf, hk'⟩, hL, -⟩ := hends
    refine Runs.done (Or.inl (Or.inr ⟨⟨⟨ha, e14.trans h14, e15.trans (congrArg (·.r15) hreg), edf, ?_⟩, hL⟩, ?_⟩))
    · exact hk'
    · exact any_absorb (any_absorb (any_absorb hm'))
  case hret =>
    intro s' hres
    rw [post_eq]
    have hLb := x2At_eq x.L
    have hsp : s.regs.rsp = t.regs.rsp := congrArg (·.rsp) hreg
    have hR0 : RdOK t.regs.rsp.toBitVec 8 := by
      rw [← hsp]
      exact hstk.1.within (by rw [show s.regs.rsp.toBitVec - (s.regs.rsp.toBitVec - BitVec.ofNat 64 16) = 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
    have hsv : ∀ q : MachineData, q.regs.rsp = s.regs.rsp → q.regs.rbx = s.regs.rbx → q.regs.rbp = s.regs.rbp → q.regs.r12 = s.regs.r12 → q.regs.r13 = s.regs.r13 →
        q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 → Kraken.X64.SysV.SavedRegs t q := by
      intro q _ h1 h2 h3 h4 h5 h6
      rw [hreg] at h1 h2 h3 h4 h5 h6
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    xrun hk
    all_goals
      rename_i hz
      xcut .put
      case pre =>
        refine ⟨hsp, hsv _ rfl rfl rfl rfl rfl rfl rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, ?_, hres, h14 ▸ hwS, hR0⟩
        · rw [hLb]
          split
          · next h => simp [h] at hz ⊢
          · next h => simp [h] at hz ⊢
      case mem =>
        rw [post_eq, ← hsp]
        rw [h14] at hm
        xsep hm
      all_goals decide

theorem r_put {k : Nat} (hk : XInfixAt code k) (x : ArgsX) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (entryLayoutXC.Outcome 16 x R ra t) .put := by
  xenter hk
  obtain ⟨hsp, hsv, hdf, hkept, hax, hL, hwS, hR0⟩ := hpre
  have h14 := hsv.2.2.2.2.1
  rw [← h14] at hwS
  rw [← hsp] at hR0
  unfold x2Cells
  rw [← hsp, ← h14]
  xrun hk
  xend
  refine Or.inl ⟨rfl, ⟨by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]; rfl, hdf, hsv, ?_⟩, hkept, hL⟩
  apply sysv_ret_mem (by decide)
  rw [show memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 16) 16 = memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 8#64) 8 from by
    rw [show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
    congr 2
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
  show _ ⊨ _ ∗ _ ∗ ((entryLayoutBaseC.post x.toArgs2 t.noMem t.noMem ∗ x2Cells t.regs.r14.toBitVec 1#32 (t.regs.r14.toBitVec + BitVec.ofNat 64 (x2At x.L))) ∗ R)
  unfold x2Cells
  rw [hax, h14, hsp] at hm
  xsep hm

theorem entry_layout_x_meets_code {k : Nat} (hk : XInfixAt code k) (hel : entryLayoutBaseC.Meets 0 (Kraken.Labels.label! "entry_layout")) :
    entryLayoutXC.Meets 16 (Kraken.Labels.label! "entry_layout_x") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk hel x R ra t | .put => r_put hk x R ra t) .entry rfl
    ⟨rfl, hdf, rfl, hal, hargs, hacc, hstk⟩ hmem

theorem swapA (A C O L T U : SepProp) : A ∗ ((C ∗ (O ∗ (L ∗ T))) ∗ U) = ((A ∗ (C ∗ U)) ∗ (T ∗ O)) ∗ L := by ac_rfl

theorem half_lo (a : BitVec 64) : (a ↦₆₄ 0#64) = (a ↦₃₂ 0#32) ∗ ((a + 4#64) ↦₃₂ 0#32) := by
  rw [pointsTo64_halves]; rfl

theorem half_one (a : BitVec 64) : (a ↦₆₄ 4294967296#64) = (a ↦₃₂ 0#32) ∗ ((a + 4#64) ↦₃₂ 1#32) := by
  rw [pointsTo64_halves]; rfl

theorem cells_join (S W : BitVec 64) (M : LayoutMap.LMap) (inl L : Nat) : cellsAt S (writesJoinM M W inl L) =
    cellsAt S (writesBaseM M W inl L) ∗ ((S + 3880#64) ↦₆₄ (W + BitVec.ofNat 64 M.x2)) ∗ ((S + 3872#64) ↦₆₄ 4294967296#64) := by
  unfold writesJoinM writesJoinB writesBaseM
  rw [ConLecheX86.Prove.F0.Layout.cellsAt_append, ConLecheX86.Prove.F0.Layout.cellsAt_append, ConLecheX86.Prove.F0.Layout.cellsAt_append]
  generalize cellsAt S (writesBaseB M W inl L) = A
  generalize cellsAt S stepWords = B
  show (A ∗ (((S + 3880#64) ↦₆₄ _) ∗ (((S + 3872#64) ↦₆₄ _) ∗ emp))) ∗ B = _
  rw [sepConj_emp]
  exact (sepConj_assoc _ _ _).trans ((congrArg (A ∗ ·) (sepConj_comm _ _)).trans (sepConj_assoc _ _ _).symm)

theorem offs_join : offsJoinM.Perm (offsBaseM ++ [3880, 3872]) := by decide +kernel

theorem olds_join (S : BitVec 64) (f : Nat → BitVec 64) : cellsAt S (offsJoinM.map fun o => (o, f o)) =
    cellsAt S (offsBaseM.map fun o => (o, f o)) ∗ ((S + 3880#64) ↦₆₄ f 3880) ∗ ((S + 3872#64) ↦₆₄ f 3872) := by
  rw [ConLecheX86.Prove.F0.Layout.cellsAt_perm S (offs_join.map _), List.map_append, ConLecheX86.Prove.F0.Layout.cellsAt_append]
  show _ ∗ (((S + 3880#64) ↦₆₄ _) ∗ (((S + 3872#64) ↦₆₄ _) ∗ emp)) = _
  rw [sepConj_emp]

theorem join_of_x {d : Nat} {e : Int64} (h : entryLayoutXC.Meets d e) : (entryLayoutJoinC).Meets d e := by
  refine ConLecheX86.Prove.Env.InstallV.meets_refine_res h ?_
  intro x t m R hargs hacc hm
  obtain ⟨h1, h2, h3, h4, h5⟩ := hargs
  have e4 : t.noMem.regs.r14.toBitVec + 3872#64 + 4#64 = t.noMem.regs.r14.toBitVec + 3876#64 := by rw [BitVec.add_assoc]; rfl
  refine ⟨⟨x, 0#32, x.old 3880⟩, (t.noMem.regs.r14.toBitVec + 3872#64) ↦₃₂ 0#32, ent_eq ?_, ⟨h1, h2, h3⟩, hacc, ?_, fun s hr => hr, fun a s he => he⟩
  · simp only [entryLayoutJoinC, entryLayoutXC, entryLayoutBaseC, x2Cells]
    rw [olds_join, show x.old 3872 = 0#64 from h4, half_lo, e4]
    exact swapA _ _ _ _ _ _
  · intro s hr
    refine ent_eq ?_
    simp only [entryLayoutJoinC, entryLayoutXC, entryLayoutBaseC, x2Cells]
    rw [cells_join, half_one, e4, h5]
    exact (swapA _ _ _ _ _ _).symm

theorem entry_layout_x_meets {k : Nat} (hk : XInfixAt code k) (hel : entryLayoutBaseC.Meets 0 (Kraken.Labels.label! "entry_layout")) :
    entryLayoutJoinC.Meets 16 (Kraken.Labels.label! "entry_layout_x") := join_of_x (entry_layout_x_meets_code hk hel)

end ConLecheX86.F2.Prove.F0.EntryLayoutX
