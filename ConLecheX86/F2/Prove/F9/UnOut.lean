import ConLecheX86.F2.Prove.F9.UnC
import ConLecheX86.F2.Prove.F9.UcOut
import ConLecheX86.F2.Prove.Walk.WkFull
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumCells Place)

namespace ConLecheX86.F2.Prove.F9.Un

variable [XHost]

/-- **A return with nothing pushed.** -/
theorem un_ret0 {ans : Handle → Option Bool} {x : NArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {c : NumSt} {b : Bool}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hok : AOK ans x c)
    (hans : ans x.h = some b) (hres : st.regs.rax.toBitVec = if b then 1#64 else 0#64) (hm : st.dmem ⊨ Mem0 x R ra t c) : Out ans x R ra t ⟨st, ra⟩ := by
  refine Or.inl (Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨b, hans, hres⟩⟩)
  apply sysv_ret_mem (by lia)
  refine SepProp.Satisfies.mono ?_ hm
  exact SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono_left (X86WP.Heap.Entails.sepExists_right c (SepProp.pure_intro hok))))

omit [XHost] in
theorem mem1_mem0 {x : NArgs} {R : SepProp} {ra : Int64} {t : MachineData} {c : NumSt} {i : Place} {m : Mem 64} (hlo : x.lo.toNat + 8 ≤ t.regs.rsp.toBitVec.toNat)
    (hm : m ⊨ Mem1 x R ra t c i) : m ⊨ Mem0 x R ra t c := by
  refine SepProp.Satisfies.mono ?_ hm
  simp only [Mem1, Mem0, UnCells]
  have hm1 := ConLecheX86.F2.Prove.F9.Uc.frame1_merge hlo (packB i.off t.regs.rbp.toBitVec)
  rw [memRegion_zero]
  generalize NumCells x.S c = N
  refine SepProp.entails_trans (Q := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ emp ∗ (((X86WP.Heap.pointsToWords32 x.B x.us) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ N) ∗
    (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ packB i.off t.regs.rbp.toBitVec) ∗ memRegion x.lo ((t.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat)) ∗ R)) (by xent) ?_
  refine SepProp.entails_trans (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono (SepProp.entails_refl _)
    (SepProp.sepConj_mono_left hm1)))) ?_
  xent

theorem un_ret1 {ans : Handle → Option Bool} {x : NArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {c : NumSt} {i : Place} {b : Bool} (hlo : x.lo.toNat + 8 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hok : AOK ans x c)
    (hans : ans x.h = some b) (hres : st.regs.rax.toBitVec = if b then 1#64 else 0#64) (hm : st.dmem ⊨ Mem1 x R ra t c i) : Out ans x R ra t ⟨st, ra⟩ :=
  un_ret0 hrsp hdf hsaved hkept hok hans hres (mem1_mem0 hlo hm)

/-- **A give-up.** -/
theorem un_exh {ans : Handle → Option Bool} {x : NArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {P : SepProp} (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ P ∗ R) : Out ans x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inl (Or.inr ⟨⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩, rfl⟩, SepProp.Satisfies.mono (SepProp.sepConj_mono_left (X86WP.Heap.SepProp.entails_anyHeap _)) hm⟩)

theorem area_up {lo r : BitVec 64} (hlo : lo.toNat + 8 ≤ r.toNat) (hr : r.toNat + 8 ≤ 2 ^ 64) :
    memRegion lo (r.toNat + 8 - lo.toNat) = memRegion lo ((r - 8#64).toNat - lo.toNat) ∗ (memRegion (r - 8#64) 8 ∗ memRegion r 8) := by
  have h32 := r.isLt
  have e8 : (r - 8#64).toNat = r.toNat - 8 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have h1 := memRegion_split lo ((r - 8#64).toNat - lo.toNat) 16 (by lia)
  have h2 := memRegion_split (r - 8#64) 8 8 (by lia)
  rw [show r.toNat + 8 - lo.toNat = (r - 8#64).toNat - lo.toNat + 16 by lia, h1,
    show lo + BitVec.ofNat 64 ((r - 8#64).toNat - lo.toNat) = r - 8#64 by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := lo.isLt; lia,
    show (16 : Nat) = 8 + 8 from rfl, h2, show r - 8#64 + BitVec.ofNat 64 8 = r by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, e8, BitVec.toNat_ofNat]; lia]

theorem mem0_whole {x : NArgs} {R : SepProp} {ra : Int64} {t : MachineData} {c : NumSt} (hlo : x.lo.toNat + 8 ≤ t.regs.rsp.toBitVec.toNat) (hr : t.regs.rsp.toBitVec.toNat + 8 ≤ 2 ^ 64) :
    Mem0 x R ra t c ⊢ WholeCells x t.regs.rsp.toBitVec ∗ R := by
  have hs := memRegion_split_below (lo := x.lo) (r := t.regs.rsp.toBitVec) (n := 8) hlo
  have e8 : t.regs.rsp.toBitVec.toNat - 8 - x.lo.toNat = (t.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat := by
    have := t.regs.rsp.toBitVec.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  unfold Mem0 UnCells WholeCells
  rw [memRegion_zero, area_up hlo hr, hs, e8]
  refine SepProp.entails_trans (Q := memRegion t.regs.rsp.toBitVec 8 ∗ emp ∗ (((X86WP.Heap.pointsToWords32 x.B x.us) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗ (∃∗ c, NumCells x.S c) ∗
    (memRegion (t.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion x.lo ((t.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat))) ∗ R)) ?_ ?_
  · exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (entails_refl _) (sepConj_mono_left (sepConj_mono (entails_refl _) (sepConj_mono (entails_refl _)
      (sepConj_mono_left (sepExists_intro c))))))
  · generalize (∃∗ c, NumCells x.S c) = N
    rw [emp_sepConj]
    exact Entails.of_eq (by ac_rfl)

theorem whole_up (x : NArgs) {r : BitVec 64} (hlo : x.lo.toNat + 16 ≤ r.toNat) (hr : r.toNat + 8 ≤ 2 ^ 64) (w a : BitVec 64) (R : SepProp) :
    WholeCells x (r - 8#64 - 8#64) ∗ (((r - 8#64) ↦₆₄ w) ∗ ((r ↦₆₄ a) ∗ R)) ⊢ WholeCells x r ∗ R := by
  have h32 := r.isLt
  have e : (r - 8#64 - 8#64).toNat + 8 - x.lo.toNat = (r - 8#64).toNat - x.lo.toNat := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  unfold WholeCells
  rw [e, area_up (by lia) hr]
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))) ?_
  generalize (∃∗ c, NumCells x.S c) = N
  exact Entails.of_eq (by ac_rfl)

theorem full_out {ans : Handle → Option Bool} {x : NArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {T : MachineState → Prop} {P : SepProp} {c : NumSt}
    (hT : ∀ st, Out ans x R ra t st → T st) (hlo : x.lo.toNat + 8 ≤ t.regs.rsp.toBitVec.toNat) (hr : t.regs.rsp.toBitVec.toNat + 8 ≤ 2 ^ 64) (hbx : s.regs.rbx = t.regs.rbx)
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hkept : Kept t s) (hP : ∀ m, m ⊨ P → m ⊨ Mem0 x R ra t c) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "unres_walk__full") s (Satisfies P) :=
  exit_runs fun m hm => Runs.done (hT _ (Or.inr ⟨rfl, hbx, h14, h15, hdf, hkept, Satisfies.mono (mem0_whole hlo hr) (hP m hm)⟩))

abbrev fullAsk (n : Int64) : Program :=
  [.instr (.regular .W64 .W32 (.cmp (.mem { base := some (.reg .r14), idx := none, disp := ↑(3908 : Int64) }) (.imm ↑n))),
    .instr (.regular .W64 .W64 (.jcc .nc "unres_walk__full"))]

theorem wpS_fullEnd {T : MachineState → Prop} {rest : Program} {Q : MachineData → Prop} {s : MachineData} {P F : SepProp} {S : BitVec 64} {c : NumSt} {n : Int64} (h14 : s.regs.r14.toBitVec = S)
    (hS : WrOK S 4096) (hP : P ⊢ NumCells S c ∗ F) (hfull : ∀ f, ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "unres_walk__full") { s with status := f } (Satisfies P))
    (h : ∀ f, wpS rest Q (fun a s' => Runs a s' T) { s with status := f } (Satisfies P)) :
    wpS (fullAsk n ++ rest) Q (fun a s' => Runs a s' T) s (Satisfies P) := by
  subst h14
  have hrd := ConLecheX86.F2.Prove.Walk.Wn.ents_rd hP
  have hok : RdOK (s.regs.r14.toBitVec + 3908#64) 4 := RdOK.of_wr (hS.sub 3908 4 (by decide))
  simp only [fullAsk, List.cons_append, List.nil_append]
  xstep 2
  · exact hfull _
  · exact h _

end ConLecheX86.F2.Prove.F9.Un
