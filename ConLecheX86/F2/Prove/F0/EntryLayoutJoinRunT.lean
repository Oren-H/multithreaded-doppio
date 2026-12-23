import ConLecheX86.F2.Prove.F0.EntryLayoutJoinSlices

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (at' nb xOf logOf cellsAt hotLimit lg_eq cnt_eq shl1_eq mask_eq lim_eq sh_eq
  dec_ne div_toNat logOf_range)
open ConLecheX86.Prove.F0.LayoutM (lgAppM lgLamM lgPiM lgGenM lgPairM lgSideM)
open ConLecheX86.F2.Prove.F0.LayoutMap
open ConLecheX86.F2.Prove.F0.LayoutM (lgXM lgT2M lgT1M limOf lgT2M_small lgT1M_small)
open ConLecheX86.F2.Prove.F0.LayoutCapM
open ConLecheX86.F2.Prove.F0.LayoutJoinM

namespace ConLecheX86.F2.Prove.F0.LayoutJoin

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem run_cT2 {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    (x : ConLecheX86.Prove.F0.Layout.Args) (F : SepProp) {s : MachineData}
    (hS : WrOK s.regs.r14.toBitVec 4096) (h10 : s.regs.r10.toBitVec = x.W)
    (h11 : s.regs.r11.toBitVec = nb (xOf x.inl))
    (h : ∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec (slF 41 4 x.W x.inl) ∗ F).Satisfies) :
    wpS (cT2 ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (olF 41 4 x.old) ∗ F).Satisfies := by
  simp only [cT2, List.cons_append, List.nil_append]
  rw [olF_cT2]; simp only [cellsAt]
  xstep
  · refine wpS_conseq (fun m hm => ?_) (h _ el_keeps)
    subst_vars
    rw [h10, h11] at hm
    rw [lg_eq (Y := nb (xOf x.inl) >>> 7) (M := 67108864#64) (MX := 30#64)
      (y := xOf x.inl / 2 ^ C_T2M_DIVLOG) (mn := C_T2M_MINLOG) (mx := C_T2M_MAXLOG)
      (div_toNat x.inl 7 : (nb (xOf x.inl) >>> 7).toNat = xOf x.inl / 2 ^ C_T2M_DIVLOG)
      (by decide) (by decide) (by decide) (by decide) (by decide)] at hm
    rw [show logOf (xOf x.inl / 2 ^ C_T2M_DIVLOG) C_T2M_MINLOG C_T2M_MAXLOG = lgT2M full x.inl from rfl] at hm
    have hr : C_T2M_MINLOG ≤ lgT2M full x.inl ∧ lgT2M full x.inl ≤ C_T2M_MAXLOG :=
      logOf_range (xOf x.inl / 2 ^ C_T2M_DIVLOG) C_T2M_MINLOG C_T2M_MAXLOG (by decide) (by decide)
    have hL : lgT2M full x.inl < 32 := by have := hr.2; simp only [C_T2M_MAXLOG] at this; omega
    rw [cnt_eq (by omega), shl1_eq (by omega), mask_eq (by omega), lim_eq (by omega),
      sh_eq (by omega) (by decide)] at hm
    rw [slF_cT2]; el_post
    xsep hm
  · exact dec_ne (by decide)

set_option maxHeartbeats 4000000 in
theorem run_cT1 {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    (x : ConLecheX86.Prove.F0.Layout.Args) (F : SepProp) {s : MachineData}
    (hS : WrOK s.regs.r14.toBitVec 4096) (h10 : s.regs.r10.toBitVec = x.W)
    (h11 : s.regs.r11.toBitVec = nb (xOf x.inl))
    (h : ∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec (slF 45 5 x.W x.inl) ∗ F).Satisfies) :
    wpS (cT1 ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (olF 45 5 x.old) ∗ F).Satisfies := by
  simp only [cT1, List.cons_append, List.nil_append]
  rw [olF_cT1]; simp only [cellsAt]
  xstep
  · refine wpS_conseq (fun m hm => ?_) (h _ el_keeps)
    subst_vars
    rw [h10, h11] at hm
    rw [lg_eq (Y := nb (xOf x.inl) >>> 7) (M := 67108864#64) (MX := 30#64)
      (y := xOf x.inl / 2 ^ C_T2M_DIVLOG) (mn := C_T2M_MINLOG) (mx := C_T2M_MAXLOG)
      (div_toNat x.inl 7 : (nb (xOf x.inl) >>> 7).toNat = xOf x.inl / 2 ^ C_T2M_DIVLOG)
      (by decide) (by decide) (by decide) (by decide) (by decide)] at hm
    rw [show logOf (xOf x.inl / 2 ^ C_T2M_DIVLOG) C_T2M_MINLOG C_T2M_MAXLOG = lgT1M full x.inl from rfl] at hm
    have hr : C_T2M_MINLOG ≤ lgT1M full x.inl ∧ lgT1M full x.inl ≤ C_T2M_MAXLOG :=
      logOf_range (xOf x.inl / 2 ^ C_T2M_DIVLOG) C_T2M_MINLOG C_T2M_MAXLOG (by decide) (by decide)
    have hL : lgT1M full x.inl < 32 := by have := hr.2; simp only [C_T2M_MAXLOG] at this; omega
    rw [cnt_eq (by omega), shl1_eq (by omega), mask_eq (by omega), lim_eq (by omega),
      sh_eq (by omega) (by decide)] at hm
    rw [slF_cT1]; el_post
    xsep hm
  · exact dec_ne (by decide)

set_option maxHeartbeats 4000000 in
theorem run_sT2 {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    (x : ConLecheX86.Prove.F0.Layout.Args) (F : SepProp) {s : MachineData}
    (hS : WrOK s.regs.r14.toBitVec 4096) (h10 : s.regs.r10.toBitVec = x.W)
    (h11 : s.regs.r11.toBitVec = nb (xOf x.inl))
    (h : ∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec (slS 50 4 x.W x.inl x.L) ∗ F).Satisfies) :
    wpS (sT2 ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (olS 50 4 x.old) ∗ F).Satisfies := by
  simp only [sT2, List.cons_append, List.nil_append]
  rw [olS_sT2]; simp only [cellsAt]
  xstep
  refine wpS_conseq (fun m hm => ?_) (h _ el_keeps)
  subst_vars
  try rw [h10] at hm
  rw [slS_sT2, lgT2M_small]; simp only [hotLimit, ConLecheX86.Model.Layout.EL_LOAD_SHIFT]; el_post
  try simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
  xsep hm

set_option maxHeartbeats 4000000 in
theorem run_sT1 {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    (x : ConLecheX86.Prove.F0.Layout.Args) (F : SepProp) {s : MachineData}
    (hS : WrOK s.regs.r14.toBitVec 4096) (h10 : s.regs.r10.toBitVec = x.W)
    (h11 : s.regs.r11.toBitVec = nb (xOf x.inl))
    (h : ∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec (slS 54 5 x.W x.inl x.L) ∗ F).Satisfies) :
    wpS (sT1 ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (olS 54 5 x.old) ∗ F).Satisfies := by
  simp only [sT1, List.cons_append, List.nil_append]
  rw [olS_sT1]; simp only [cellsAt]
  xstep
  refine wpS_conseq (fun m hm => ?_) (h _ el_keeps)
  subst_vars
  try rw [h10] at hm
  rw [slS_sT1, lgT1M_small]; simp only [hotLimit, ConLecheX86.Model.Layout.EL_LOAD_SHIFT]; el_post
  try simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
  xsep hm

end ConLecheX86.F2.Prove.F0.LayoutJoin
