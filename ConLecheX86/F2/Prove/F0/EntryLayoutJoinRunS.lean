import ConLecheX86.F2.Prove.F0.EntryLayoutJoinRunF

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (at' nb xOf logOf cellsAt hotLimit Args lg_eq cnt_eq shl1_eq mask_eq lim_eq sh_eq
  half_eq dec_ne kfp_toNat div_toNat logOf_range)
open ConLecheX86.Prove.F0.LayoutM (lgAppM lgLamM lgPiM lgGenM lgPairM lgSideM)
open ConLecheX86.F2.Prove.F0.LayoutMap
open ConLecheX86.F2.Prove.F0.LayoutM (lgXM lgT2M lgT1M limOf)
open ConLecheX86.F2.Prove.F0.LayoutCapM
open ConLecheX86.F2.Prove.F0.LayoutJoinM
open ConLecheX86.F2.Prove.F0.TappLimit (tappLimit tlim_eq tlim_eq' tback_eq tback_eq')

namespace ConLecheX86.F2.Prove.F0.LayoutJoin

variable [XHost]

omit [XHost] in
/-- The small map's mark: three quarters of the limit (`limit - limit >> 2`). -/
theorem mark_eq {L : Nat} (h : L < 64) :
    nb (hotLimit L) - nb (hotLimit L) >>> 2 = nb (hotLimit L - hotLimit L / 4) := by
  apply BitVec.eq_of_toNat_eq
  have hP : 2 ^ L < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h
  have hH : hotLimit L < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hP
  have hm : hotLimit L % 2 ^ 64 = hotLimit L := Nat.mod_eq_of_lt hH
  have hm' : (hotLimit L - hotLimit L / 4) % 2 ^ 64 = hotLimit L - hotLimit L / 4 :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hH)
  rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hm, hm',
    Nat.shiftRight_eq_div_pow]
  omega

omit [XHost] in
/-- The small map's mark word: the limit less the mark (`rdx - rcx`), a quarter of the slots. -/
theorem markr_eq {L : Nat} (h : L < 64) :
    nb (tappLimit L) - nb (hotLimit L - hotLimit L / 4) = nb (tappLimit L - (hotLimit L - hotLimit L / 4)) := by
  have hP : 2 ^ L < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h
  have hle : hotLimit L - hotLimit L / 4 ≤ tappLimit L := by
    simp only [hotLimit, tappLimit, ConLecheX86.Model.Layout.EL_LOAD_SHIFT, Nat.reducePow]; omega
  have hT : tappLimit L < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)) hP
  apply BitVec.eq_of_toNat_eq
  simp only [nb, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- The small map's binder mark word: the limit less the mark, a quarter of the limit (`limit >> 2`). -/
theorem qtr_eq {L : Nat} (h : L < 64) : nb (hotLimit L) >>> 2 = nb (hotLimit L / 4) := by
  apply BitVec.eq_of_toNat_eq
  have hP : 2 ^ L < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h
  have hH : hotLimit L < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hP
  have hm : hotLimit L % 2 ^ 64 = hotLimit L := Nat.mod_eq_of_lt hH
  have hm' : hotLimit L / 4 % 2 ^ 64 = hotLimit L / 4 :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hH)
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hm, hm', Nat.shiftRight_eq_div_pow]
  all_goals (first | rfl | omega)

set_option maxHeartbeats 4000000 in
theorem run_s0 {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (x : Args)
    (F : SepProp) {s : MachineData}
    (hS : WrOK s.regs.r14.toBitVec 4096) (h10 : s.regs.r10.toBitVec = x.W)
    (h11 : s.regs.r11.toBitVec = nb (xOf x.inl))
    (h : ∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec (slS 10 6 x.W x.inl x.L) ∗ F).Satisfies) :
    wpS (s0 ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (olS 10 6 x.old) ∗ F).Satisfies := by
  simp only [s0, List.cons_append, List.nil_append]
  rw [olS_s0]; simp only [cellsAt]
  xstep
  refine wpS_conseq (fun m hm => ?_) (h _ el_keeps)
  subst_vars
  try rw [h10] at hm
  rw [slS_s0]; el_post
  try simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
  xsep hm

set_option maxHeartbeats 4000000 in
theorem run_sA {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (x : Args)
    (F : SepProp) (g : BitVec 32) {s : MachineData}
    (hS : WrOK s.regs.r14.toBitVec 4096) (h10 : s.regs.r10.toBitVec = x.W)
    (h11 : s.regs.r11.toBitVec = nb (xOf x.inl))
    (h : ∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec (slS 16 9 x.W x.inl x.L) ∗
      (u32At s.regs.r14.toBitVec S_HSAT (BitVec.ofNat 32 HEIGHT_FIELD) ∗ F)).Satisfies) :
    wpS (sA ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (olS 16 9 x.old) ∗
      (u32At s.regs.r14.toBitVec S_HSAT g ∗ F)).Satisfies := by
  simp only [sA, List.cons_append, List.nil_append]
  rw [olS_sA]; simp only [cellsAt, u32At, S_HSAT]
  xstep
  · refine wpS_conseq (fun m hm => ?_) (h _ el_keeps)
    subst_vars
    try rw [h10] at hm
    rw [h11] at hm
    rw [lg_eq (Y := (nb (xOf x.inl) * 45875#64) >>> 16) (M := 268435456#64) (MX := 29#64)
      (y := C_TAPP_KFP * xOf x.inl / 2 ^ C_KFP_SHIFT) (mn := C_TAPP_MINLOG) (mx := C_TAPP_MAXLOG_SM)
      (kfp_toNat x.inl (K := 45875#64) (kfp := C_TAPP_KFP) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide)] at hm
    rw [show logOf (C_TAPP_KFP * xOf x.inl / 2 ^ C_KFP_SHIFT) C_TAPP_MINLOG C_TAPP_MAXLOG_SM = lgAppM (small x.L).toLMap x.inl from rfl] at hm
    have hr : C_TAPP_MINLOG ≤ lgAppM (small x.L).toLMap x.inl ∧ lgAppM (small x.L).toLMap x.inl ≤ C_TAPP_MAXLOG_SM := logOf_range (C_TAPP_KFP * xOf x.inl / 2 ^ C_KFP_SHIFT) C_TAPP_MINLOG C_TAPP_MAXLOG_SM (by decide) (by decide)
    have hL : lgAppM (small x.L).toLMap x.inl < 32 := by have := hr.2; simp only [C_TAPP_MAXLOG_SM] at this; omega
    have hL4 : 4 ≤ lgAppM (small x.L).toLMap x.inl := by have := hr.1; simp only [C_TAPP_MINLOG] at this; omega
    rw [cnt_eq (by omega), shl1_eq (by omega), mask_eq (by omega)] at hm
    first
      | rw [tlim_eq (by omega)] at hm
      | rw [tlim_eq' (by omega)] at hm
    first
      | rw [tback_eq (by omega) (by omega)] at hm
      | rw [tback_eq' (by omega) (by omega)] at hm
    rw [mark_eq (by omega), sh_eq (by omega) (by decide)] at hm
    rw [markr_eq (by omega)] at hm
    rw [maski_eq (by omega), shi_eq (by omega)] at hm
    rw [slS_sA]; el_post
    xsep hm
  · exact dec_ne (by decide)

set_option maxHeartbeats 4000000 in
theorem run_sL {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (x : Args)
    (F : SepProp) {s : MachineData}
    (hS : WrOK s.regs.r14.toBitVec 4096) (h10 : s.regs.r10.toBitVec = x.W)
    (h11 : s.regs.r11.toBitVec = nb (xOf x.inl))
    (h : ∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec (slS 25 8 x.W x.inl x.L) ∗ F).Satisfies) :
    wpS (sL ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (olS 25 8 x.old) ∗ F).Satisfies := by
  simp only [sL, List.cons_append, List.nil_append]
  rw [olS_sL]; simp only [cellsAt]
  xstep
  · refine wpS_conseq (fun m hm => ?_) (h _ el_keeps)
    subst_vars
    try rw [h10] at hm
    rw [h11] at hm
    rw [lg_eq (Y := (nb (xOf x.inl) * 2949#64) >>> 16) (M := 67108864#64) (MX := 26#64)
      (y := C_TLAM_KFP * xOf x.inl / 2 ^ C_KFP_SHIFT) (mn := C_TLAM_MINLOG) (mx := C_TLAM_MAXLOG_SM)
      (kfp_toNat x.inl (K := 2949#64) (kfp := C_TLAM_KFP) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide)] at hm
    rw [show logOf (C_TLAM_KFP * xOf x.inl / 2 ^ C_KFP_SHIFT) C_TLAM_MINLOG C_TLAM_MAXLOG_SM = lgLamM (small x.L).toLMap x.inl from rfl] at hm
    have hr : C_TLAM_MINLOG ≤ lgLamM (small x.L).toLMap x.inl ∧ lgLamM (small x.L).toLMap x.inl ≤ C_TLAM_MAXLOG_SM := logOf_range (C_TLAM_KFP * xOf x.inl / 2 ^ C_KFP_SHIFT) C_TLAM_MINLOG C_TLAM_MAXLOG_SM (by decide) (by decide)
    have hL : lgLamM (small x.L).toLMap x.inl < 32 := by have := hr.2; simp only [C_TLAM_MAXLOG_SM] at this; omega
    rw [cnt_eq (by omega), shl1_eq (by omega), mask_eq (by omega), lim_eq (by omega), qtr_eq (by omega),
      sh_eq (by omega) (by decide)] at hm
    rw [maski_eq (by omega)] at hm
    try rw [capi_eq (by omega)] at hm
    rw [slS_sL]; el_post
    xsep hm
  · exact dec_ne (by decide)

set_option maxHeartbeats 4000000 in
theorem run_sI {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (x : Args)
    (F : SepProp) {s : MachineData}
    (hS : WrOK s.regs.r14.toBitVec 4096) (h10 : s.regs.r10.toBitVec = x.W)
    (h11 : s.regs.r11.toBitVec = nb (xOf x.inl))
    (h : ∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec (slS 33 8 x.W x.inl x.L) ∗ F).Satisfies) :
    wpS (sI ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (olS 33 8 x.old) ∗ F).Satisfies := by
  simp only [sI, List.cons_append, List.nil_append]
  rw [olS_sI]; simp only [cellsAt]
  xstep
  · refine wpS_conseq (fun m hm => ?_) (h _ el_keeps)
    subst_vars
    try rw [h10] at hm
    rw [h11] at hm
    rw [lg_eq (Y := (nb (xOf x.inl) * 2425#64) >>> 16) (M := 16777216#64) (MX := 26#64)
      (y := C_TPI_KFP * xOf x.inl / 2 ^ C_KFP_SHIFT) (mn := C_TPI_MINLOG) (mx := C_TPI_MAXLOG_SM)
      (kfp_toNat x.inl (K := 2425#64) (kfp := C_TPI_KFP) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide)] at hm
    rw [show logOf (C_TPI_KFP * xOf x.inl / 2 ^ C_KFP_SHIFT) C_TPI_MINLOG C_TPI_MAXLOG_SM = lgPiM (small x.L).toLMap x.inl from rfl] at hm
    have hr : C_TPI_MINLOG ≤ lgPiM (small x.L).toLMap x.inl ∧ lgPiM (small x.L).toLMap x.inl ≤ C_TPI_MAXLOG_SM := logOf_range (C_TPI_KFP * xOf x.inl / 2 ^ C_KFP_SHIFT) C_TPI_MINLOG C_TPI_MAXLOG_SM (by decide) (by decide)
    have hL : lgPiM (small x.L).toLMap x.inl < 32 := by have := hr.2; simp only [C_TPI_MAXLOG_SM] at this; omega
    rw [cnt_eq (by omega), shl1_eq (by omega), mask_eq (by omega), lim_eq (by omega), qtr_eq (by omega),
      sh_eq (by omega) (by decide)] at hm
    rw [maski_eq (by omega)] at hm
    try rw [capi_eq (by omega)] at hm
    rw [slS_sI]; el_post
    xsep hm
  · exact dec_ne (by decide)

set_option maxHeartbeats 4000000 in
theorem run_sG {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (x : Args)
    (F : SepProp) {s : MachineData}
    (hS : WrOK s.regs.r14.toBitVec 4096) (h10 : s.regs.r10.toBitVec = x.W)
    (h11 : s.regs.r11.toBitVec = nb (xOf x.inl))
    (h : ∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec (slS 41 5 x.W x.inl x.L) ∗ F).Satisfies) :
    wpS (sG ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (olS 41 5 x.old) ∗ F).Satisfies := by
  simp only [sG, List.cons_append, List.nil_append]
  rw [olS_sG]; simp only [cellsAt]
  xstep
  · refine wpS_conseq (fun m hm => ?_) (h _ el_keeps)
    subst_vars
    try rw [h10] at hm
    rw [h11] at hm
    rw [lg_eq (Y := (nb (xOf x.inl) * 2097#64) >>> 16) (M := 8388608#64) (MX := 26#64)
      (y := C_TGEN_KFP * xOf x.inl / 2 ^ C_KFP_SHIFT) (mn := C_TGEN_MINLOG) (mx := C_TGEN_MAXLOG_SM)
      (kfp_toNat x.inl (K := 2097#64) (kfp := C_TGEN_KFP) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide)] at hm
    rw [show logOf (C_TGEN_KFP * xOf x.inl / 2 ^ C_KFP_SHIFT) C_TGEN_MINLOG C_TGEN_MAXLOG_SM = lgGenM (small x.L).toLMap x.inl from rfl] at hm
    have hr : C_TGEN_MINLOG ≤ lgGenM (small x.L).toLMap x.inl ∧ lgGenM (small x.L).toLMap x.inl ≤ C_TGEN_MAXLOG_SM := logOf_range (C_TGEN_KFP * xOf x.inl / 2 ^ C_KFP_SHIFT) C_TGEN_MINLOG C_TGEN_MAXLOG_SM (by decide) (by decide)
    have hL : lgGenM (small x.L).toLMap x.inl < 32 := by have := hr.2; simp only [C_TGEN_MAXLOG_SM] at this; omega
    rw [cnt_eq (by omega), shl1_eq (by omega), mask_eq (by omega), lim_eq (by omega), mark_eq (by omega),
      sh_eq (by omega) (by decide)] at hm
    rw [slS_sG]; el_post
    xsep hm
  · exact dec_ne (by decide)

set_option maxHeartbeats 4000000 in
theorem run_sX {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (x : Args)
    (F : SepProp) {s : MachineData}
    (hS : WrOK s.regs.r14.toBitVec 4096) (h10 : s.regs.r10.toBitVec = x.W)
    (h11 : s.regs.r11.toBitVec = nb (xOf x.inl))
    (h : ∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec (slS 46 4 x.W x.inl x.L) ∗ F).Satisfies) :
    wpS (sX ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (olS 46 4 x.old) ∗ F).Satisfies := by
  simp only [sX, List.cons_append, List.nil_append]
  rw [olS_sX]; simp only [cellsAt]
  xstep
  · refine wpS_conseq (fun m hm => ?_) (h _ el_keeps)
    subst_vars
    try rw [h10] at hm
    rw [h11] at hm
    rw [lg_eq (Y := nb (xOf x.inl) >>> 8) (M := 16777216#64) (MX := 25#64)
      (y := xOf x.inl / 2 ^ C_XMAP_DIVLOG) (mn := C_XMAP_MINLOG) (mx := C_XMAP_MAXLOG_SM)
      (div_toNat x.inl 8 : (nb (xOf x.inl) >>> 8).toNat = xOf x.inl / 2 ^ C_XMAP_DIVLOG)
      (by decide) (by decide) (by decide) (by decide) (by decide)] at hm
    rw [show logOf (xOf x.inl / 2 ^ C_XMAP_DIVLOG) C_XMAP_MINLOG C_XMAP_MAXLOG_SM = lgXM (small x.L) x.inl from rfl] at hm
    have hr : C_XMAP_MINLOG ≤ lgXM (small x.L) x.inl ∧ lgXM (small x.L) x.inl ≤ C_XMAP_MAXLOG_SM := logOf_range (xOf x.inl / 2 ^ C_XMAP_DIVLOG) C_XMAP_MINLOG C_XMAP_MAXLOG_SM (by decide) (by decide)
    have hL : lgXM (small x.L) x.inl < 32 := by have := hr.2; simp only [C_XMAP_MAXLOG_SM] at this; omega
    rw [cnt_eq (by omega), shl1_eq (by omega), mask_eq (by omega), half_eq (by omega), sh_eq (by omega) (by decide)] at hm
    rw [slS_sX]; el_post
    xsep hm
  · exact dec_ne (by decide)

set_option maxHeartbeats 4000000 in
theorem run_sR {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (x : Args)
    (F : SepProp) {s : MachineData}
    (hS : WrOK s.regs.r14.toBitVec 4096) (h10 : s.regs.r10.toBitVec = x.W)
    (h11 : s.regs.r11.toBitVec = nb (xOf x.inl))
    (h : ∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec (slS 59 3 x.W x.inl x.L) ∗ F).Satisfies) :
    wpS (sR ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (olS 59 3 x.old) ∗ F).Satisfies := by
  simp only [sR, List.cons_append, List.nil_append]
  rw [olS_sR]; simp only [cellsAt]
  xstep
  · refine wpS_conseq (fun m hm => ?_) (h _ el_keeps)
    subst_vars
    try rw [h10] at hm
    rw [h11] at hm
    rw [lg_eq (Y := nb (xOf x.inl) >>> 8) (M := 4096#64) (MX := 22#64)
      (y := xOf x.inl / 2 ^ C_PAIR_DIVLOG) (mn := C_PAIR_MINLOG) (mx := C_PAIR_MAXLOG_SM)
      (div_toNat x.inl 8 : (nb (xOf x.inl) >>> 8).toNat = xOf x.inl / 2 ^ C_PAIR_DIVLOG)
      (by decide) (by decide) (by decide) (by decide) (by decide)] at hm
    rw [show logOf (xOf x.inl / 2 ^ C_PAIR_DIVLOG) C_PAIR_MINLOG C_PAIR_MAXLOG_SM = lgPairM (small x.L).toLMap x.inl from rfl] at hm
    have hr : C_PAIR_MINLOG ≤ lgPairM (small x.L).toLMap x.inl ∧ lgPairM (small x.L).toLMap x.inl ≤ C_PAIR_MAXLOG_SM := logOf_range (xOf x.inl / 2 ^ C_PAIR_DIVLOG) C_PAIR_MINLOG C_PAIR_MAXLOG_SM (by decide) (by decide)
    have hL : lgPairM (small x.L).toLMap x.inl < 32 := by have := hr.2; simp only [C_PAIR_MAXLOG_SM] at this; omega
    rw [cnt_eq (by omega), shl1_eq (by omega), mask_eq (by omega), sh_eq (by omega) (by decide)] at hm
    rw [slS_sR]; el_post
    xsep hm
  · exact dec_ne (by decide)

set_option maxHeartbeats 4000000 in
theorem run_sM {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (x : Args)
    (F : SepProp) (g : BitVec 32) {s : MachineData}
    (hS : WrOK s.regs.r14.toBitVec 4096) (h10 : s.regs.r10.toBitVec = x.W)
    (h11 : s.regs.r11.toBitVec = nb (xOf x.inl))
    (h : ∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec (slS 62 4 x.W x.inl x.L) ∗ (u32At s.regs.r14.toBitVec S_OVL_GEN (BitVec.ofNat 32 1) ∗ F)).Satisfies) :
    wpS (sM ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (olS 62 4 x.old) ∗ (u32At s.regs.r14.toBitVec S_OVL_GEN g ∗ F)).Satisfies := by
  simp only [sM, List.cons_append, List.nil_append]
  rw [olS_sM]; simp only [cellsAt, u32At, S_OVL_GEN]
  xstep
  · refine wpS_conseq (fun m hm => ?_) (h _ el_keeps)
    subst_vars
    try rw [h10] at hm
    rw [h11] at hm
    rw [lg_eq (Y := nb (xOf x.inl) >>> 8) (M := 4096#64) (MX := 21#64)
      (y := xOf x.inl / 2 ^ C_LOCAL_DIVLOG) (mn := C_LOCAL_MINLOG) (mx := C_LOCAL_MAXLOG)
      (div_toNat x.inl 8 : (nb (xOf x.inl) >>> 8).toNat = xOf x.inl / 2 ^ C_LOCAL_DIVLOG)
      (by decide) (by decide) (by decide) (by decide) (by decide)] at hm
    rw [show logOf (xOf x.inl / 2 ^ C_LOCAL_DIVLOG) C_LOCAL_MINLOG C_LOCAL_MAXLOG = lgLocal x.inl from rfl] at hm
    have hr : C_LOCAL_MINLOG ≤ lgLocal x.inl ∧ lgLocal x.inl ≤ C_LOCAL_MAXLOG := logOf_range (xOf x.inl / 2 ^ C_LOCAL_DIVLOG) C_LOCAL_MINLOG C_LOCAL_MAXLOG (by decide) (by decide)
    have hL : lgLocal x.inl < 32 := by have := hr.2; simp only [C_LOCAL_MAXLOG] at this; omega
    rw [cnt_eq (by omega), shl1_eq (by omega), mask_eq (by omega), sh_eq (by omega) (by decide)] at hm
    rw [slS_sM]; el_post
    xsep hm
  · exact dec_ne (by decide)

set_option maxHeartbeats 4000000 in
/-- The INST block of the small path (`sSJ`), as `run_cS`: the side tables' log at most `C_SIDE_MAXLOG_SM` (20),
INST's clamped to `IM_LOG16`, the forward branch to `entry_layout__im1` (`hgo` continues there). -/
theorem run_sS {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (x : Args)
    (F : SepProp) {s : MachineData}
    (hgo : ∀ (s' : MachineData) (M' : DataMem → Prop), wpS ((sH ++ sZ0) ++ rest) Q E s' M' →
      ExitS E (Kraken.Labels.label! "entry_layout__im1") s' M')
    (hS : WrOK s.regs.r14.toBitVec 4096) (h10 : s.regs.r10.toBitVec = x.W)
    (h11 : s.regs.r11.toBitVec = nb (xOf x.inl))
    (h : ∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec (slS 66 15 x.W x.inl x.L) ∗ F).Satisfies) :
    wpS (sSJ ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (olS 66 15 x.old) ∗ F).Satisfies := by
  simp only [sSJ, sS, sJ, sH, sZ0, List.cons_append, List.nil_append]
  rw [olS_sS]; simp only [cellsAt]
  have hr : C_SIDE_MINLOG ≤ lgSideM (small x.L).toLMap x.inl ∧ lgSideM (small x.L).toLMap x.inl ≤ C_SIDE_MAXLOG_SM := logOf_range (xOf x.inl / 2 ^ C_SIDE_DIVLOG) C_SIDE_MINLOG C_SIDE_MAXLOG_SM (by decide) (by decide)
  have hL : lgSideM (small x.L).toLMap x.inl < 32 := by have := hr.2; simp only [C_SIDE_MAXLOG_SM] at this; omega
  have hL3 : 3 ≤ lgSideM (small x.L).toLMap x.inl := by have := hr.1; simp only [C_SIDE_MINLOG] at this; omega
  xstep
  ·
    rename_i hle
    refine hgo _ _ ?_
    simp only [sH, sZ0, List.cons_append, List.nil_append]
    xstep
    refine wpS_conseq (fun m hm => ?_) (h _ el_keeps)
    subst_vars
    rw [h10, h11] at hm
    rw [h11] at hle
    rw [lg_eq (Y := nb (xOf x.inl) >>> 10) (M := 1024#64) (MX := 20#64)
      (y := xOf x.inl / 2 ^ C_SIDE_DIVLOG) (mn := C_SIDE_MINLOG) (mx := C_SIDE_MAXLOG_SM)
      (div_toNat x.inl 10 : (nb (xOf x.inl) >>> 10).toNat = xOf x.inl / 2 ^ C_SIDE_DIVLOG)
      (by decide) (by decide) (by decide) (by decide) (by decide)] at hm hle
    rw [show logOf (xOf x.inl / 2 ^ C_SIDE_DIVLOG) C_SIDE_MINLOG C_SIDE_MAXLOG_SM = lgSideM (small x.L).toLMap x.inl from rfl] at hm hle
    have h21 := ult21_ge (by omega) hle
    rw [cnt_eq (by omega), shl1_eq (by omega), mask_eq (by omega), sh_eq (by omega) (by decide)] at hm
    rw [im_half_eq (by omega), (im_masks hL3 (by omega)).1, (im_masks hL3 (by omega)).2, im_idx hL3 (by omega)] at hm
    rw [slS_sS, ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM_of_le h21]; el_post
    xsep hm
  ·
    rename_i hgt _ _ _ _ _ _ _ _ _ _
    refine wpS_conseq (fun m hm => ?_) (h _ el_keeps)
    subst_vars
    rw [h10, h11] at hm
    rw [h11] at hgt
    rw [lg_eq (Y := nb (xOf x.inl) >>> 10) (M := 1024#64) (MX := 20#64)
      (y := xOf x.inl / 2 ^ C_SIDE_DIVLOG) (mn := C_SIDE_MINLOG) (mx := C_SIDE_MAXLOG_SM)
      (div_toNat x.inl 10 : (nb (xOf x.inl) >>> 10).toNat = xOf x.inl / 2 ^ C_SIDE_DIVLOG)
      (by decide) (by decide) (by decide) (by decide) (by decide)] at hm hgt
    rw [show logOf (xOf x.inl / 2 ^ C_SIDE_DIVLOG) C_SIDE_MINLOG C_SIDE_MAXLOG_SM = lgSideM (small x.L).toLMap x.inl from rfl] at hm hgt
    have h21 := ult21_lt (by omega) hgt
    rw [cnt_eq (by omega), shl1_eq (by omega), mask_eq (by omega), sh_eq (by omega) (by decide)] at hm
    rw [slS_sS, ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM_of_gt h21]
    simp only [ConLecheX86.Hand.Prove.F0.MemoLayout.IM_LOG16]
    rw [show nb (2 ^ 21 * 8 - 64) >>> 6 = 262143#64 by decide, show nb (2 ^ 21 * 8 - 32) >>> 5 = 524287#64 by decide]
    el_post
    simp only [BitVec.add_assoc]
    simp only [nb, BitVec.reduceAdd]
    try simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
    xsep hm
  · exact dec_ne (by decide)

set_option maxHeartbeats 4000000 in
theorem run_sZ1 {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (x : Args)
    (F : SepProp) {s : MachineData}
    (hS : WrOK s.regs.r14.toBitVec 4096) (h10 : s.regs.r10.toBitVec = x.W)
    (h11 : s.regs.r11.toBitVec = nb (xOf x.inl))
    (h : ∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec (slS 81 14 x.W x.inl x.L) ∗ F).Satisfies) :
    wpS (sZ1 ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (olS 81 14 x.old) ∗ F).Satisfies := by
  simp only [sZ1, List.cons_append, List.nil_append]
  rw [olS_sZ1]; simp only [cellsAt]
  xstep
  refine wpS_conseq (fun m hm => ?_) (h _ el_keeps)
  subst_vars
  try rw [h10] at hm
  rw [slS_sZ1]; el_post
  try simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
  xsep hm

set_option maxHeartbeats 4000000 in
theorem run_sZ2 {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (x : Args)
    (F : SepProp) {s : MachineData}
    (hS : WrOK s.regs.r14.toBitVec 4096) (h10 : s.regs.r10.toBitVec = x.W)
    (h11 : s.regs.r11.toBitVec = nb (xOf x.inl))
    (h : ∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec (slS 95 17 x.W x.inl x.L) ∗ F).Satisfies) :
    wpS (sZ2 ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (olS 95 17 x.old) ∗ F).Satisfies := by
  simp only [sZ2, List.cons_append, List.nil_append]
  rw [olS_sZ2]; simp only [cellsAt]
  xstep
  refine wpS_conseq (fun m hm => ?_) (h _ el_keeps)
  subst_vars
  try rw [h10] at hm
  rw [slS_sZ2]; el_post
  try simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
  xsep hm

set_option maxHeartbeats 4000000 in
theorem run_sZ3 {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (x : Args)
    (F : SepProp) {s : MachineData}
    (hS : WrOK s.regs.r14.toBitVec 4096) (h10 : s.regs.r10.toBitVec = x.W)
    (h11 : s.regs.r11.toBitVec = nb (xOf x.inl))
    (h : ∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec (slS 112 15 x.W x.inl x.L) ∗ F).Satisfies) :
    wpS (sZ3 ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (olS 112 15 x.old) ∗ F).Satisfies := by
  simp only [sZ3, List.cons_append, List.nil_append]
  rw [olS_sZ3]; simp only [cellsAt]
  xstep
  refine wpS_conseq (fun m hm => ?_) (h _ el_keeps)
  subst_vars
  try rw [h10] at hm
  rw [slS_sZ3]; el_post
  try simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
  xsep hm

end ConLecheX86.F2.Prove.F0.LayoutJoin
