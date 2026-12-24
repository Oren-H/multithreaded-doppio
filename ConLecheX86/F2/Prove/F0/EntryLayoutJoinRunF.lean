import ConLecheX86.F2.Prove.F0.EntryLayoutJoinSlices

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (at' nb xOf logOf cellsAt hotLimit Args lg_eq cnt_eq shl1_eq mask_eq lim_eq sh_eq
  half_eq dec_ne kfp_toNat div_toNat logOf_range)
open ConLecheX86.Prove.F0.LayoutM (lgAppM lgLamM lgPiM lgGenM lgSideM)
open ConLecheX86.F2.Prove.F0.LayoutMap
open ConLecheX86.F2.Prove.F0.LayoutM (lgXM lgPairM lgT2M lgT1M limOf)
open ConLecheX86.F2.Prove.F0.LayoutCapM
open ConLecheX86.F2.Prove.F0.LayoutJoinM
open ConLecheX86.F2.Prove.F0.TappLimit (tappLimit tlim_eq tlim_eq')

namespace ConLecheX86.F2.Prove.F0.LayoutJoin

/-- T_APP's slot-index mask (`movq %rsi, %r8; shrq $2, %r8`): the mask `(2^L - 1) << 2` shifted back. -/
theorem maski_eq {L : Nat} (h : L < 62) : nb ((2 ^ L - 1) * 2 ^ 2) >>> 2 = nb (2 ^ L - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hP : 2 ^ L < 2 ^ 62 := Nat.pow_lt_pow_right (by decide) h
  have h1 : (2 ^ L - 1) * 2 ^ 2 < 2 ^ 64 := by
    have e : (2 : Nat) ^ 64 = 2 ^ 62 * 2 ^ 2 := by decide
    rw [e]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by decide)
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (by decide)]

/-- T_APP's capacity (`addq $1, %r8`): `2^L`. -/
theorem capi_eq {L : Nat} (h : L < 62) : nb (2 ^ L - 1) + 1#64 = nb (2 ^ L) := by
  apply BitVec.eq_of_toNat_eq
  have hP : 2 ^ L < 2 ^ 62 := Nat.pow_lt_pow_right (by decide) h
  have h0 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- T_APP's index shift (`leaq 2(%rdi), %r8`): the shift plus 2, no wrap. -/
theorem shi_eq {k : Nat} (h : k + 2 < 2 ^ 64) : nb k + 2#64 = nb (k + 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem run_c0 {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (x : Args)
    (F : SepProp) {s : MachineData}
    (hS : WrOK s.regs.r14.toBitVec 4096) (h10 : s.regs.r10.toBitVec = x.W)
    (h11 : s.regs.r11.toBitVec = nb (xOf x.inl))
    (h : ∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec (slF 0 7 x.W x.inl) ∗ F).Satisfies) :
    wpS (c0 ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (olF 0 7 x.old) ∗ F).Satisfies := by
  simp only [c0, List.cons_append, List.nil_append]
  rw [olF_c0]; simp only [cellsAt]
  xstep
  refine wpS_conseq (fun m hm => ?_) (h _ el_keeps)
  subst_vars
  rw [slF_c0]; el_post
  xsep hm

set_option maxHeartbeats 4000000 in
theorem run_cA {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (x : Args)
    (F : SepProp) (g : BitVec 32) {s : MachineData}
    (hS : WrOK s.regs.r14.toBitVec 4096) (h10 : s.regs.r10.toBitVec = x.W)
    (h11 : s.regs.r11.toBitVec = nb (xOf x.inl))
    (h : ∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec (slF 7 9 x.W x.inl) ∗
      (satC s.regs.r14.toBitVec (BitVec.ofNat 32 HEIGHT_FIELD) 4294967296#64 ∗ F)).Satisfies) :
    wpS (cA ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (olF 7 9 x.old) ∗
      (satC s.regs.r14.toBitVec g 0#64 ∗ F)).Satisfies := by
  simp only [cA, List.cons_append, List.nil_append]
  rw [olF_cA]; rw [satC_old]; simp only [cellsAt]
  xstep
  · refine wpS_conseq (fun m hm => ?_) (h _ el_keeps)
    subst_vars
    rw [h10, h11] at hm
    rw [lg_eq (Y := (nb (xOf x.inl) * 45875#64) >>> 16) (M := 268435456#64) (MX := 31#64)
      (y := C_TAPP_KFP * xOf x.inl / 2 ^ C_KFP_SHIFT) (mn := C_TAPP_MINLOG) (mx := C_TINT_MAXLOG)
      (kfp_toNat x.inl (K := 45875#64) (kfp := C_TAPP_KFP) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide)] at hm
    rw [show logOf (C_TAPP_KFP * xOf x.inl / 2 ^ C_KFP_SHIFT) C_TAPP_MINLOG C_TINT_MAXLOG = lgAppM full.toLMap x.inl
      from rfl] at hm
    have hr : C_TAPP_MINLOG ≤ lgAppM full.toLMap x.inl ∧ lgAppM full.toLMap x.inl ≤ C_TINT_MAXLOG := logOf_range (C_TAPP_KFP * xOf x.inl / 2 ^ C_KFP_SHIFT) C_TAPP_MINLOG C_TINT_MAXLOG (by decide) (by decide)
    have hL : lgAppM full.toLMap x.inl < 32 := by have := hr.2; simp only [C_TINT_MAXLOG] at this; omega
    rw [cnt_eq (by omega), shl1_eq (by omega), mask_eq (by omega)] at hm
    first
      | rw [tlim_eq (by omega)] at hm
      | rw [tlim_eq' (by omega)] at hm
    rw [sh_eq (by omega) (by decide)] at hm
    rw [maski_eq (by omega), shi_eq (by omega)] at hm
    rw [slF_cA, satC_new]; el_post
    xsep hm
  · exact dec_ne (by decide)

set_option maxHeartbeats 4000000 in
theorem run_cL {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (x : Args)
    (F : SepProp) {s : MachineData}
    (hS : WrOK s.regs.r14.toBitVec 4096) (h10 : s.regs.r10.toBitVec = x.W)
    (h11 : s.regs.r11.toBitVec = nb (xOf x.inl))
    (h : ∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec (slF 16 8 x.W x.inl) ∗ F).Satisfies) :
    wpS (cL ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (olF 16 8 x.old) ∗ F).Satisfies := by
  simp only [cL, List.cons_append, List.nil_append]
  rw [olF_cL]; simp only [cellsAt]
  xstep
  · refine wpS_conseq (fun m hm => ?_) (h _ el_keeps)
    subst_vars
    rw [h10, h11] at hm
    rw [lg_eq (Y := (nb (xOf x.inl) * 2949#64) >>> 16) (M := 67108864#64) (MX := 31#64)
      (y := C_TLAM_KFP * xOf x.inl / 2 ^ C_KFP_SHIFT) (mn := C_TLAM_MINLOG) (mx := C_TINT_MAXLOG)
      (kfp_toNat x.inl (K := 2949#64) (kfp := C_TLAM_KFP) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide)] at hm
    rw [show logOf (C_TLAM_KFP * xOf x.inl / 2 ^ C_KFP_SHIFT) C_TLAM_MINLOG C_TINT_MAXLOG = lgLamM full.toLMap x.inl
      from rfl] at hm
    have hr : C_TLAM_MINLOG ≤ lgLamM full.toLMap x.inl ∧ lgLamM full.toLMap x.inl ≤ C_TINT_MAXLOG := logOf_range (C_TLAM_KFP * xOf x.inl / 2 ^ C_KFP_SHIFT) C_TLAM_MINLOG C_TINT_MAXLOG (by decide) (by decide)
    have hL : lgLamM full.toLMap x.inl < 32 := by have := hr.2; simp only [C_TINT_MAXLOG] at this; omega
    rw [cnt_eq (by omega), shl1_eq (by omega), mask_eq (by omega), lim_eq (by omega)] at hm
    try rw [sh_eq (by omega) (by decide)] at hm
    rw [maski_eq (by omega)] at hm
    try rw [capi_eq (by omega)] at hm
    rw [slF_cL]; el_post
    xsep hm
  · exact dec_ne (by decide)

set_option maxHeartbeats 4000000 in
theorem run_cI {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (x : Args)
    (F : SepProp) {s : MachineData}
    (hS : WrOK s.regs.r14.toBitVec 4096) (h10 : s.regs.r10.toBitVec = x.W)
    (h11 : s.regs.r11.toBitVec = nb (xOf x.inl))
    (h : ∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec (slF 24 8 x.W x.inl) ∗ F).Satisfies) :
    wpS (cI ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (olF 24 8 x.old) ∗ F).Satisfies := by
  simp only [cI, List.cons_append, List.nil_append]
  rw [olF_cI]; simp only [cellsAt]
  xstep
  · refine wpS_conseq (fun m hm => ?_) (h _ el_keeps)
    subst_vars
    rw [h10, h11] at hm
    rw [lg_eq (Y := (nb (xOf x.inl) * 2425#64) >>> 16) (M := 16777216#64) (MX := 31#64)
      (y := C_TPI_KFP * xOf x.inl / 2 ^ C_KFP_SHIFT) (mn := C_TPI_MINLOG) (mx := C_TINT_MAXLOG)
      (kfp_toNat x.inl (K := 2425#64) (kfp := C_TPI_KFP) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide)] at hm
    rw [show logOf (C_TPI_KFP * xOf x.inl / 2 ^ C_KFP_SHIFT) C_TPI_MINLOG C_TINT_MAXLOG = lgPiM full.toLMap x.inl
      from rfl] at hm
    have hr : C_TPI_MINLOG ≤ lgPiM full.toLMap x.inl ∧ lgPiM full.toLMap x.inl ≤ C_TINT_MAXLOG := logOf_range (C_TPI_KFP * xOf x.inl / 2 ^ C_KFP_SHIFT) C_TPI_MINLOG C_TINT_MAXLOG (by decide) (by decide)
    have hL : lgPiM full.toLMap x.inl < 32 := by have := hr.2; simp only [C_TINT_MAXLOG] at this; omega
    rw [cnt_eq (by omega), shl1_eq (by omega), mask_eq (by omega), lim_eq (by omega)] at hm
    try rw [sh_eq (by omega) (by decide)] at hm
    rw [maski_eq (by omega)] at hm
    try rw [capi_eq (by omega)] at hm
    rw [slF_cI]; el_post
    xsep hm
  · exact dec_ne (by decide)

set_option maxHeartbeats 4000000 in
theorem run_cG {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (x : Args)
    (F : SepProp) {s : MachineData}
    (hS : WrOK s.regs.r14.toBitVec 4096) (h10 : s.regs.r10.toBitVec = x.W)
    (h11 : s.regs.r11.toBitVec = nb (xOf x.inl))
    (h : ∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec (slF 32 6 x.W x.inl) ∗ F).Satisfies) :
    wpS (cG ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (olF 32 6 x.old) ∗ F).Satisfies := by
  simp only [cG, List.cons_append, List.nil_append]
  rw [olF_cG]; simp only [cellsAt]
  xstep
  · refine wpS_conseq (fun m hm => ?_) (h _ el_keeps)
    subst_vars
    rw [h10, h11] at hm
    rw [lg_eq (Y := (nb (xOf x.inl) * 2097#64) >>> 16) (M := 8388608#64) (MX := 31#64)
      (y := C_TGEN_KFP * xOf x.inl / 2 ^ C_KFP_SHIFT) (mn := C_TGEN_MINLOG) (mx := C_TINT_MAXLOG)
      (kfp_toNat x.inl (K := 2097#64) (kfp := C_TGEN_KFP) (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide)] at hm
    rw [show logOf (C_TGEN_KFP * xOf x.inl / 2 ^ C_KFP_SHIFT) C_TGEN_MINLOG C_TINT_MAXLOG = lgGenM full.toLMap x.inl
      from rfl] at hm
    have hr : C_TGEN_MINLOG ≤ lgGenM full.toLMap x.inl ∧ lgGenM full.toLMap x.inl ≤ C_TINT_MAXLOG := logOf_range (C_TGEN_KFP * xOf x.inl / 2 ^ C_KFP_SHIFT) C_TGEN_MINLOG C_TINT_MAXLOG (by decide) (by decide)
    have hL : lgGenM full.toLMap x.inl < 32 := by have := hr.2; simp only [C_TINT_MAXLOG] at this; omega
    rw [cnt_eq (by omega), shl1_eq (by omega), mask_eq (by omega), lim_eq (by omega),
      sh_eq (by omega) (by decide)] at hm
    rw [slF_cG]; el_post
    xsep hm
  · exact dec_ne (by decide)

set_option maxHeartbeats 4000000 in
theorem run_cX {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (x : Args)
    (F : SepProp) {s : MachineData}
    (hS : WrOK s.regs.r14.toBitVec 4096) (h10 : s.regs.r10.toBitVec = x.W)
    (h11 : s.regs.r11.toBitVec = nb (xOf x.inl))
    (h : ∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec (slF 38 4 x.W x.inl) ∗ F).Satisfies) :
    wpS (cX ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (olF 38 4 x.old) ∗ F).Satisfies := by
  simp only [cX, List.cons_append, List.nil_append]
  rw [olF_cX]; simp only [cellsAt]
  xstep
  · refine wpS_conseq (fun m hm => ?_) (h _ el_keeps)
    subst_vars
    rw [h10, h11] at hm
    rw [lg_eq (Y := nb (xOf x.inl) >>> 8) (M := 16777216#64) (MX := 31#64)
      (y := xOf x.inl / 2 ^ C_XMAP_DIVLOG) (mn := C_XMAP_MINLOG) (mx := C_XMAP_MAXLOG)
      (div_toNat x.inl 8 : (nb (xOf x.inl) >>> 8).toNat = xOf x.inl / 2 ^ C_XMAP_DIVLOG)
      (by decide) (by decide) (by decide) (by decide) (by decide)] at hm
    rw [show logOf (xOf x.inl / 2 ^ C_XMAP_DIVLOG) C_XMAP_MINLOG C_XMAP_MAXLOG = lgXM full x.inl from rfl] at hm
    have hr : C_XMAP_MINLOG ≤ lgXM full x.inl ∧ lgXM full x.inl ≤ C_XMAP_MAXLOG := logOf_range (xOf x.inl / 2 ^ C_XMAP_DIVLOG) C_XMAP_MINLOG C_XMAP_MAXLOG (by decide) (by decide)
    have hL : lgXM full x.inl < 32 := by have := hr.2; simp only [C_XMAP_MAXLOG] at this; omega
    rw [cnt_eq (by omega), shl1_eq (by omega), mask_eq (by omega), half_eq (by omega), sh_eq (by omega) (by decide)] at hm
    rw [slF_cX]; el_post
    xsep hm
  · exact dec_ne (by decide)

set_option maxHeartbeats 4000000 in
theorem run_cR {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (x : Args)
    (F : SepProp) {s : MachineData}
    (hS : WrOK s.regs.r14.toBitVec 4096) (h10 : s.regs.r10.toBitVec = x.W)
    (h11 : s.regs.r11.toBitVec = nb (xOf x.inl))
    (h : ∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec (slF 52 5 x.W x.inl) ∗ F).Satisfies) :
    wpS (cR ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (olF 52 5 x.old) ∗ F).Satisfies := by
  simp only [cR, List.cons_append, List.nil_append]
  rw [olF_cR]; simp only [cellsAt]
  rw [room_halves]
  xstep
  · refine wpS_conseq (fun m hm => ?_) (h _ el_keeps)
    subst_vars
    rw [h10, h11] at hm
    rw [lg_eq (Y := nb (xOf x.inl) >>> 8) (M := 65536#64) (MX := 26#64)
      (y := xOf x.inl / 2 ^ C_PAIR_DIVLOG) (mn := C_PAIR_MINLOG) (mx := C_PAIR_MAXLOG)
      (div_toNat x.inl 8 : (nb (xOf x.inl) >>> 8).toNat = xOf x.inl / 2 ^ C_PAIR_DIVLOG)
      (by decide) (by decide) (by decide) (by decide) (by decide)] at hm
    rw [show logOf (xOf x.inl / 2 ^ C_PAIR_DIVLOG) C_PAIR_MINLOG C_PAIR_MAXLOG = lgPairM full x.inl from rfl] at hm
    have hr : C_PAIR_MINLOG ≤ lgPairM full x.inl ∧ lgPairM full x.inl ≤ C_PAIR_MAXLOG := logOf_range (xOf x.inl / 2 ^ C_PAIR_DIVLOG) C_PAIR_MINLOG C_PAIR_MAXLOG (by decide) (by decide)
    have hL : lgPairM full x.inl < 32 := by have := hr.2; simp only [C_PAIR_MAXLOG] at this; omega
    rw [cnt_eq (by omega), shl1_eq (by omega), mask_eq (by omega), sh_eq (by omega) (by decide)] at hm
    rw [slF_cR]; el_post
    rw [room_new]
    xsep hm
  · exact dec_ne (by decide)

omit [XHost] in
/-- The clamp's test `cmpq $21; jbe`, taken: the log is at most 21. -/
theorem ult21_ge {m : Nat} (hm : m < 64) (h : (21#64).ult (nb m) = false) : m ≤ 21 := by
  have h' : ¬ (21#64).toNat < (nb m).toNat := of_decide_eq_false h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h'
  omega

omit [XHost] in
/-- The clamp's test, not taken: the log is above 21. -/
theorem ult21_lt {m : Nat} (hm : m < 64) (h : (21#64).ult (nb m) = true) : 21 < m := by
  have h' : (21#64).toNat < (nb m).toNat := of_decide_eq_true h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h'
  omega

omit [XHost] in
/-- Half the INST area's used bytes from its mask (`addq $16; shrq`): `((2^m - 1) * 16 + 16) / 2 = 2^m * 8`. -/
theorem im_half_eq {m : Nat} (h : m < 60) : (nb ((2 ^ m - 1) * 2 ^ 4) + 16#64) >>> 1 = nb (2 ^ m * 8) := by
  apply BitVec.eq_of_toNat_eq
  have hP : 2 ^ m < 2 ^ 60 := Nat.pow_lt_pow_right (by decide) h
  have h0 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have e : (2 : Nat) ^ 64 = 2 ^ 60 * 16 := by decide
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  rw [e]
  have h1 : (2 ^ m - 1) * 2 ^ 4 < 2 ^ 60 * 16 := by
    have : (2 : Nat) ^ 4 = 16 := by decide
    rw [this]; omega
  rw [Nat.mod_eq_of_lt h1]
  have h2 : ((2 ^ m - 1) * 2 ^ 4 + 16) = 2 ^ m * 16 := by
    have : (2 : Nat) ^ 4 = 16 := by decide
    rw [this, Nat.sub_mul, Nat.one_mul]; omega
  rw [h2, Nat.mod_eq_of_lt (by omega)]
  have : (2 : Nat) ^ 1 = 2 := by decide
  rw [this, Nat.mod_eq_of_lt (by omega)]
  omega

omit [XHost] in
/-- A subtraction of a constant that does not wrap. -/
theorem im_sub_eq {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) : nb a - BitVec.ofNat 64 b = nb (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have hb' : b < 2 ^ 64 := Nat.lt_of_le_of_lt hb ha
  have hab : a - b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le a b) ha
  simp only [nb, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb',
    Nat.mod_eq_of_lt hab]
  omega

omit [XHost] in
/-- The two tables' masks at a log `m` with `3 ≤ m < 60`. -/
theorem im_masks {m : Nat} (h1 : 3 ≤ m) (h2 : m < 60) :
    nb (2 ^ m * 8) - 32#64 = nb (2 ^ m * 8 - 32) ∧ nb (2 ^ m * 8) - 64#64 = nb (2 ^ m * 8 - 64) := by
  have hP : 2 ^ m < 2 ^ 60 := Nat.pow_lt_pow_right (by decide) h2
  have hQ : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) h1
  have e : (2 : Nat) ^ 3 = 8 := by decide
  rw [e] at hQ
  exact ⟨im_sub_eq (by omega) (by omega), im_sub_eq (by omega) (by omega)⟩

omit [XHost] in
/-- The first table's number of places less 1 from the second's (`leaq 1(%rax,%rax)`). -/
theorem im_idx {m : Nat} (h1 : 3 ≤ m) (h2 : m < 60) :
    nb (2 ^ m * 8 - 64) >>> 6 + nb (2 ^ m * 8 - 64) >>> 6 + 1#64 = nb (2 ^ m * 8 - 32) >>> 5 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 3 := ⟨m - 3, by omega⟩
  have hP : 2 ^ (j + 3) < 2 ^ 60 := Nat.pow_lt_pow_right (by decide) h2
  have e : 2 ^ (j + 3) = 2 ^ j * 8 := Nat.pow_add 2 j 3
  have h0 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  rw [e] at hP ⊢
  apply BitVec.eq_of_toNat_eq
  simp only [nb, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.reducePow]
  simp only [Nat.reducePow] at hP
  omega

set_option maxHeartbeats 4000000 in
/-- The INST block of the full path (`cSJ`): RULET's, LEQV's and INST's mask and shift at the side tables' log,
the clamp of INST's log to `IM_LOG16` (a forward branch to `entry_layout__im0`; `hgo` continues there), the two
tables' masks, the three bases, the second table's base and the level memo's base. Its fifteen words end at INST's
clamped log. -/
theorem run_cS {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (x : Args)
    (F : SepProp) {s : MachineData}
    (hgo : ∀ (s' : MachineData) (M' : DataMem → Prop), wpS ((cH ++ cZ0) ++ rest) Q E s' M' →
      ExitS E (Kraken.Labels.label! "entry_layout__im0") s' M')
    (hS : WrOK s.regs.r14.toBitVec 4096) (h10 : s.regs.r10.toBitVec = x.W)
    (h11 : s.regs.r11.toBitVec = nb (xOf x.inl))
    (h : ∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec (slF 61 15 x.W x.inl) ∗ F).Satisfies) :
    wpS (cSJ ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (olF 61 15 x.old) ∗ F).Satisfies := by
  simp only [cSJ, cS, cJ, cH, cZ0, List.cons_append, List.nil_append]
  rw [olF_cS]; simp only [cellsAt]
  have hr : C_SIDE_MINLOG ≤ lgSideM full.toLMap x.inl ∧ lgSideM full.toLMap x.inl ≤ C_SIDE_MAXLOG := logOf_range (xOf x.inl / 2 ^ C_SIDE_DIVLOG) C_SIDE_MINLOG C_SIDE_MAXLOG (by decide) (by decide)
  have hL : lgSideM full.toLMap x.inl < 32 := by have := hr.2; simp only [C_SIDE_MAXLOG] at this; omega
  have hL3 : 3 ≤ lgSideM full.toLMap x.inl := by have := hr.1; simp only [C_SIDE_MINLOG] at this; omega
  xstep
  ·
    rename_i hle
    refine hgo _ _ ?_
    simp only [cH, cZ0, List.cons_append, List.nil_append]
    xstep
    refine wpS_conseq (fun m hm => ?_) (h _ el_keeps)
    subst_vars
    rw [h10, h11] at hm
    rw [h11] at hle
    rw [lg_eq (Y := nb (xOf x.inl) >>> 10) (M := 1024#64) (MX := 24#64)
      (y := xOf x.inl / 2 ^ C_SIDE_DIVLOG) (mn := C_SIDE_MINLOG) (mx := C_SIDE_MAXLOG)
      (div_toNat x.inl 10 : (nb (xOf x.inl) >>> 10).toNat = xOf x.inl / 2 ^ C_SIDE_DIVLOG)
      (by decide) (by decide) (by decide) (by decide) (by decide)] at hm hle
    rw [show logOf (xOf x.inl / 2 ^ C_SIDE_DIVLOG) C_SIDE_MINLOG C_SIDE_MAXLOG = lgSideM full.toLMap x.inl from rfl] at hm hle
    have h21 := ult21_ge (by omega) hle
    rw [cnt_eq (by omega), shl1_eq (by omega), mask_eq (by omega), sh_eq (by omega) (by decide)] at hm
    rw [im_half_eq (by omega), (im_masks hL3 (by omega)).1, (im_masks hL3 (by omega)).2, im_idx hL3 (by omega)] at hm
    rw [slF_cS, ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM_of_le h21]; el_post
    xsep hm
  ·
    rename_i hgt _ _ _ _ _ _ _ _ _ _
    refine wpS_conseq (fun m hm => ?_) (h _ el_keeps)
    subst_vars
    rw [h10, h11] at hm
    rw [h11] at hgt
    rw [lg_eq (Y := nb (xOf x.inl) >>> 10) (M := 1024#64) (MX := 24#64)
      (y := xOf x.inl / 2 ^ C_SIDE_DIVLOG) (mn := C_SIDE_MINLOG) (mx := C_SIDE_MAXLOG)
      (div_toNat x.inl 10 : (nb (xOf x.inl) >>> 10).toNat = xOf x.inl / 2 ^ C_SIDE_DIVLOG)
      (by decide) (by decide) (by decide) (by decide) (by decide)] at hm hgt
    rw [show logOf (xOf x.inl / 2 ^ C_SIDE_DIVLOG) C_SIDE_MINLOG C_SIDE_MAXLOG = lgSideM full.toLMap x.inl from rfl] at hm hgt
    have h21 := ult21_lt (by omega) hgt
    rw [cnt_eq (by omega), shl1_eq (by omega), mask_eq (by omega), sh_eq (by omega) (by decide)] at hm
    rw [slF_cS, ConLecheX86.Hand.Prove.F0.MemoLayout.lgInstM_of_gt h21]
    simp only [ConLecheX86.Hand.Prove.F0.MemoLayout.IM_LOG16]
    rw [show nb (2 ^ 21 * 8 - 64) >>> 6 = 262143#64 by decide, show nb (2 ^ 21 * 8 - 32) >>> 5 = 524287#64 by decide]
    el_post
    simp only [BitVec.add_assoc]
    simp only [nb, BitVec.reduceAdd]
    xsep hm
  · exact dec_ne (by decide)

set_option maxHeartbeats 4000000 in
theorem run_cZ1 {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (x : Args)
    (F : SepProp) {s : MachineData}
    (hS : WrOK s.regs.r14.toBitVec 4096) (h10 : s.regs.r10.toBitVec = x.W)
    (h11 : s.regs.r11.toBitVec = nb (xOf x.inl))
    (h : ∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec (slF 76 13 x.W x.inl) ∗ F).Satisfies) :
    wpS (cZ1 ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (olF 76 13 x.old) ∗ F).Satisfies := by
  simp only [cZ1, List.cons_append, List.nil_append]
  rw [olF_cZ1]; simp only [cellsAt]
  xstep
  refine wpS_conseq (fun m hm => ?_) (h _ el_keeps)
  subst_vars
  rw [h10] at hm
  rw [slF_cZ1]; el_post
  try simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
  xsep hm

set_option maxHeartbeats 4000000 in
theorem run_cZ2 {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (x : Args)
    (F : SepProp) {s : MachineData}
    (hS : WrOK s.regs.r14.toBitVec 4096) (h10 : s.regs.r10.toBitVec = x.W)
    (h11 : s.regs.r11.toBitVec = nb (xOf x.inl))
    (h : ∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec (slF 89 15 x.W x.inl) ∗ F).Satisfies) :
    wpS (cZ2 ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (olF 89 15 x.old) ∗ F).Satisfies := by
  simp only [cZ2, List.cons_append, List.nil_append]
  rw [olF_cZ2]; simp only [cellsAt]
  xstep
  refine wpS_conseq (fun m hm => ?_) (h _ el_keeps)
  subst_vars
  rw [h10] at hm
  rw [slF_cZ2]; el_post
  try simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
  xsep hm

set_option maxHeartbeats 4000000 in
theorem run_cZ3 {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (x : Args)
    (F : SepProp) {s : MachineData}
    (hS : WrOK s.regs.r14.toBitVec 4096) (h10 : s.regs.r10.toBitVec = x.W)
    (h11 : s.regs.r11.toBitVec = nb (xOf x.inl))
    (h : ∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec (slF 104 20 x.W x.inl) ∗ F).Satisfies) :
    wpS (cZ3 ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (olF 104 20 x.old) ∗ F).Satisfies := by
  simp only [cZ3, List.cons_append, List.nil_append]
  rw [olF_cZ3]; simp only [cellsAt]
  xstep
  refine wpS_conseq (fun m hm => ?_) (h _ el_keeps)
  subst_vars
  rw [h10] at hm
  rw [slF_cZ3]; el_post
  try simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
  xsep hm

set_option maxHeartbeats 4000000 in
theorem run_cM {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (x : Args)
    (F : SepProp) (g : BitVec 32) {s : MachineData}
    (hS : WrOK s.regs.r14.toBitVec 4096) (h10 : s.regs.r10.toBitVec = x.W)
    (h11 : s.regs.r11.toBitVec = nb (xOf x.inl))
    (h : ∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec (slF 57 4 x.W x.inl) ∗ (u32At s.regs.r14.toBitVec S_OVL_GEN (BitVec.ofNat 32 1) ∗ F)).Satisfies) :
    wpS (cM ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (olF 57 4 x.old) ∗ (u32At s.regs.r14.toBitVec S_OVL_GEN g ∗ F)).Satisfies := by
  simp only [cM, List.cons_append, List.nil_append]
  rw [olF_cM]; simp only [cellsAt, u32At, S_OVL_GEN]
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
    rw [slF_cM]; el_post
    xsep hm
  · exact dec_ne (by decide)

set_option maxHeartbeats 4000000 in
theorem run_cN {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} (x : Args)
    (F : SepProp) (g : BitVec 32) {s : MachineData}
    (hS : WrOK s.regs.r14.toBitVec 4096) (h10 : s.regs.r10.toBitVec = x.W)
    (h11 : s.regs.r11.toBitVec = nb (xOf x.inl))
    (hB : WrOK (at' x.W W_ARENA + BitVec.ofNat 64 OFF_B1) 4)
    (h : ∀ s', Keeps s s' → wpS rest Q E s' (cellsAt s.regs.r14.toBitVec (slF 124 8 x.W x.inl) ∗
      (u32At (at' x.W W_ARENA) OFF_B1 0#32 ∗ F)).Satisfies) :
    wpS (cN ++ rest) Q E s (cellsAt s.regs.r14.toBitVec (olF 124 8 x.old) ∗
      (u32At (at' x.W W_ARENA) OFF_B1 g ∗ F)).Satisfies := by
  simp only [cN, List.cons_append, List.nil_append]
  rw [olF_cN]; simp only [cellsAt]
  simp only [u32At, at', W_ARENA, OFF_B1] at hB ⊢
  rw [← h10] at hB ⊢
  xstep 3
  rw [show s.regs.r10.toBitVec + 137438953476#64 = s.regs.r10.toBitVec + 137438953472#64 + 4#64 from by
    rw [BitVec.add_assoc]; rfl]
  generalize hA : s.regs.r10.toBitVec + 137438953472#64 = A at hB ⊢
  xstep
  refine wpS_conseq (fun m hm => ?_) (h _ el_keeps)
  subst hA
  subst_vars
  try rw [h10] at hm
  rw [slF_cN]; el_post
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm
  xsep hm

end ConLecheX86.F2.Prove.F0.LayoutJoin
