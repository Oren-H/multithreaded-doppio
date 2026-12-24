import ConLecheX86.F2.Prove.Nat.PowDownMath
import ConLecheX86.F2.Prove.Nat.PowDownCode
import X86WP.Rules.Gap.Bits

open Kraken.X64

open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Nat.PowDown

open ConLecheX86 ConLecheX86.Prove.Nat ConLecheX86.F2.Prove.Nat
open ConLecheX86.Pilot (natAddC)
open ConLecheX86.Prove.Nat.PowLimbs (Args powC frameTop FrameOK frame_of_entry sl_length slot_succ lsp_split any_base any_step
  pow_exh add_copy slot_wr slot_wr3 peel canon_pos m_eq len_pos fit take_split take_ne take_len toBV_ofNat_toNat mul_step wr_prefix
  pick pick_self pick_len lsp_join pick_take)

inductive Cut
  | entry
  | loop (i iR iT : Nat) (wR wT : List (BitVec 64))

variable [XHost]

set_option linter.unusedSectionVars false

/-- The registers at the loop's head: `R` in buffer `iR` (`rbx`), the spare `T` in buffer `iT` (slot `16(%rsp)`), the two buffers `0`
and `1` in some order; `a` at `rbp`, its length in `r13`. -/
def PowRegs (x : Args) (t : MachineData) (iR iT : Nat) (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  s.regs.rbx.toBitVec = x.slot iR ∧ s.regs.rbp.toBitVec = x.pa ∧ s.regs.r13.toBitVec = BitVec.ofNat 64 x.a.length ∧
  iR < 2 ∧ iT < 2 ∧ iR ≠ iT ∧
  3 * x.M ≤ x.lsp.length ∧ x.lsp.length < 2 ^ 53 ∧ 1 ≤ x.a.length ∧ x.a.length * x.e ≤ 2 ^ 22 ∧
  Canonical x.a

/-- The words at the loop's head: the buffers' lengths, `R = wR[0, nR)` canonical, not empty, the power of the bits taken. -/
def PowData (x : Args) (i : Nat) (wR wT : List (BitVec 64)) (nR : Nat) : Prop :=
  wR.length = x.M ∧ wT.length = x.M ∧ 1 ≤ nR ∧ nR ≤ x.M ∧ Canonical (wR.take nR) ∧
  natOfWords (wR.take nR) = natOfWords x.a ^ (x.e / 2 ^ i) ∧ 2 ^ i ≤ x.e

/-- The memory at the loop's head. -/
abbrev LoopMem (dg : Nat) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (i iR iT : Nat)
    (wR wT : List (BitVec 64)) (r : BitVec 64) : SepProp :=
  frameTop ra t r ∗ ((r + 16#64) ↦₆₄ x.slot iT) ∗ ((r + 8#64) ↦₆₄ BitVec.ofNat 64 x.M) ∗
    (r ↦₆₄ BitVec.ofNat 64 (2 ^ i + x.e % 2 ^ i)) ∗ memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 dg) dg ∗
    (((x.pa ↦₆₄ᵣ* x.a) ∗ (x.slot iR ↦₆₄* wR) ∗ (x.slot iT ↦₆₄* wT) ∗ (x.slot 2 ↦₆₄* x.sl 2) ∗
      (x.slot 3 ↦₆₄* x.lsp.drop (3 * x.M))) ∗ R)

def cuts (dg : Nat) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "nat_pow_limbs" | .loop .. => "nat_pow_limbs__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ powC.args x s ∧ powC.acc x s ∧
        X86WP.WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 64)) (dg + 72)
    | .loop i iR iT wR wT => fun s => PowRegs x t iR iT s ∧ PowData x i wR wT s.regs.r12.toBitVec.toNat ∧ powC.acc x s ∧
        FrameOK dg s.regs.rsp.toBitVec
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 64)) (dg + 64) ∗ (powC.pre x t.noMem ∗ R))
    | .loop i iR iT wR wT => fun s => SepProp.Satisfies (LoopMem dg x R ra t i iR iT wR wT s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 100
    | .loop i .. => fun _ => i + 1

/-! ## The entry: the frame, the room test, `R := a` -/

theorem r_entry {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 64 < 2 ^ 64)
    (hadd : natAddC.Meets dg (Kraken.Labels.label! "pilot_nat_add")) (x : Args)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts dg x R ra t).Region (powC.Outcome (dg + 64) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hdi, hsi, hdx, hcx, hr8, hk1, he1, hke, hl53, hca⟩, hacc, hW⟩ := hpre
  have hM : x.M = x.a.length * x.e + 1 := rfl
  have hek : x.e ≤ x.a.length * x.e := Nat.le_mul_of_pos_left _ hk1
  have hak : x.a.length ≤ x.a.length * x.e := Nat.le_mul_of_pos_right _ he1
  have em : s.regs.rsi.toBitVec * s.regs.rdx.toBitVec + 1#64 = BitVec.ofNat 64 x.M := by
    rw [hsi, hdx, m_eq]
  xrun hk
  ·
    have hc : s.regs.r8.toBitVec.ult (s.regs.rsi.toBitVec * s.regs.rdx.toBitVec + 1#64 +
        (s.regs.rsi.toBitVec * s.regs.rdx.toBitVec + 1#64) * 2#64) = false := by assumption
    have hle : 3 * x.M ≤ x.lsp.length := by
      rw [em, hr8] at hc
      simp only [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_add, decide_eq_false_iff_not] at hc
      lia
    have e1 : x.L + BitVec.ofNat 64 (8 * x.M) = x.slot 1 := by simp only [Args.slot, Nat.mul_one]
    have a0 : x.slot 0 = s.regs.rcx.toBitVec := by rw [hcx]; simp [Args.slot]
    have hsl0 := sl_length x 0 (by lia)
    have hF := frame_of_entry hdg hW
    obtain ⟨_, hG⟩ := hF
    rw [em, ConLecheX86.WordArrays.ofNat_mul8, hcx, e1, hdx]
    rw [show powC.pre x t.noMem = (x.pa ↦₆₄ᵣ* x.a) ∗ (x.L ↦₆₄* x.lsp) from rfl, lsp_split x hle]
    rw [peel _ dg (by lia)]
    xcallH hadd with (⟨x.pa, x.pa, x.slot 0, x.a, [], x.sl 0⟩ : ConLecheX86.Pilot.Args)
    case hd => lia
    case hmem =>
      simp only [natAddC, pointsToWords64RO_nil, SepProp.emp_sepConj]
      xnormt
      xent
    case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      refine ⟨hdi, hsi, hdi, rfl, a0.symm, ?_, by show x.a.length < 2 ^ 53; lia, by simp, by rw [hsl0]; lia⟩
      show BitVec.ofNat 64 x.M = _; rw [hsl0]
    case hend => intro _ _ _ h; exact h.elim
    case hacc =>
      refine ⟨hacc.1, X86WP.RdOK.zero _, ?_⟩
      rw [hsl0]; exact slot_wr x 0 hacc.2 (by lia)
    case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
    case hret =>
      intro s1 _
      refine wpS_open0 fun o1 h1 => ?_
      xrun hk
      obtain ⟨hl1, hr1, hv1, hc1⟩ := add_copy h1 (by rw [hsl0]; lia) hca
      have hr1' : s1.regs.rax.toBitVec.toNat ≤ x.a.length := hr1
      have hv1' : natOfWords (o1.take s1.regs.rax.toBitVec.toNat) = natOfWords x.a := hv1
      have hc1' : Canonical (o1.take s1.regs.rax.toBitVec.toNat) := hc1
      have hA : 0 < natOfWords x.a := canon_pos hca (by intro h; rw [h] at hk1; simp at hk1)
      have hn1 : 1 ≤ s1.regs.rax.toBitVec.toNat := by
        refine Nat.pos_of_ne_zero fun h0 => ?_
        rw [h0] at hv1'; simp at hv1'; lia
      have hlog := Nat.log2_self_le (show x.e ≠ 0 by lia)
      have hlog2 := @Nat.lt_log2_self x.e
      rw [Nat.pow_succ] at hlog2
      have hq : x.e / 2 ^ x.e.log2 = 1 := by
        apply Nat.div_eq_of_lt_le <;> lia
      have hs : 2 ^ x.e.log2 + x.e % 2 ^ x.e.log2 = x.e := by
        have := Nat.div_add_mod x.e (2 ^ x.e.log2)
        rw [hq] at this; lia
      xcut (.loop x.e.log2 0 1 o1 (x.sl 1))
      · refine ⟨⟨?_, by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, rfl, hkept, ?_, hdi, hsi, by decide, by decide, by decide, hle, hl53,
          hk1, hke, hca⟩, ⟨by rw [hl1, hsl0], sl_length x 1 (by lia), hn1, by lia, hc1', ?_, hlog⟩, hacc, frame_of_entry hdg hW⟩
        · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 56#64 + 56#64
          rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · show s.regs.rcx.toBitVec = x.slot 0; exact a0.symm
        · show natOfWords (o1.take s1.regs.rax.toBitVec.toNat) = _
          rw [hv1', hq, Nat.pow_one]
      · simp only [pointsToWords64RO_nil, SepProp.emp_sepConj] at hm
        rw [hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1, hsp] at hm
        simp only [LoopMem, frameTop]
        rw [hs, hsp]
        xnormt
        xsep hm
      · show x.e.log2 + 1 < 100
        have : x.e.log2 < 64 := (Nat.log2_lt (by lia)).mpr (by lia)
        lia
  ·
    xend
    refine pow_exh ?_ ?_ hdf hkept hm ?_
    · exact hsaved.2.2.2.2.1
    · exact hsaved.2.2.2.2.2
    · repeat (first | exact any_base | refine any_step ?_)

/-! ## The loop -/

set_option maxHeartbeats 1000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 64 < 2 ^ 64)
    (hsqr : natSqrOwnC.Meets dg (Kraken.Labels.label! "nat_sqr")) (hmul : natMulKeepC.Meets dg (Kraken.Labels.label! "nat_mul"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (i iR iT : Nat) (wR wT : List (BitVec 64)) :
    (cuts dg x R ra t).Region (powC.Outcome (dg + 64) x R ra t) (.loop i iR iT wR wT) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hbx, hbp, h13, hiR, hiT, hRT, hle, hl53, hk1, hke, hca⟩,
    ⟨hlR, hlT, hnR1, hnRM, hcR, hval, hie⟩, hacc, hW, hG⟩ := hpre
  have hM : x.M = x.a.length * x.e + 1 := rfl
  have hek : x.e ≤ x.a.length * x.e := Nat.le_mul_of_pos_left _ hk1
  have he1 : 1 ≤ x.e := Nat.le_trans (Nat.two_pow_pos i) hie
  have hA : 0 < natOfWords x.a := canon_pos hca (by intro h; rw [h] at hk1; simp at hk1)
  have hm : x.e % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
  have hi64 : i < 64 := by
    refine Nat.lt_of_not_le fun h => ?_
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) h
    lia
  have hs64 := mark_lt hi64 hm
  xrun hk
  ·
    have h0 : (BitVec.ofNat 64 (2 ^ i + x.e % 2 ^ i) == 1#64) = false := by assumption
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := by
      cases i with
      | zero => exact absurd h0 (by simp [Nat.mod_one])
      | succ j => exact ⟨j, rfl⟩
    have hR0 := canon_pos hcR (take_ne hnR1 (by lia))
    have hRR : natOfWords (wR.take s.regs.r12.toBitVec.toNat) * natOfWords (wR.take s.regs.r12.toBitVec.toNat) ≤
        natOfWords x.a ^ x.e := by
      rw [hval]; exact square_le _ _ _ hA
    have hfit := fit hcR hcR (take_ne hnR1 (by lia)) (take_ne hnR1 (by lia)) hRR (by lia)
    rw [take_len (by lia)] at hfit
    have hwR := slot_wr3 x iR (by lia) hacc.2 hle
    have hwT := slot_wr3 x iT (by lia) hacc.2 hle
    simp only [LoopMem, frameTop]
    rw [take_split (x.slot iR) wR s.regs.r12.toBitVec.toNat (by lia)]
    xcallH hsqr with (⟨x.slot iR, x.slot iT, wR.take s.regs.r12.toBitVec.toNat, wT⟩ : SqArgs)
    case hd => lia
    case hmem =>
      simp only [natSqrOwnC, lendC]
      xnormt
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      refine ⟨hbx, toBV_ofNat_toNat _ (take_len (l := wR) (show s.regs.r12.toBitVec.toNat ≤ wR.length by lia)).symm, rfl, ?_, ?_, ?_, ?_⟩
      · show BitVec.ofNat 64 x.M = BitVec.ofNat 64 wT.length; rw [hlT]
      · show 1 ≤ (wR.take _).length; rw [take_len (by lia)]; exact hnR1
      · show (wR.take _).length < 2 ^ 53; rw [take_len (by lia)]; lia
      · show wT.length < 2 ^ 53; lia
    case hend => intro _ _ _ h; exact h.elim
    case hacc =>
      refine ⟨X86WP.RdOK.of_wr (wr_prefix hwR ?_), ?_⟩
      · show 8 * (wR.take _).length ≤ _; rw [take_len (by lia)]; lia
      · show X86WP.WrOK (x.slot iT) (8 * wT.length); rw [hlT]; exact hwT
    case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
    case hret =>
      intro s1 _
      refine wpS_open fun o1 h1 => ?_
      have h1' := (sqrResult_iff _ _ _).mp h1
      obtain ⟨hl1, hr1, hr1M, hv1, hc1⟩ := mul_step h1' (by rw [take_len (by lia), hlT]; lia) hcR hcR hR0 hR0
      rw [take_len (by lia)] at hr1M
      have hr1' : 1 ≤ s1.regs.rax.toBitVec.toNat := hr1
      have hr1M' : s1.regs.rax.toBitVec.toNat ≤ s.regs.r12.toBitVec.toNat + s.regs.r12.toBitVec.toNat := hr1M
      have hv1' : natOfWords (o1.take s1.regs.rax.toBitVec.toNat) =
          natOfWords (wR.take s.regs.r12.toBitVec.toNat) * natOfWords (wR.take s.regs.r12.toBitVec.toNat) := hv1
      have hc1' : Canonical (o1.take s1.regs.rax.toBitVec.toNat) := hc1
      have hlo1 : o1.length = x.M := hl1.trans hlT
      xstep 5
      refine X86WP.wpS_bsr X86WP.RdM.reg64 X86WP.WrM.reg64 (fun h => ?_) (fun _ st1 => ?_)
      · exfalso
        have : (BitVec.ofNat 64 (2 ^ (j + 1) + x.e % 2 ^ (j + 1))).toNat = 0 := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs64] at this
        exact Nat.ne_of_gt (mark_pos _ _) this
      xnorm
      rw [mark_bsr hi64 hm]
      xstep 1
      refine X86WP.wpS_shl_cl (n := j + 1) ?_ hi64 X86WP.RdM.reg64 X86WP.WrM.reg64 (fun af of => ?_)
      · exact count_mask hi64
      xnorm
      rw [one_shl]
      xstep 1
      rw [mark_sub]
      xstep 1
      rw [mark_shr hi64]
      xstep 4
      rw [word_bit, word_next, hbx]
      have hj64 : j < 64 := by lia
      have hje : 2 ^ j ≤ x.e := Nat.le_trans (Nat.pow_le_pow_right (by decide) (by lia)) hie
      rw [hval] at hv1'
      xrun hk
      ·
        have hb0 : BitVec.ofNat 64 (2 ^ j * (x.e / 2 ^ j % 2)) = 0#64 := by assumption
        have hb := (word_bit_zero hj64).mp hb0
        xcut (.loop j iT iR o1 wR)
        · refine ⟨⟨hsp, hal, h14, h15, by first | rfl | exact hdf, hkept, rfl, hbp, h13, hiT, hiR, Ne.symm hRT, hle, hl53, hk1, hke, hca⟩,
            ⟨hlo1, hlR, hr1', by lia, hc1', ?_, hje⟩, hacc, hW, hG⟩
          show natOfWords (o1.take s1.regs.rax.toBitVec.toNat) = _
          rw [hv1', pow_square _ _ _ hb]
        · simp only [LoopMem, frameTop]
          rw [take_split (x.slot iR) wR s.regs.r12.toBitVec.toNat (by lia)]
          xnormt
          xsep hm
        · show j + 1 < j + 1 + 1; lia
      ·
        have hb0 : (BitVec.ofNat 64 (2 ^ j * (x.e / 2 ^ j % 2)) == 0#64) = false := by assumption
        have hb : x.e / 2 ^ j % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one (x.e / 2 ^ j) with h | h
          · exact absurd ((word_bit_zero hj64).mpr h) (by simpa using hb0)
          · exact h
        have hA2 := pow_times (natOfWords x.a) x.e j hb
        have hO0 := canon_pos hc1' (take_ne hr1' (by lia))
        have hAO : natOfWords x.a * natOfWords (o1.take s1.regs.rax.toBitVec.toNat) ≤ natOfWords x.a ^ x.e := by
          rw [hv1', hA2]; exact pow_le _ _ j hA _ (Nat.le_refl _)
        have hfit2 := fit hca hc1' (by intro h; rw [h] at hk1; simp at hk1) (take_ne hr1' (by lia)) hAO (by lia)
        rw [take_len (by lia)] at hfit2
        rw [take_split (x.slot iT) o1 s1.regs.rax.toBitVec.toNat (by lia)]
        have hjoin := take_split (x.slot iR) wR s.regs.r12.toBitVec.toNat (by lia)
        xcallH hmul with (⟨x.pa, x.slot iT, x.slot iR, x.a, o1.take s1.regs.rax.toBitVec.toNat, wR⟩ : MulArgs)
        case hd => lia
        case hmem =>
          simp only [natMulKeepC, lendC]
          rw [hjoin]
          xnormt
          xent
        case hal => exact hal
        case hdf => first | rfl | exact hdf
        case hargs =>
          refine ⟨hbp, h13, rfl, toBV_ofNat_toNat _ (take_len (l := o1) (show s1.regs.rax.toBitVec.toNat ≤ o1.length by lia)).symm,
            rfl, ?_, ?_, ?_, ?_⟩
          · show BitVec.ofNat 64 x.M = _; rw [hlR]
          · show x.a.length < 2 ^ 53; lia
          · show (o1.take _).length < 2 ^ 53; rw [take_len (by lia)]; lia
          · show wR.length < 2 ^ 53; lia
        case hend => intro _ _ _ h; exact h.elim
        case hacc =>
          refine ⟨hacc.1, X86WP.RdOK.of_wr (wr_prefix hwT ?_), ?_⟩
          · show 8 * (o1.take _).length ≤ _; rw [take_len (by lia)]; lia
          · show X86WP.WrOK (x.slot iR) (8 * wR.length); rw [hlR]; exact hwR
        case hstk => exact ⟨X86WP.RdOK.of_wr hG, hG⟩
        case hret =>
          intro s2 _
          refine wpS_open fun o2 h2 => ?_
          obtain ⟨hl2, hr2, hr2M, hv2, hc2⟩ := mul_step h2 (by rw [take_len (by lia), hlR]; lia) hca hc1' hA hO0
          rw [take_len (by lia)] at hr2M
          have hr2' : 1 ≤ s2.regs.rax.toBitVec.toNat := hr2
          have hr2M' : s2.regs.rax.toBitVec.toNat ≤ x.a.length + s1.regs.rax.toBitVec.toNat := hr2M
          have hv2' : natOfWords (o2.take s2.regs.rax.toBitVec.toNat) =
              natOfWords x.a * natOfWords (o1.take s1.regs.rax.toBitVec.toNat) := hv2
          have hc2' : Canonical (o2.take s2.regs.rax.toBitVec.toNat) := hc2
          have hlo2 : o2.length = x.M := hl2.trans hlR
          xrun hk
          xcut (.loop j iR iT o2 o1)
          · refine ⟨⟨hsp, hal, h14, h15, by first | rfl | exact hdf, hkept, rfl, hbp, h13, hiR, hiT, hRT, hle, hl53, hk1, hke, hca⟩,
              ⟨hlo2, hlo1, hr2', by lia, hc2', ?_, hje⟩, hacc, hW, hG⟩
            show natOfWords (o2.take s2.regs.rax.toBitVec.toNat) = _
            rw [hv2', hv1', hA2]
          · simp only [LoopMem, frameTop]
            rw [take_split (x.slot iT) o1 s1.regs.rax.toBitVec.toNat (by lia)]
            xnormt
            xsep hm
          · show j + 1 < j + 1 + 1; lia
  ·
    have h0 : BitVec.ofNat 64 (2 ^ i + x.e % 2 ^ i) = 1#64 := by assumption
    have hi0 : i = 0 := by
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs64] at this
      have h1 : (1#64).toNat = 1 := rfl
      cases i with
      | zero => rfl
      | succ j =>
        have := Nat.two_pow_pos j
        rw [Nat.pow_succ] at *
        lia
    subst hi0
    have hR : natOfWords (wR.take s.regs.r12.toBitVec.toNat) = natOfWords x.a ^ x.e := by
      rw [hval, Nat.pow_zero, Nat.div_one]
    xend
    refine Or.inl ⟨rfl, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, h14, h15⟩, ?_⟩, hkept, trivial⟩
    · show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · apply sysv_ret_mem (by lia)
      have hl2 := sl_length x 2 (by lia)
      have l0 := pick_len (iR := iR) (iB := iT) hlR hlT hl2 0
      have l1 := pick_len (iR := iR) (iB := iT) hlR hlT hl2 1
      have l2 := pick_len (iR := iR) (iB := iT) hlR hlT hl2 2
      have hres : LimbRes x.L x.lsp.length (natOfWords x.a ^ x.e) s.regs.rbx.toBitVec s.regs.r12.toBitVec
          (pick iR iT wR wT (x.sl 2) 0 ++ (pick iR iT wR wT (x.sl 2) 1 ++ (pick iR iT wR wT (x.sl 2) 2 ++ x.lsp.drop (3 * x.M)))) := by
        refine ⟨?_, x.M * iR, hbx, ?_, ?_, ?_⟩
        · simp only [List.length_append, l0, l1, l2, List.length_drop]; lia
        · have := Nat.mul_le_mul_left x.M (show iR ≤ 2 by lia)
          lia
        · rw [pick_take x (by lia) hlR hlT hl2 hnRM]; exact hR
        · rw [pick_take x (by lia) hlR hlT hl2 hnRM]; exact hcR
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (X86WP.Heap.Entails.sepExists_right
          (pick iR iT wR wT (x.sl 2) 0 ++ (pick iR iT wR wT (x.sl 2) 1 ++ (pick iR iT wR wT (x.sl 2) 2 ++ x.lsp.drop (3 * x.M))))
          (SepProp.pure_intro hres))))) ?_
      rw [lsp_join x l0 l1 l2]
      rw [show dg + 64 = dg + 56 + 8 by lia, peel _ (dg + 56) (by lia),
        show dg + 56 = dg + 48 + 8 by lia, peel _ (dg + 48) (by lia),
        show dg + 48 = dg + 40 + 8 by lia, peel _ (dg + 40) (by lia),
        show dg + 40 = dg + 32 + 8 by lia, peel _ (dg + 32) (by lia),
        show dg + 32 = dg + 24 + 8 by lia, peel _ (dg + 24) (by lia),
        show dg + 24 = dg + 16 + 8 by lia, peel _ (dg + 16) (by lia),
        show dg + 16 = dg + 8 + 8 by lia, peel _ (dg + 8) (by lia), peel _ dg (by lia), hsp]
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (iR = 0 ∧ iT = 1) ∨ (iR = 1 ∧ iT = 0) := by lia
      all_goals
        simp only [pick, Nat.reduceEqDiff, ↓reduceIte]
        xnormt
        xsep hm

/-! ## The function -/

/-- **`nat_pow_limbs` meets `powC`** at every placement `k` of its blocks, given `pilot_nat_add`, `nat_sqr` and `nat_mul` meeting
their contracts with the grant `dg`: the composition of the two regions. -/
theorem nat_pow_limbs_meets_code {k : Nat} (hk : XInfixAt code k) (dg : Nat) (hdg : dg + 64 < 2 ^ 64)
    (hadd : natAddC.Meets dg (Kraken.Labels.label! "pilot_nat_add"))
    (hsqr : natSqrC.Meets dg (Kraken.Labels.label! "nat_sqr"))
    (hmul : natMulC.Meets dg (Kraken.Labels.label! "nat_mul")) :
    powC.Meets (dg + 64) (Kraken.Labels.label! "nat_pow_limbs") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have hsq := natSqrOwn_meets hsqr
  have hkeep := natMulKeep_meets hmul
  exact (cuts dg x R ra t).runs_label
    (fun | .entry => r_entry hk dg hdg hadd x R ra t
         | .loop i iR iT wR wT => r_loop hk dg hdg hsq hkeep x R ra t i iR iT wR wT)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk.2⟩ hmem

end ConLecheX86.F2.Prove.Nat.PowDown
