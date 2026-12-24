import ConLecheX86.F2.Prove.Kept.TypeBit
import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Kept.SideWalk

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept

open ConLecheX86.F2.Prove.Kept.TypeBit

namespace ConLecheX86.F2.Prove.Kept.InferPut

/-- `infer__pt1m:` (3 instructions). -/
def p0 : Program := ⸨prog|
infer__pt1m:
  leaq 5120(,%rbx,4), %rdx
  andq 1544(%r14), %rdx
  movq 1536(%r14), %r8⸩

/-- `infer__pprobe:` (14 instructions). -/
def p1 : Program := ⸨prog|
infer__pprobe:
  movq (%r8,%rdx), %rcx
  testq %rcx, %rcx
  je infer__pnew
  cmpl %ebx, %ecx
  je infer__pstore
  addq $8, %rdx
  testb $127, %dl
  jne infer__pprobe
  movl %eax, %esi
  movl %ebx, %edi
  callq kr_far_t1m
  movq %rax, %rdx
  movl %esi, %eax
  jmp infer__pprobe⸩

/-- `infer__pnew:` (5 instructions). -/
def p2 : Program := ⸨prog|
infer__pnew:
  movq 1560(%r14), %rcx
  cmpq 1568(%r14), %rcx
  jae infer__pdone
  addq $1, %rcx
  movq %rcx, 1560(%r14)⸩

/-- `infer__pstore:` (11 instructions). -/
def p3 : Program := ⸨prog|
infer__pstore:
  movl %ebx, %r10d
  shrl $6, %r10d
  movl %ebx, %ecx
  shrl %ecx
  movl $1, %r9d
  shll %cl, %r9d
  orl %r9d, -268435456(%r15,%r10,4)
  movl %eax, %ecx
  shlq $32, %rcx
  orq %rbx, %rcx
  movq %rcx, (%r8,%rdx)⸩

/-- `infer__pdone:` (2 instructions). -/
def p4 : Program := ⸨prog|
infer__pdone:
  popq %rbx
  retq⸩

/-- The piece's code: `infer`'s blocks from `infer__pt1m` to the end of `infer__pdone`. -/
def code : Program := p0 ++ p1 ++ p2 ++ p3 ++ p4

variable [XHost]

/-- The end of the piece: a return to `ra` from the state `s0` at `infer__pt1m`, `rsp` two cells above (the saved
word popped into `rbx`), `rbx` the saved word `b`, the other callee-saved registers and DF as at `s0`, and T1M's
image `m'` in place of the one at `s0`. -/
def Done (s0 : MachineData) (b : BitVec 64) (ra : Int64) (m' : SideImg) (F : SepProp) : MachineState → Prop :=
  fun st =>
  st.pc = ra ∧ st.data.regs.rsp.toBitVec = s0.regs.rsp.toBitVec + 16#64 ∧ st.data.regs.rbx.toBitVec = b ∧
    st.data.regs.rax = s0.regs.rax ∧ st.data.regs.rbp = s0.regs.rbp ∧ st.data.regs.r12 = s0.regs.r12 ∧
    st.data.regs.r13 = s0.regs.r13 ∧
    st.data.regs.r14 = s0.regs.r14 ∧ st.data.regs.r15 = s0.regs.r15 ∧ st.data.df = s0.df ∧ Kept s0 st.data ∧
    st.data.dmem ⊨ (s0.regs.rsp.toBitVec ↦₆₄ b) ∗ ((s0.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗
      (T1MCells s0.regs.r14.toBitVec m' ∗ F)

inductive PCut | t1m | probe (p : Nat)

/-- What holds of the registers everywhere in the piece (`s0` the state at `infer__pt1m`). -/
def PRegs (s0 : MachineData) (h v : Nat) (s : MachineData) : Prop :=
  s.regs.rsp = s0.regs.rsp ∧ Kraken.X64.SysV.SavedRegs s0 s ∧ s.df = s0.df ∧ Kept s0 s ∧
  s.regs.rbx.toBitVec.toNat = h ∧ s.regs.rax.toBitVec.toNat = v ∧
  WrOK s.regs.r14.toBitVec 4096 ∧ RdOK s.regs.rsp.toBitVec 16 ∧ s.regs.rax = s0.regs.rax

/-- The cut table of the piece: its head and the probe loop's head at the place `p` of the walk. -/
def pcuts (s0 : MachineData) (m : SideImg) (h v : Nat) (b : BitVec 64) (F : SepProp) (ra : Int64) :
    Cuts PCut where
  lab | .t1m => "infer__pt1m" | .probe _ => "infer__pprobe"
  pre
    | .t1m => PRegs s0 h v
    | .probe p => fun s => PRegs s0 h v s ∧ s.regs.r8.toBitVec = m.base ∧ s.regs.rdx.toBitVec.toNat = 8 * p ∧ XImg.At (SX m) h p
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ b) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ (T1MCells s.regs.r14.toBitVec m ∗ (memRegion (s0.regs.rsp.toBitVec - 64#64) 64 ∗ F)))
  meas
    | .t1m => fun _ => 2 ^ 64
    | .probe p => fun _ => XImg.left (SX m) h p

omit [XHost] in
theorem done_of {s0 s st : MachineData} {b : BitVec 64} {ra : Int64} {m' : SideImg} {F : SepProp}
    (hsp : s.regs.rsp = s0.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs s0 s) (hdf : s.df = s0.df)
    (hra : s.regs.rax = s0.regs.rax)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 16#64) (hbx : st.regs.rbx.toBitVec = b)
    (hax' : st.regs.rax = s.regs.rax)
    (hbp : st.regs.rbp = s.regs.rbp) (h12 : st.regs.r12 = s.regs.r12) (h13 : st.regs.r13 = s.regs.r13)
    (h14 : st.regs.r14 = s.regs.r14) (h15 : st.regs.r15 = s.regs.r15) (hdf' : st.df = s.df)
    (hm : st.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ b) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗
      (T1MCells s.regs.r14.toBitVec m' ∗ F)) :
    Done s0 b ra m' F ⟨st, ra⟩ := by
  obtain ⟨-, g2, g3, g4, g5, g6⟩ := hsaved
  refine ⟨rfl, by rw [hrsp, hsp], hbx, hax'.trans hra, hbp.trans g2, h12.trans g3, h13.trans g4, h14.trans g5, h15.trans g6,
    hdf'.trans hdf, Kept.intro, ?_⟩
  rw [← hsp, ← g5]
  exact hm

set_option maxHeartbeats 4000000 in
theorem r_t1m {k : Nat} (hk : XInfixAt code k) (s0 : MachineData) {T : SideImg} {h v : Nat} (b : BitVec 64)
    (F : SepProp) (ra : Int64) (hok : T1OK T) (hh : h < 2 ^ 32) :
    (pcuts s0 T h v b F ra).Region (Done s0 b ra (sidePut T h v) (memRegion (s0.regs.rsp.toBitVec - 64#64) 64 ∗ F)) .t1m := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hbx, hax, hS, hrs, hra⟩ := hpre
  simp only [T1MCells, SideCells]
  have hr0 := side_rax0 T (D := 5120#64) hok.ord rfl (by decide) hbx hh hok.lg_pos hok.lg_le
  xrun hk
  xcut (.probe ((SX T).place h 0))
  · exact ⟨⟨hsp, hsaved, hdf, hkept, hbx, hax, hS, hrs, hra⟩, rfl, hr0, XImg.at_home _ _⟩
  · simp only [T1MCells, SideCells]; xsep hm
  · exact Nat.lt_of_le_of_lt (XImg.left_le _ _ _) (by decide)

set_option maxHeartbeats 4000000 in
theorem r_probe {k : Nat} (hk : XInfixAt code k) (s0 : MachineData) {T : SideImg} {h v : Nat} (b : BitVec 64)
    (F : SepProp) (ra : Int64) (hok : T1OK T) (hh : h < 2 ^ 32) (hv32 : v < 2 ^ 32) (hM : T1Wr s0.regs.r15.toBitVec T)
    (hdf0 : s0.df = false) (hal : s0.regs.rsp.toBitVec.toNat % 16 = 0) (hstk : StackAt 56 (s0.regs.rsp.toBitVec - 8#64))
    (hfar : (KrFarX.farC 1536#64 1544#64).Meets 56 (Kraken.Labels.label! "kr_far_t1m")) (p : Nat) :
    (pcuts s0 T h v b F ra).Region (Done s0 b ra (sidePut T h v) (memRegion (s0.regs.rsp.toBitVec - 64#64) 64 ∗ F)) (.probe p) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hbx, hax, hS, hrs, hra0⟩, hr8, hrdx, hat⟩ := hpre
  obtain ⟨hM, hbb, hBw⟩ := hM
  have hsv := hsaved
  have h15 : s.regs.r15 = s0.regs.r15 := hsaved.2.2.2.2.2
  rw [← h15] at hbb
  have hT : RdOK T.base (8 * T.slots.length) := RdOK.of_wr hM
  simp only [T1MCells, SideCells]
  rw [← hr8, hbb]
  rw [← hr8] at hM
  rw [hbb] at hBw
  have hfree : XImg.Free (SX T) := SP.free hok.toSideOK
  have hwl' : p < (SX T).n := hat.lt
  have hlen : T.slots.length = (SX T).n := hok.len
  have hwl : p < T.slots.length := by rw [hlen]; exact hwl'
  have hi : s.regs.rdx.toBitVec.toNat / 8 = p := by lia
  have hpow : (SX T).n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hok.lg_le
  have hmw : s.regs.r8.toBitVec.toNat + 8 * T.slots.length < 2 ^ 64 := by rw [hr8]; exact hok.wrap
  have hax2 : s.regs.rax.toBitVec.toNat % 2 ^ 32 = v := by rw [hax]; exact Nat.mod_eq_of_lt hv32
  have hsl : T.slots.getD (s.regs.rdx.toBitVec.toNat / 8) 0#64 = (SX T).slot p := by
    rw [hi]; rfl
  xrun hk
  ·
    have hnz := XGet.XB.ne_of_beq0 (v := T.slots.getD (s.regs.rdx.toBitVec.toNat / 8) 0#64) (by assumption)
    have hne := XGet.XB.lo32_of_ne hbx hh (by assumption)
    rw [hsl] at hnz hne
    have ho : XImg.Other (SX T) h p := ⟨hnz, hne⟩
    have hra := XImg.next_bytes hrdx (Nat.lt_of_lt_of_le hwl' hpow)
    have hg := grp_ne hra (by assumption)
    xcut (.probe (p + 1))
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hbx, hax, hS, hrs, hra0⟩, hr8, hra, XImg.at_next hfree hok.ord hok.lg_pos hat ho hg⟩
    · simp only [T1MCells, SideCells, hbb]
      rw [hr8] at hm
      xsep hm
    · exact XImg.left_next hfree ho hg
  ·
    have hnz := XGet.XB.ne_of_beq0 (v := T.slots.getD (s.regs.rdx.toBitVec.toNat / 8) 0#64) (by assumption)
    have hne := XGet.XB.lo32_of_ne hbx hh (by assumption)
    rw [hsl] at hnz hne
    have ho : XImg.Other (SX T) h p := ⟨hnz, hne⟩
    have hg := grp_eq (XImg.next_bytes hrdx (Nat.lt_of_lt_of_le hwl' hpow)) (by assumption)
    have hb32 : h = (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat := by rw [word32 (by rw [hbx]; exact hh)]; exact hbx.symm
    refine wpS_conseq (M' := Satisfies ((memRegion (s0.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s0.regs.rsp.toBitVec - 8#64 - 56#64) 56) ∗ KrFarX.FarCells 1536#64 1544#64 s.regs.r14.toBitVec (SX T) ∗
      ((s.regs.rsp.toBitVec ↦₆₄ b) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.r14.toBitVec + 1552#64) ↦₆₄ BitVec.ofNat 64 (61 - T.lg)) ∗
        ((s.regs.r14.toBitVec + 1560#64) ↦₆₄ BitVec.ofNat 64 T.count) ∗ ((s.regs.r14.toBitVec + 1568#64) ↦₆₄ BitVec.ofNat 64 T.limit) ∗
        X86WP.Heap.pointsToWords32 (s.regs.r15.toBitVec - 268435456#64) T.bits ∗ F))) (fun m hm => ?_) ?_
    · rw [← room64]
      show m ⊨ _ ∗ (((s.regs.r14.toBitVec + 1544#64) ↦₆₄ BitVec.ofNat 64 ((T.n - 1) * 8)) ∗ ((s.regs.r14.toBitVec + 1536#64) ↦₆₄ T.base) ∗ (T.base ↦₆₄* T.slots)) ∗ _
      rw [← hr8]
      xsep hm
    rw [← hsp]
    xcallHe hfar with (⟨SX T, h⟩ : KrFarX.FarArgs) (frame := F1)
    case hd => decide
    case hmem =>
      simp only [KrFarX.farC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; exact hal
    case hdf => show s.df = false; rw [hdf]; exact hdf0
    case hacc => exact ⟨RdOK.of_wr hS, hT⟩
    case hstk => show StackAt 56 (s.regs.rsp.toBitVec - 8#64); rw [hsp]; exact hstk
    case hargs => exact ⟨hb32.symm, hh, hok.far, XImg.at_end hfree hok.ord hok.lg_pos hat ho hg⟩
    case hend => intro _ _ _ hends _; exact hends.elim
    case hret =>
      intro s1 _
      refine far_back (by show s.df = false; rw [hdf]; exact hdf0) (fun hax1 => ?_)
      simp only [farAfter]
      xrun hk
      have hw : (⟨BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)⟩ : UInt64) = s.regs.rax := by rw [word32 (by rw [hax]; exact hv32)]
      xcut (.probe ((SX T).stop h))
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hbx, ?_, hS, hrs, ?_⟩, hr8, hax1, XImg.at_far _ _⟩
        · rw [hw]; exact hax
        · rw [hw]; exact hra0
      · simp only [T1MCells, SideCells, hbb]
        rw [← hsp, room64, show s.regs.rsp.toBitVec - 8#64 - 56#64 = s.regs.rsp.toBitVec - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        change m ⊨ _ ∗ _ ∗ (((s.regs.r14.toBitVec + 1544#64) ↦₆₄ BitVec.ofNat 64 ((T.n - 1) * 8)) ∗ ((s.regs.r14.toBitVec + 1536#64) ↦₆₄ T.base) ∗ (T.base ↦₆₄* T.slots)) ∗ _ at hm
        xsep hm
      · exact XImg.left_far hfree ho
  ·
    have hz : (SX T).slot p = 0#64 := by rw [← hsl]; assumption
    have hstop' : (SX T).stop h = p := XImg.at_stop hat (XImg.not_other.2 (Or.inl hz))
    have hc : (BitVec.ofNat 64 T.count).ult (BitVec.ofNat 64 T.limit) = false := by assumption
    have hpow : (SX T).n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hok.lg_le
    have hlt : T.limit < 2 ^ 64 := by have := hok.limit_lt; have : (SX T).n = T.n := rfl; lia
    have hct : T.count < 2 ^ 64 := by have := hok.limit; lia
    rw [ConLecheX86.Prove.Kept.XPut.PL.ult_ofNat hct hlt] at hc
    have heq : sidePut T h v = T := SP.sidePut_full T (by rw [hstop']; exact hz)
      (fun hc' => by simp only [decide_eq_false_iff_not] at hc; exact hc hc')
    xend
    rw [heq]
    refine done_of hsp hsaved hdf hra0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first | rfl | (show _ = _ + 16#64; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) | skip
    rw [hr8] at hm
    simp only [T1MCells, SideCells, hbb]; xsep hm
  ·
    have hz : (SX T).slot p = 0#64 := by rw [← hsl]; assumption
    have hstop' : (SX T).stop h = p := XImg.at_stop hat (XImg.not_other.2 (Or.inl hz))
    have hc : (BitVec.ofNat 64 T.count).ult (BitVec.ofNat 64 T.limit) = true := by assumption
    have hpow : (SX T).n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hok.lg_le
    have hlt : T.limit < 2 ^ 64 := by have := hok.limit_lt; have : (SX T).n = T.n := rfl; lia
    have hct : T.count < 2 ^ 64 := by have := hok.limit; lia
    rw [ConLecheX86.Prove.Kept.XPut.PL.ult_ofNat hct hlt, decide_eq_true_iff] at hc
    have heq := SP.sidePut_new T (v := v) (by rw [hstop']; exact hz) hc
    obtain ⟨H, hH, hH2⟩ := bit_cell (B := s.regs.r15.toBitVec) hbx hh hok.bitLen
    have hbw := bit_wr hbx hh hBw
    rw [hH]
    xrun hk
    xend
    rw [heq]
    refine done_of hsp hsaved hdf hra0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first | rfl | (show _ = _ + 16#64; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) | skip
    rw [SP.word_val hbx hh hax2, hr8, hi, ← hstop', BitVec.ofNat_add_ofNat, bit_no hbx hh] at hm
    simp only [T1MCells, SideCells, SideImg.n, hbb, setBit] at hm ⊢
    rw [← hH2]
    xsep hm
  ·
    have hnz := XGet.XB.ne_of_beq0 (by assumption)
    have hl := XGet.XB.lo32_of_eq hbx hh (by assumption)
    rw [hsl] at hnz hl
    have hstop' : (SX T).stop h = p := XImg.at_stop hat (XImg.not_other.2 (Or.inr hl))
    have heq := SP.sidePut_hit T (v := v) (by rw [hstop']; exact hnz)
    obtain ⟨H, hH, hH2⟩ := bit_cell (B := s.regs.r15.toBitVec) hbx hh hok.bitLen
    have hbw := bit_wr hbx hh hBw
    rw [hH]
    xrun hk
    xend
    rw [heq]
    refine done_of hsp hsaved hdf hra0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first | rfl | (show _ = _ + 16#64; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) | skip
    rw [SP.word_val hbx hh hax2, hr8, hi, ← hstop', bit_no hbx hh] at hm
    simp only [T1MCells, SideCells, SideImg.n, hbb, setBit] at hm ⊢
    rw [← hH2]
    xsep hm

/-- **The piece from `infer__pt1m`**: with the key `h < 2^32` in `rbx`, the type `v < 2^32` in `rax`, T1M's image `T` (`T1OK`), any frame `F` and 64 bytes below the stack pointer, the
saved word `b` and the return cell holding `ra` on the stack, and the access facts, every run returns to `ra` with T1M's image `sidePut T h v`, `rbx = b` and `rax` unchanged. -/
theorem pt1m_runs {k : Nat} (hk : XInfixAt code k) {s : MachineData} {m : DataMem} {T : SideImg} {h v : Nat}
    {b : BitVec 64} {F : SepProp} {ra : Int64}
    (hok : T1OK T) (hbx : s.regs.rbx.toBitVec.toNat = h) (hh : h < 2 ^ 32)
    (hax : s.regs.rax.toBitVec.toNat = v) (hv : v < 2 ^ 32)
    (hS : WrOK s.regs.r14.toBitVec 4096) (hM : T1Wr s.regs.r15.toBitVec T)
    (hrs : RdOK s.regs.rsp.toBitVec 16) (hdf : s.df = false) (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hstk : StackAt 56 (s.regs.rsp.toBitVec - 8#64))
    (hfar : (KrFarX.farC 1536#64 1544#64).Meets 56 (Kraken.Labels.label! "kr_far_t1m"))
    (hm : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ b) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗
      (T1MCells s.regs.r14.toBitVec T ∗ (memRegion (s.regs.rsp.toBitVec - 64#64) 64 ∗ F))) :
    Runs (Kraken.Labels.label! "infer__pt1m") { s with dmem := m } (Done s b ra (sidePut T h v) (memRegion (s.regs.rsp.toBitVec - 64#64) 64 ∗ F)) :=
  (pcuts s T h v b F ra).runs_label
    (fun | .t1m => r_t1m hk s b F ra hok hh | .probe p => r_probe hk s b F ra hok hh hv hM hdf hal hstk hfar p)
    .t1m rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl, rfl⟩, hbx, hax, hS, hrs, rfl⟩ hm

end ConLecheX86.F2.Prove.Kept.InferPut
