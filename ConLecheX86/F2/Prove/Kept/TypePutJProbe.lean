import ConLecheX86.F2.Prove.Kept.SidePut
import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.Prove.Kept.XPutFind
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Kept.TypeBit
import ConLecheX86.F2.Prove.Kept.SideWalk

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.Kept.TypeBit

namespace ConLecheX86.F2.Prove.Kept.TypePutJ

/-- `kr_type_put:` (4 instructions). -/
def b0 : Program := ⸨prog|
kr_type_put:
  cmpb $0, 1240(%r14)
  jne kr_type_put__eager
  testl $1024, 0(%r15,%rdi,4)
  jne kr_type_put__fresh⸩

/-- `kr_type_put__write:` (5 instructions). -/
def b1 : Program := ⸨prog|
kr_type_put__write:
  movzbl 0(%r15,%rdi,4), %eax
  subl $5, %eax
  cmpl $2, %eax
  jbe kr_type_put__t1m
  movl %esi, 16(%r15,%rdi,4)⸩

/-- `kr_type_put__done:` (1 instructions). -/
def b2 : Program := ⸨prog|
kr_type_put__done:
  retq⸩

/-- `kr_type_put__t1m:` (3 instructions). -/
def b3 : Program := ⸨prog|
kr_type_put__t1m:
  leaq 5120(,%rdi,4), %rax
  andq 1544(%r14), %rax
  movq 1536(%r14), %r8⸩

/-- `kr_type_put__probe:` (11 instructions). -/
def b4 : Program := ⸨prog|
kr_type_put__probe:
  movq (%r8,%rax), %rcx
  testq %rcx, %rcx
  je kr_type_put__new
  cmpl %edi, %ecx
  je kr_type_put__store
  addq $8, %rax
  testb $127, %al
  jne kr_type_put__probe
  subq $8, %rsp
  callq kr_far_t1m
  addq $8, %rsp
  jmp kr_type_put__probe⸩

/-- `kr_type_put__new:` (5 instructions). -/
def b5 : Program := ⸨prog|
kr_type_put__new:
  movq 1560(%r14), %rcx
  cmpq 1568(%r14), %rcx
  jae kr_type_put__t1done
  addq $1, %rcx
  movq %rcx, 1560(%r14)⸩

/-- `kr_type_put__store:` (11 instructions). -/
def b6 : Program := ⸨prog|
kr_type_put__store:
  movl %edi, %r10d
  shrl $6, %r10d
  movl %edi, %ecx
  shrl %ecx
  movl $1, %r9d
  shll %cl, %r9d
  orl %r9d, -268435456(%r15,%r10,4)
  movl %esi, %edx
  shlq $32, %rdx
  orq %rdi, %rdx
  movq %rdx, (%r8,%rax)⸩

/-- `kr_type_put__t1done:` (1 instructions). -/
def b7 : Program := ⸨prog|
kr_type_put__t1done:
  retq⸩

/-- `kr_type_put__fresh:` (12 instructions). -/
def b8 : Program := ⸨prog|
kr_type_put__fresh:
  pushq %rdi
  pushq %rsi
  subq $8, %rsp
  callq kr_fresh
  addq $8, %rsp
  popq %rsi
  popq %rdi
  testl $1024, 0(%r15,%rdi,4)
  je kr_type_put__write
  cmpq $0, 536(%r14)
  jne kr_type_put__phase
  retq⸩

/-- `kr_type_put__phase:` (3 instructions). -/
def b9 : Program := ⸨prog|
kr_type_put__phase:
  movl %esi, %edx
  movl $6, %r9d
  jmp lm_put⸩

/-- `kr_type_put__eager:` (3 instructions). -/
def b10 : Program := ⸨prog|
kr_type_put__eager:
  movl %esi, %edx
  movl $3, %esi
  jmp kr_x_put⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10

variable [XHost]

/-- The contract of `kr_far_t1m`: T1M's address at `S + 1536`, its mask at `S + 1544`. -/
abbrev farT1C : Contract KrFarX.FarArgs := KrFarX.farC 1536#64 1544#64

omit [XHost] in
/-- The 72 bytes below the return cell, as the call of `kr_far_t1m` uses them. -/
theorem room72 (r : BitVec 64) : memRegion (r - 72#64) 72 = (memRegion (r - 72#64) 56 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8) := by
  rw [show (72 : Nat) = 56 + 16 from rfl, memRegion_split (r - 72#64) 56 16 (by decide), show r - 72#64 + BitVec.ofNat 64 56 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split (r - 16#64) 8 8 (by decide), show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-- The end of the piece: a return to `ra` from the state `s0` at `kr_type_put__t1m`, with `rsp` one cell above,
the callee-saved registers, DF and `Kept` as at `s0`, and T1M's image `m'` in place of the one at `s0`. -/
def Done (s0 : MachineData) (ra : Int64) (m' : SideImg) (F : SepProp) : MachineState → Prop := fun st =>
  st.pc = ra ∧ st.data.regs.rsp.toBitVec = s0.regs.rsp.toBitVec + 8#64 ∧
    Kraken.X64.SysV.SavedRegs s0 st.data ∧ st.data.df = s0.df ∧ Kept s0 st.data ∧
    st.data.dmem ⊨ (s0.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (s0.regs.rsp.toBitVec - 72#64) 72 ∗ (T1MCells s0.regs.r14.toBitVec m' ∗ F))

inductive PCut | t1m | probe (p : Nat)

/-- What holds of the registers everywhere in the piece (`s0` the state at `kr_type_put__t1m`). -/
def PRegs (s0 : MachineData) (h v : Nat) (s : MachineData) : Prop :=
  s.regs.rsp = s0.regs.rsp ∧ Kraken.X64.SysV.SavedRegs s0 s ∧ s.df = s0.df ∧ Kept s0 s ∧
  s.regs.rdi.toBitVec.toNat = h ∧ s.regs.rsi.toBitVec.toNat % 2 ^ 32 = v ∧
  WrOK s.regs.r14.toBitVec 4096 ∧ StackOK 72 s ∧ Kraken.X64.Stack.EntryAligned s

def pcuts (s0 : MachineData) (m : SideImg) (h v : Nat) (F : SepProp) (ra : Int64) : Cuts PCut where
  lab | .t1m => "kr_type_put__t1m" | .probe _ => "kr_type_put__probe"
  pre
    | .t1m => PRegs s0 h v
    | .probe p => fun s => PRegs s0 h v s ∧ s.regs.r8.toBitVec = m.base ∧
        s.regs.rax.toBitVec.toNat = 8 * p ∧ XImg.At (SX m) h p
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (s.regs.rsp.toBitVec - 72#64) 72 ∗ (T1MCells s.regs.r14.toBitVec m ∗ F)))
  meas
    | .t1m => fun _ => 100
    | .probe p => fun _ => XImg.left (SX m) h p

omit [XHost] in
theorem done_of {s0 s st : MachineData} {ra : Int64} {m' : SideImg} {F : SepProp}
    (hsp : s.regs.rsp = s0.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs s0 s) (hdf : s.df = s0.df)
    (hkept : Kept s0 s) (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64)
    (hsv : Kraken.X64.SysV.SavedRegs s st) (hdf' : st.df = s.df) (hk' : Kept s st)
    (hm : st.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (s.regs.rsp.toBitVec - 72#64) 72 ∗ (T1MCells s.regs.r14.toBitVec m' ∗ F))) :
    Done s0 ra m' F ⟨st, ra⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsaved
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsv
  obtain ⟨k1, k2, k3, k4⟩ := hkept
  obtain ⟨j1, j2, j3, j4⟩ := hk'
  refine ⟨rfl, by rw [hrsp, hsp], ⟨g1.trans h1, g2.trans h2, g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6⟩,
    hdf'.trans hdf, ⟨j1.trans k1, j2.trans k2, j3.trans k3, j4.trans k4⟩, ?_⟩
  rw [← hsp, ← h5]
  exact hm

set_option maxHeartbeats 4000000 in
theorem r_t1m {k : Nat} (hk : XInfixAt code k) (s0 : MachineData) {T : SideImg} {h v : Nat} (F : SepProp)
    (ra : Int64) (hok : T1OK T) (hh : h < 2 ^ 32) :
    (pcuts s0 T h v F ra).Region (Done s0 ra (sidePut T h v) F) .t1m := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hS, hstk, hal⟩ := hpre
  simp only [T1MCells, SideCells]
  have hr0 := side_rax0 T (D := 5120#64) hok.ord rfl (by decide) hdi hh hok.lg_pos hok.lg_le
  xrun hk
  xcut (.probe ((SX T).place h 0))
  · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hS, hstk, hal⟩, rfl, hr0, XImg.at_home _ _⟩
  · simp only [T1MCells, SideCells]; xsep hm
  · show XImg.left (SX T) h _ < 100
    exact Nat.lt_of_le_of_lt (XImg.left_le _ _ _) (by decide)

set_option maxHeartbeats 4000000 in
theorem r_probe {k : Nat} (hk : XInfixAt code k) (hfar : farT1C.Meets 56 (Kraken.Labels.label! "kr_far_t1m")) (s0 : MachineData) (hdf0 : s0.df = false) {T : SideImg} {h v : Nat} (F : SepProp)
    (ra : Int64) (hok : T1OK T) (hh : h < 2 ^ 32) (hM : T1Wr s0.regs.r15.toBitVec T) (p : Nat) :
    (pcuts s0 T h v F ra).Region (Done s0 ra (sidePut T h v) F) (.probe p) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hS, hstk, hal⟩, hr8, hrax, hat⟩ := hpre
  have hdfs : s.df = false := hdf.trans hdf0
  have hrs : RdOK s.regs.rsp.toBitVec 8 := hstk.ret (by decide)
  obtain ⟨hM, hbb, hBw⟩ := hM
  have h15 : s.regs.r15 = s0.regs.r15 := hsaved.2.2.2.2.2
  rw [← h15] at hbb
  simp only [T1MCells, SideCells]
  rw [← hr8, hbb]
  rw [← hr8] at hM
  rw [hbb] at hBw
  have hfree := SP.free hok.toSideOK
  have hp : p < (SX T).n := hat.lt
  have hpow : (SX T).n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hok.lg_le
  have hlen : T.slots.length = (SX T).n := hok.len
  have hwl : p < T.slots.length := by rw [hlen]; exact hp
  have hi : s.regs.rax.toBitVec.toNat / 8 = p := by lia
  have hmw : s.regs.r8.toBitVec.toNat + 8 * T.slots.length < 2 ^ 64 := by rw [hr8]; exact hok.wrap
  have hsl : T.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = (SX T).slot p := by rw [hi]; rfl
  have hnx := XImg.next_bytes hrax (by lia)
  have hSr : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hS
  have hMr : RdOK s.regs.r8.toBitVec (8 * T.slots.length) := RdOK.of_wr hM
  have hlt : T.limit < 2 ^ 64 := by have := hok.limit_lt; have : (SX T).n = T.n := rfl; lia
  have hct : T.count < 2 ^ 64 := by have := hok.limit; lia
  rw [room72]
  xrun hk
  ·
    have hnz := XGet.XB.ne_of_beq0 (v := T.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) (by assumption)
    have hne := XGet.XB.lo32_of_ne hdi hh (by assumption)
    rw [hsl] at hnz hne
    have h16 := grp_ne hnx (by assumption)
    xcut (.probe (p + 1))
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hS, hstk, hal⟩, hr8, hnx, XImg.at_next hfree hok.ord hok.lg_pos hat ⟨hnz, hne⟩ h16⟩
    · simp only [T1MCells, SideCells, hbb]
      rw [room72]
      rw [hr8] at hm
      xsep hm
    · exact XImg.left_next hfree ⟨hnz, hne⟩ h16
  ·
    have hnz := XGet.XB.ne_of_beq0 (v := T.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) (by assumption)
    have hne := XGet.XB.lo32_of_ne hdi hh (by assumption)
    rw [hsl] at hnz hne
    have h16 := grp_eq hnx (by assumption)
    xcallHe hfar with (⟨SX T, h⟩ : KrFarX.FarArgs) (frame := G)
    case hd => decide
    case hmem =>
      simp only [KrFarX.farC, KrFarX.FarCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 56 = s.regs.rsp.toBitVec - 72#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show (SX T).mbase = s.regs.r8.toBitVec from hr8.symm]
      show _ ⊢ _ ∗ (_ ∗ ((((s.regs.r14.toBitVec + 1544#64) ↦₆₄ BitVec.ofNat 64 ((T.n - 1) * 8)) ∗ ((s.regs.r14.toBitVec + 1536#64) ↦₆₄ s.regs.r8.toBitVec) ∗ (s.regs.r8.toBitVec ↦₆₄* T.slots)) ∗ _))
      xent
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; have := hal; unfold Kraken.X64.Stack.EntryAligned at this; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdfs
    case hacc => exact ⟨hSr, by show RdOK T.base _; rw [← hr8]; exact hMr⟩
    case hstk =>
      show StackAt 56 (s.regs.rsp.toBitVec - 8#64 - 8)
      rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact ⟨hstk.1.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hstk.2.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
    case hargs => exact ⟨hdi, hh, hok.far, XImg.at_end hfree hok.ord hok.lg_pos hat ⟨hnz, hne⟩ h16⟩
    case hend => intro _ _ _ hends _; exact hends.elim
    case hret =>
      intro s1 _
      refine far_back hdfs (fun hax => ?_)
      simp only [farAfter]
      xrun hk
      xcut (.probe ((SX T).stop h))
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hS, hstk, hal⟩, hr8, hax, XImg.at_far _ _⟩
      · simp only [T1MCells, SideCells, hbb]
        rw [room72]
        change _ ⊨ _ at hm
        rw [show KrFarX.FarCells 1536#64 1544#64 s.regs.r14.toBitVec (SX T) = (((s.regs.r14.toBitVec + 1544#64) ↦₆₄ BitVec.ofNat 64 ((T.n - 1) * 8)) ∗
          ((s.regs.r14.toBitVec + 1536#64) ↦₆₄ T.base) ∗ (T.base ↦₆₄* T.slots)) from rfl] at hm
        xsep hm
      · exact XImg.left_far hfree ⟨hnz, hne⟩
  ·
    have hz : (SX T).slot p = 0#64 := by rw [← hsl]; assumption
    have hstop : (SX T).stop h = p := XImg.at_stop hat (XImg.not_other.mpr (.inl hz))
    have hc : (BitVec.ofNat 64 T.count).ult (BitVec.ofNat 64 T.limit) = false := by assumption
    rw [ConLecheX86.Prove.Kept.XPut.PL.ult_ofNat hct hlt] at hc
    have heq : sidePut T h v = T := SP.sidePut_full T (by rw [hstop]; exact hz)
      (fun hc' => by simp only [decide_eq_false_iff_not] at hc; exact hc hc')
    xend
    rw [heq]
    refine done_of hsp hsaved hdf hkept rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ ?_
    rw [hr8] at hm
    rw [room72]
    simp only [T1MCells, SideCells, hbb]; xsep hm
  ·
    have hz : (SX T).slot p = 0#64 := by rw [← hsl]; assumption
    have hstop : (SX T).stop h = p := XImg.at_stop hat (XImg.not_other.mpr (.inl hz))
    have hc : (BitVec.ofNat 64 T.count).ult (BitVec.ofNat 64 T.limit) = true := by assumption
    rw [ConLecheX86.Prove.Kept.XPut.PL.ult_ofNat hct hlt, decide_eq_true_iff] at hc
    have heq := SP.sidePut_new T (v := v) (by rw [hstop]; exact hz) hc
    obtain ⟨H, hH, hH2⟩ := bit_cell (B := s.regs.r15.toBitVec) hdi hh hok.bitLen
    have hbw := bit_wr hdi hh hBw
    rw [hH]
    xrun hk
    xend
    rw [heq]
    refine done_of hsp hsaved hdf hkept rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ ?_
    rw [SP.word_val hdi hh hsi, hr8, hi, ← hstop, BitVec.ofNat_add_ofNat, bit_no hdi hh] at hm
    rw [room72]
    simp only [T1MCells, SideCells, SideImg.n, hbb, setBit] at hm ⊢
    rw [← hH2]
    xsep hm
  ·
    have hnz := XGet.XB.ne_of_beq0 (v := T.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) (by assumption)
    have hl := XGet.XB.lo32_of_eq hdi hh (by assumption)
    rw [hsl] at hnz hl
    have hstop : (SX T).stop h = p := XImg.at_stop hat (XImg.not_other.mpr (.inr hl))
    have heq := SP.sidePut_hit T (v := v) (by rw [hstop]; exact hnz)
    obtain ⟨H, hH, hH2⟩ := bit_cell (B := s.regs.r15.toBitVec) hdi hh hok.bitLen
    have hbw := bit_wr hdi hh hBw
    rw [hH]
    xrun hk
    xend
    rw [heq]
    refine done_of hsp hsaved hdf hkept rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ ?_
    rw [SP.word_val hdi hh hsi, hr8, hi, ← hstop, bit_no hdi hh] at hm
    rw [room72]
    simp only [T1MCells, SideCells, SideImg.n, hbb, setBit] at hm ⊢
    rw [← hH2]
    xsep hm

/-- **The piece from `kr_type_put__t1m`**: with the key `h < 2^32` in `rdi`, the value in `esi` (`v` = its low 32
bits), T1M's image `T` (`SideOK`), 72 bytes of stack and any frame `F`, the return cell holding `ra`, and the access facts, every run
returns to `ra` with T1M's image `sidePut T h v`. -/
theorem t1m_runs {k : Nat} (hk : XInfixAt code k) (hfar : farT1C.Meets 56 (Kraken.Labels.label! "kr_far_t1m")) {s : MachineData} {m : DataMem} {T : SideImg} {h v : Nat}
    {F : SepProp} {ra : Int64}
    (hok : T1OK T) (hdi : s.regs.rdi.toBitVec.toNat = h) (hh : h < 2 ^ 32)
    (hsi : s.regs.rsi.toBitVec.toNat % 2 ^ 32 = v) (hdf : s.df = false)
    (hS : WrOK s.regs.r14.toBitVec 4096) (hM : T1Wr s.regs.r15.toBitVec T) (hstk : StackOK 72 s) (hal : Kraken.X64.Stack.EntryAligned s)
    (hm : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (s.regs.rsp.toBitVec - 72#64) 72 ∗ (T1MCells s.regs.r14.toBitVec T ∗ F))) :
    Runs (Kraken.Labels.label! "kr_type_put__t1m") { s with dmem := m } (Done s ra (sidePut T h v) F) :=
  (pcuts s T h v F ra).runs_label
    (fun | .t1m => r_t1m hk s F ra hok hh | .probe p => r_probe hk hfar s hdf F ra hok hh hM p)
    .t1m rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl, rfl⟩, hdi, hsi, hS, hstk, hal⟩ hm

end ConLecheX86.F2.Prove.Kept.TypePutJ
