import ConLecheX86.F2.Prove.Kept.SidePut
import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.Prove.Kept.XPutFind
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept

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

/-- `kr_type_put__t1m:` (6 instructions). -/
def b3 : Program := ⸨prog|
kr_type_put__t1m:
  movabsq $11400714819323198485, %rax
  imulq %rdi, %rax
  movzbl 1552(%r14), %ecx
  shrq %cl, %rax
  andq $-8, %rax
  movq 1536(%r14), %r8⸩

/-- `kr_type_put__probe:` (8 instructions). -/
def b4 : Program := ⸨prog|
kr_type_put__probe:
  movq (%r8,%rax), %rcx
  testq %rcx, %rcx
  je kr_type_put__new
  cmpl %edi, %ecx
  je kr_type_put__store
  addq $8, %rax
  andq 1544(%r14), %rax
  jmp kr_type_put__probe⸩

/-- `kr_type_put__new:` (5 instructions). -/
def b5 : Program := ⸨prog|
kr_type_put__new:
  movq 1560(%r14), %rcx
  cmpq 1568(%r14), %rcx
  jae kr_type_put__t1done
  addq $1, %rcx
  movq %rcx, 1560(%r14)⸩

/-- `kr_type_put__store:` (4 instructions). -/
def b6 : Program := ⸨prog|
kr_type_put__store:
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

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.kr_type_put := by rfl

variable [XHost]

/-- The end of the piece: a return to `ra` from the state `s0` at `kr_type_put__t1m`, with `rsp` one cell above,
the callee-saved registers, DF and `Kept` as at `s0`, and T1M's image `m'` in place of the one at `s0`. -/
def Done (s0 : MachineData) (ra : Int64) (m' : SideImg) (F : SepProp) : MachineState → Prop := fun st =>
  st.pc = ra ∧ st.data.regs.rsp.toBitVec = s0.regs.rsp.toBitVec + 8#64 ∧
    Kraken.X64.SysV.SavedRegs s0 st.data ∧ st.data.df = s0.df ∧ Kept s0 st.data ∧
    st.data.dmem ⊨ (s0.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (T1MCells s0.regs.r14.toBitVec m' ∗ F)

inductive PCut | t1m | probe (d : Nat)

/-- What holds of the registers everywhere in the piece (`s0` the state at `kr_type_put__t1m`). -/
def PRegs (s0 : MachineData) (h v : Nat) (s : MachineData) : Prop :=
  s.regs.rsp = s0.regs.rsp ∧ Kraken.X64.SysV.SavedRegs s0 s ∧ s.df = s0.df ∧ Kept s0 s ∧
  s.regs.rdi.toBitVec.toNat = h ∧ s.regs.rsi.toBitVec.toNat % 2 ^ 32 = v ∧
  WrOK s.regs.r14.toBitVec 4096 ∧ RdOK s.regs.rsp.toBitVec 8

/-- The cut table of the piece: its head and the probe loop's head after `d` probes. -/
def pcuts (s0 : MachineData) (m : SideImg) (h v : Nat) (F : SepProp) (ra : Int64) : Cuts PCut where
  lab | .t1m => "kr_type_put__t1m" | .probe _ => "kr_type_put__probe"
  pre
    | .t1m => PRegs s0 h v
    | .probe d => fun s => PRegs s0 h v s ∧ s.regs.r8.toBitVec = m.base ∧
        s.regs.rax.toBitVec.toNat = 8 * (SX m).walk ((SX m).home h) d ∧ d < (SX m).n ∧
        (SX m).stopAux h ((SX m).n - d) d = (SX m).stop h ∧
        (∀ e, e < d → (SX m).slot ((SX m).walk ((SX m).home h) e) ≠ 0#64)
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (T1MCells s.regs.r14.toBitVec m ∗ F))
  meas
    | .t1m => fun _ => 2 ^ 64
    | .probe d => fun _ => (SX m).n - d

omit [XHost] in
theorem done_of {s0 s st : MachineData} {ra : Int64} {m' : SideImg} {F : SepProp}
    (hsp : s.regs.rsp = s0.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs s0 s) (hdf : s.df = s0.df)
    (hkept : Kept s0 s) (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64)
    (hsv : Kraken.X64.SysV.SavedRegs s st) (hdf' : st.df = s.df) (hk' : Kept s st)
    (hm : st.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (T1MCells s.regs.r14.toBitVec m' ∗ F)) :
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
    (ra : Int64) (hok : SideOK T) :
    (pcuts s0 T h v F ra).Region (Done s0 ra (sidePut T h v) F) .t1m := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hS, hrs⟩ := hpre
  simp only [T1MCells, SideCells]
  have hr0 := XGet.XB.rax0 (SX T) hdi hok.lg_pos hok.lg_le
  have hf0 : (SX T).stopAux h ((SX T).n - 0) 0 = (SX T).stop h := by rw [Nat.sub_zero]; rfl
  xrun hk
  xcut (.probe 0)
  · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hS, hrs⟩, rfl, hr0, Nat.two_pow_pos _, hf0,
      fun e he => absurd he (Nat.not_lt_zero e)⟩
  · simp only [T1MCells, SideCells]; xsep hm
  · show (SX T).n - 0 < 2 ^ 64
    have : (SX T).n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hok.lg_le
    omega

set_option maxHeartbeats 4000000 in
theorem r_probe {k : Nat} (hk : XInfixAt code k) (s0 : MachineData) {T : SideImg} {h v : Nat} (F : SepProp)
    (ra : Int64) (hok : SideOK T) (hh : h < 2 ^ 32) (hM : WrOK T.base (8 * T.slots.length)) (d : Nat) :
    (pcuts s0 T h v F ra).Region (Done s0 ra (sidePut T h v) F) (.probe d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hS, hrs⟩, hr8, hrax, hd, hstop, hprev⟩ := hpre
  simp only [T1MCells, SideCells]
  rw [← hr8]
  rw [← hr8] at hM
  have hwl' : (SX T).walk ((SX T).home h) d < (SX T).n := XGet.XL.walk_lt _ _ _
  have hlen : T.slots.length = (SX T).n := hok.len
  have hwl : (SX T).walk ((SX T).home h) d < T.slots.length := by rw [hlen]; exact hwl'
  have hi : s.regs.rax.toBitVec.toNat / 8 = (SX T).walk ((SX T).home h) d := by omega
  have hmw : s.regs.r8.toBitVec.toNat + 8 * T.slots.length < 2 ^ 64 := by rw [hr8]; exact hok.wrap
  have hnd : (SX T).n - d = ((SX T).n - (d + 1)) + 1 := by omega
  have hsl : T.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = (SX T).slot ((SX T).walk ((SX T).home h) d) := by
    rw [hi]; rfl
  xrun hk
  ·
    have hnz := XGet.XB.ne_of_beq0 (by assumption)
    have hne := XGet.XB.lo32_of_ne hdi hh (by assumption)
    rw [hsl] at hnz hne
    have hd1 : d + 1 < (SX T).n := by
      refine Nat.lt_of_not_le fun hc => ?_
      obtain ⟨de, hde, hz⟩ := SP.exists_empty hok ((SX T).home h)
      rcases Nat.lt_or_ge de d with h' | h'
      · exact hprev de h' hz
      · have : de = d := by omega
        subst this; exact hnz hz
    xcut (.probe (d + 1))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hS, hrs⟩, hr8, ?_, hd1, ?_, ?_⟩
      · show ((s.regs.rax.toBitVec + 8#64) &&& BitVec.ofNat 64 (((SX T).n - 1) * 8)).toNat =
          8 * (SX T).walk ((SX T).home h) (d + 1)
        rw [XGet.XB.wrap8 (SX T) hrax hwl' hok.lg_le, XGet.XL.walk_succ]
      · rw [← hstop, hnd, ConLecheX86.Prove.Kept.XPut.PL.stopAux_next (SX T) hnz hne]
      · intro e he
        rcases Nat.lt_or_ge e d with h' | h'
        · exact hprev e h'
        · have : e = d := by omega
          subst this; exact hnz
    · simp only [T1MCells, SideCells]
      rw [hr8] at hm
      xsep hm
    · show (SX T).n - (d + 1) < (SX T).n - d
      omega
  ·
    have hz : (SX T).slot ((SX T).walk ((SX T).home h) d) = 0#64 := by rw [← hsl]; assumption
    have hstop' : (SX T).stop h = (SX T).walk ((SX T).home h) d := by
      rw [← hstop, hnd, ConLecheX86.Prove.Kept.XPut.PL.stopAux_empty (SX T) hz]
    have hc : (BitVec.ofNat 64 T.count).ult (BitVec.ofNat 64 T.limit) = false := by assumption
    have hpow : (SX T).n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hok.lg_le
    have hlt : T.limit < 2 ^ 64 := by have := hok.limit_lt; have : (SX T).n = T.n := rfl; omega
    have hct : T.count < 2 ^ 64 := by have := hok.limit; omega
    rw [ConLecheX86.Prove.Kept.XPut.PL.ult_ofNat hct hlt] at hc
    have heq : sidePut T h v = T := SP.sidePut_full T (by rw [hstop']; exact hz)
      (fun hc' => by simp only [decide_eq_false_iff_not] at hc; exact hc hc')
    xend
    rw [heq]
    refine done_of hsp hsaved hdf hkept rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ ?_
    rw [hr8] at hm
    simp only [T1MCells, SideCells]; xsep hm
  ·
    have hz : (SX T).slot ((SX T).walk ((SX T).home h) d) = 0#64 := by rw [← hsl]; assumption
    have hstop' : (SX T).stop h = (SX T).walk ((SX T).home h) d := by
      rw [← hstop, hnd, ConLecheX86.Prove.Kept.XPut.PL.stopAux_empty (SX T) hz]
    have hc : (BitVec.ofNat 64 T.count).ult (BitVec.ofNat 64 T.limit) = true := by assumption
    have hpow : (SX T).n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hok.lg_le
    have hlt : T.limit < 2 ^ 64 := by have := hok.limit_lt; have : (SX T).n = T.n := rfl; omega
    have hct : T.count < 2 ^ 64 := by have := hok.limit; omega
    rw [ConLecheX86.Prove.Kept.XPut.PL.ult_ofNat hct hlt, decide_eq_true_iff] at hc
    have heq := SP.sidePut_new T (v := v) (by rw [hstop']; exact hz) hc
    xend
    rw [heq]
    refine done_of hsp hsaved hdf hkept rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ ?_
    rw [SP.word_val hdi hh hsi, hr8, hi, ← hstop', BitVec.ofNat_add_ofNat] at hm
    simp only [T1MCells, SideCells, SideImg.n] at hm ⊢
    xsep hm
  ·
    have hnz := XGet.XB.ne_of_beq0 (by assumption)
    have hl := XGet.XB.lo32_of_eq hdi hh (by assumption)
    rw [hsl] at hnz hl
    have hstop' : (SX T).stop h = (SX T).walk ((SX T).home h) d := by
      rw [← hstop, hnd, ConLecheX86.Prove.Kept.XPut.PL.stopAux_hit (SX T) hnz hl]
    have heq := SP.sidePut_hit T (v := v) (by rw [hstop']; exact hnz)
    xend
    rw [heq]
    refine done_of hsp hsaved hdf hkept rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ ?_
    rw [SP.word_val hdi hh hsi, hr8, hi, ← hstop'] at hm
    simp only [T1MCells, SideCells, SideImg.n] at hm ⊢
    xsep hm

/-- **The piece from `kr_type_put__t1m`**: with the key `h < 2^32` in `rdi`, the value in `esi` (`v` = its low 32
bits), T1M's image `T` (`SideOK`) and any frame `F`, the return cell holding `ra`, and the access facts, every run
returns to `ra` with T1M's image `sidePut T h v`. -/
theorem t1m_runs {k : Nat} (hk : XInfixAt code k) {s : MachineData} {m : DataMem} {T : SideImg} {h v : Nat}
    {F : SepProp} {ra : Int64}
    (hok : SideOK T) (hdi : s.regs.rdi.toBitVec.toNat = h) (hh : h < 2 ^ 32)
    (hsi : s.regs.rsi.toBitVec.toNat % 2 ^ 32 = v)
    (hS : WrOK s.regs.r14.toBitVec 4096) (hM : WrOK T.base (8 * T.slots.length)) (hrs : RdOK s.regs.rsp.toBitVec 8)
    (hm : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (T1MCells s.regs.r14.toBitVec T ∗ F)) :
    Runs (Kraken.Labels.label! "kr_type_put__t1m") { s with dmem := m } (Done s ra (sidePut T h v) F) :=
  (pcuts s T h v F ra).runs_label
    (fun | .t1m => r_t1m hk s F ra hok | .probe d => r_probe hk s F ra hok hh hM d)
    .t1m rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl, rfl⟩, hdi, hsi, hS, hrs⟩ hm

end ConLecheX86.F2.Prove.Kept.TypePutJ
