import ConLecheX86.F2.Prove.Kept.TypePutJProbe

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept

namespace ConLecheX86.F2.Prove.Kept.InferPut

/-- `infer__pt1m:` (6 instructions). -/
def p0 : Program := ⸨prog|
infer__pt1m:
  movabsq $11400714819323198485, %rdx
  imulq %rbx, %rdx
  movzbl 1552(%r14), %ecx
  shrq %cl, %rdx
  andq $-8, %rdx
  movq 1536(%r14), %r8⸩

/-- `infer__pprobe:` (8 instructions). -/
def p1 : Program := ⸨prog|
infer__pprobe:
  movq (%r8,%rdx), %rcx
  testq %rcx, %rcx
  je infer__pnew
  cmpl %ebx, %ecx
  je infer__pstore
  addq $8, %rdx
  andq 1544(%r14), %rdx
  jmp infer__pprobe⸩

/-- `infer__pnew:` (5 instructions). -/
def p2 : Program := ⸨prog|
infer__pnew:
  movq 1560(%r14), %rcx
  cmpq 1568(%r14), %rcx
  jae infer__pdone
  addq $1, %rcx
  movq %rcx, 1560(%r14)⸩

/-- `infer__pstore:` (4 instructions). -/
def p3 : Program := ⸨prog|
infer__pstore:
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

inductive PCut | t1m | probe (d : Nat)

/-- What holds of the registers everywhere in the piece (`s0` the state at `infer__pt1m`). -/
def PRegs (s0 : MachineData) (h v : Nat) (s : MachineData) : Prop :=
  s.regs.rsp = s0.regs.rsp ∧ Kraken.X64.SysV.SavedRegs s0 s ∧ s.df = s0.df ∧ Kept s0 s ∧
  s.regs.rbx.toBitVec.toNat = h ∧ s.regs.rax.toBitVec.toNat % 2 ^ 32 = v ∧
  WrOK s.regs.r14.toBitVec 4096 ∧ RdOK s.regs.rsp.toBitVec 16 ∧ s.regs.rax = s0.regs.rax

/-- The cut table of the piece: its head and the probe loop's head after `d` probes. -/
def pcuts (s0 : MachineData) (m : SideImg) (h v : Nat) (b : BitVec 64) (F : SepProp) (ra : Int64) :
    Cuts PCut where
  lab | .t1m => "infer__pt1m" | .probe _ => "infer__pprobe"
  pre
    | .t1m => PRegs s0 h v
    | .probe d => fun s => PRegs s0 h v s ∧ s.regs.r8.toBitVec = m.base ∧
        s.regs.rdx.toBitVec.toNat = 8 * (SX m).walk ((SX m).home h) d ∧ d < (SX m).n ∧
        (SX m).stopAux h ((SX m).n - d) d = (SX m).stop h ∧
        (∀ e, e < d → (SX m).slot ((SX m).walk ((SX m).home h) e) ≠ 0#64)
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ b) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ (T1MCells s.regs.r14.toBitVec m ∗ F))
  meas
    | .t1m => fun _ => 2 ^ 64
    | .probe d => fun _ => (SX m).n - d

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
    (F : SepProp) (ra : Int64) (hok : SideOK T) :
    (pcuts s0 T h v b F ra).Region (Done s0 b ra (sidePut T h v) F) .t1m := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hbx, hax, hS, hrs, hra⟩ := hpre
  simp only [T1MCells, SideCells]
  have hr0 := XGet.XB.rax0 (SX T) hbx hok.lg_pos hok.lg_le
  have hf0 : (SX T).stopAux h ((SX T).n - 0) 0 = (SX T).stop h := by rw [Nat.sub_zero]; rfl
  xrun hk
  xcut (.probe 0)
  · exact ⟨⟨hsp, hsaved, hdf, hkept, hbx, hax, hS, hrs, hra⟩, rfl, hr0, Nat.two_pow_pos _, hf0,
      fun e he => absurd he (Nat.not_lt_zero e)⟩
  · simp only [T1MCells, SideCells]; xsep hm
  · show (SX T).n - 0 < 2 ^ 64
    have : (SX T).n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hok.lg_le
    omega

set_option maxHeartbeats 4000000 in
theorem r_probe {k : Nat} (hk : XInfixAt code k) (s0 : MachineData) {T : SideImg} {h v : Nat} (b : BitVec 64)
    (F : SepProp) (ra : Int64) (hok : SideOK T) (hh : h < 2 ^ 32) (hM : WrOK T.base (8 * T.slots.length))
    (d : Nat) :
    (pcuts s0 T h v b F ra).Region (Done s0 b ra (sidePut T h v) F) (.probe d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hbx, hax, hS, hrs, hra⟩, hr8, hrdx, hd, hstop, hprev⟩ := hpre
  simp only [T1MCells, SideCells]
  rw [← hr8]
  rw [← hr8] at hM
  have hwl' : (SX T).walk ((SX T).home h) d < (SX T).n := XGet.XL.walk_lt _ _ _
  have hlen : T.slots.length = (SX T).n := hok.len
  have hwl : (SX T).walk ((SX T).home h) d < T.slots.length := by rw [hlen]; exact hwl'
  have hi : s.regs.rdx.toBitVec.toNat / 8 = (SX T).walk ((SX T).home h) d := by omega
  have hmw : s.regs.r8.toBitVec.toNat + 8 * T.slots.length < 2 ^ 64 := by rw [hr8]; exact hok.wrap
  have hnd : (SX T).n - d = ((SX T).n - (d + 1)) + 1 := by omega
  have hsl : T.slots.getD (s.regs.rdx.toBitVec.toNat / 8) 0#64 = (SX T).slot ((SX T).walk ((SX T).home h) d) := by
    rw [hi]; rfl
  xrun hk
  ·
    have hnz := XGet.XB.ne_of_beq0 (by assumption)
    have hne := XGet.XB.lo32_of_ne hbx hh (by assumption)
    rw [hsl] at hnz hne
    have hd1 : d + 1 < (SX T).n := by
      refine Nat.lt_of_not_le fun hc => ?_
      obtain ⟨de, hde, hz⟩ := SP.exists_empty hok ((SX T).home h)
      rcases Nat.lt_or_ge de d with h' | h'
      · exact hprev de h' hz
      · have : de = d := by omega
        subst this; exact hnz hz
    xcut (.probe (d + 1))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hbx, hax, hS, hrs, hra⟩, hr8, ?_, hd1, ?_, ?_⟩
      · show ((s.regs.rdx.toBitVec + 8#64) &&& BitVec.ofNat 64 (((SX T).n - 1) * 8)).toNat =
          8 * (SX T).walk ((SX T).home h) (d + 1)
        rw [XGet.XB.wrap8 (SX T) hrdx hwl' hok.lg_le, XGet.XL.walk_succ]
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
    refine done_of hsp hsaved hdf hra ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first | rfl | (show _ = _ + 16#64; bv_omega) | skip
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
    refine done_of hsp hsaved hdf hra ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first | rfl | (show _ = _ + 16#64; bv_omega) | skip
    rw [SP.word_val hbx hh hax, hr8, hi, ← hstop', BitVec.ofNat_add_ofNat] at hm
    simp only [T1MCells, SideCells, SideImg.n] at hm ⊢
    xsep hm
  ·
    have hnz := XGet.XB.ne_of_beq0 (by assumption)
    have hl := XGet.XB.lo32_of_eq hbx hh (by assumption)
    rw [hsl] at hnz hl
    have hstop' : (SX T).stop h = (SX T).walk ((SX T).home h) d := by
      rw [← hstop, hnd, ConLecheX86.Prove.Kept.XPut.PL.stopAux_hit (SX T) hnz hl]
    have heq := SP.sidePut_hit T (v := v) (by rw [hstop']; exact hnz)
    xend
    rw [heq]
    refine done_of hsp hsaved hdf hra ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first | rfl | (show _ = _ + 16#64; bv_omega) | skip
    rw [SP.word_val hbx hh hax, hr8, hi, ← hstop'] at hm
    simp only [T1MCells, SideCells, SideImg.n] at hm ⊢
    xsep hm

/-- **The piece from `infer__pt1m`**: with the key `h < 2^32` in `rbx`, the type in `eax` (`v` = its low 32 bits),
T1M's image `T` (`SideOK`) and any frame `F`, the saved word `b` and the return cell holding `ra` on the stack, and
the access facts, every run returns to `ra` with T1M's image `sidePut T h v`, `rbx = b` and `rax` unchanged. -/
theorem pt1m_runs {k : Nat} (hk : XInfixAt code k) {s : MachineData} {m : DataMem} {T : SideImg} {h v : Nat}
    {b : BitVec 64} {F : SepProp} {ra : Int64}
    (hok : SideOK T) (hbx : s.regs.rbx.toBitVec.toNat = h) (hh : h < 2 ^ 32)
    (hax : s.regs.rax.toBitVec.toNat % 2 ^ 32 = v)
    (hS : WrOK s.regs.r14.toBitVec 4096) (hM : WrOK T.base (8 * T.slots.length))
    (hrs : RdOK s.regs.rsp.toBitVec 16)
    (hm : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ b) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗
      (T1MCells s.regs.r14.toBitVec T ∗ F)) :
    Runs (Kraken.Labels.label! "infer__pt1m") { s with dmem := m } (Done s b ra (sidePut T h v) F) :=
  (pcuts s T h v b F ra).runs_label
    (fun | .t1m => r_t1m hk s b F ra hok | .probe d => r_probe hk s b F ra hok hh hM d)
    .t1m rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl, rfl⟩, hbx, hax, hS, hrs, rfl⟩ hm

end ConLecheX86.F2.Prove.Kept.InferPut
