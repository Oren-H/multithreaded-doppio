import ConLecheX86.F2.Prove.Kept.SidePut
import ConLecheX86.F2.Prove.Kept.SideGet
import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.Prove.Kept.XPutFind

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.Kept (SX sidePut sideWord)

namespace ConLecheX86.F2.Prove.Kept.PwmPut

/-- `pwm_put__probe:` (8 instructions). -/
def b2 : Program := ⸨prog|
pwm_put__probe:
  movq (%r8,%rcx), %rdx
  testq %rdx, %rdx
  je pwm_put__new
  cmpl %edi, %edx
  je pwm_put__store
  addq $8, %rcx
  andq $16777208, %rcx
  jmp pwm_put__probe⸩

/-- `pwm_put__new:` (5 instructions). -/
def b3 : Program := ⸨prog|
pwm_put__new:
  movq 1584(%r14), %rdx
  cmpq $1048576, %rdx
  jae pwm_put__done
  addq $1, %rdx
  movq %rdx, 1584(%r14)⸩

/-- `pwm_put__store:` (4 instructions). -/
def b4 : Program := ⸨prog|
pwm_put__store:
  movl %esi, %edx
  shlq $32, %rdx
  orq %rdi, %rdx
  movq %rdx, (%r8,%rcx)⸩

/-- `pwm_put__done:` (1 instruction). -/
def b5 : Program := ⸨prog|
pwm_put__done:
  retq⸩

/-- The piece's blocks: from `pwm_put__probe` to `pwm_put__done`. -/
def pcode : Program := b2 ++ b3 ++ b4 ++ b5

/-- The cells of PWM at `S`: the base word, the count word and the slots. -/
def PwmCells (S : BitVec 64) (t : SideImg) : SepProp :=
  ((S + 1576#64) ↦₆₄ t.base) ∗ ((S + 1584#64) ↦₆₄ BitVec.ofNat 64 t.count) ∗ (t.base ↦₆₄* t.slots)

/-- What every function of PWM keeps: the side table's facts, the capacity `2 ^ 21`, the limit `2 ^ 20`. -/
structure PwmOK (t : SideImg) : Prop where
  side : SideOK t
  lg : t.lg = 21
  limit : t.limit = 2 ^ 20

/-! ## Word lemmas of the immediates -/

/-- The home slot's byte offset, `((h * HC) >> 40) & -8`, at capacity `2 ^ 21`. -/
theorem rcx0 (t : SideImg) {r : BitVec 64} {h : Nat} (hr : r.toNat = h) (hlg : t.lg = 21) :
    (((11400714819323198485#64 * r) >>> 40) &&& 18446744073709551608#64).toNat =
      8 * (SX t).walk ((SX t).home h) 0 := by
  have e := XGet.XB.rax0 (SX t) hr (by show 1 ≤ t.lg; omega) (by show t.lg ≤ 31; omega)
  rw [XGet.XB.shamt61 (by show t.lg ≤ 31; omega)] at e
  have e40 : 61 - (SX t).lg = 40 := by show 61 - t.lg = 40; omega
  rw [e40] at e
  exact e

/-- The probe's step `addq $8; andq $(2^21-1)*8` at capacity `2 ^ 21`. -/
theorem wrap8i (t : SideImg) {r : BitVec 64} {i : Nat} (hr : r.toNat = 8 * i) (hi : i < (SX t).n)
    (hlg : t.lg = 21) : ((r + 8#64) &&& 16777208#64).toNat = 8 * ((i + 1) % (SX t).n) := by
  have e := XGet.XB.wrap8 (SX t) hr hi (by show t.lg ≤ 31; omega)
  have em : BitVec.ofNat 64 (((SX t).n - 1) * 8) = 16777208#64 := by
    show BitVec.ofNat 64 ((2 ^ t.lg - 1) * 8) = 16777208#64
    rw [hlg]
  rw [em] at e
  exact e

variable [XHost]

/-- The end of the piece: a return to `ra` from the state `s0` at `pwm_put__probe`, with `rsp` one cell above,
`rax`, the callee-saved registers, DF and `Kept` as at `s0`, and PWM's image `m'` in place of the one at `s0`. -/
def Done (s0 : MachineData) (ra : Int64) (m' : SideImg) (F : SepProp) : MachineState → Prop := fun st =>
  st.pc = ra ∧ st.data.regs.rsp.toBitVec = s0.regs.rsp.toBitVec + 8#64 ∧
    Kraken.X64.SysV.SavedRegs s0 st.data ∧ st.data.df = s0.df ∧ Kept s0 st.data ∧
    st.data.regs.rax = s0.regs.rax ∧
    st.data.dmem ⊨ (s0.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (PwmCells s0.regs.r14.toBitVec m' ∗ F)

inductive PCut | probe (d : Nat)

/-- What holds of the registers everywhere in the piece (`s0` the state at `pwm_put__probe`). -/
def PRegs (s0 : MachineData) (h v : Nat) (s : MachineData) : Prop :=
  s.regs.rsp = s0.regs.rsp ∧ Kraken.X64.SysV.SavedRegs s0 s ∧ s.df = s0.df ∧ Kept s0 s ∧
  s.regs.rax = s0.regs.rax ∧ s.regs.rdi.toBitVec.toNat = h ∧ s.regs.rsi.toBitVec.toNat % 2 ^ 32 = v ∧
  WrOK s.regs.r14.toBitVec 4096 ∧ RdOK s.regs.rsp.toBitVec 8

/-- The cut table of the piece: the probe loop's head after `d` probes. -/
def pcuts (s0 : MachineData) (m : SideImg) (h v : Nat) (F : SepProp) (ra : Int64) : Cuts PCut where
  lab | .probe _ => "pwm_put__probe"
  pre
    | .probe d => fun s => PRegs s0 h v s ∧ s.regs.r8.toBitVec = m.base ∧
        s.regs.rcx.toBitVec.toNat = 8 * (SX m).walk ((SX m).home h) d ∧ d < (SX m).n ∧
        (SX m).stopAux h ((SX m).n - d) d = (SX m).stop h ∧
        (∀ e, e < d → (SX m).slot ((SX m).walk ((SX m).home h) e) ≠ 0#64)
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (PwmCells s.regs.r14.toBitVec m ∗ F))
  meas
    | .probe d => fun _ => (SX m).n - d

omit [XHost] in
theorem done_of {s0 s st : MachineData} {ra : Int64} {m' : SideImg} {F : SepProp}
    (hsp : s.regs.rsp = s0.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs s0 s) (hdf : s.df = s0.df)
    (hkept : Kept s0 s) (hax : s.regs.rax = s0.regs.rax) (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64)
    (hsv : Kraken.X64.SysV.SavedRegs s st) (hdf' : st.df = s.df) (hk' : Kept s st) (hax' : st.regs.rax = s.regs.rax)
    (hm : st.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (PwmCells s.regs.r14.toBitVec m' ∗ F)) :
    Done s0 ra m' F ⟨st, ra⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsaved
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsv
  obtain ⟨k1, k2, k3, k4⟩ := hkept
  obtain ⟨j1, j2, j3, j4⟩ := hk'
  refine ⟨rfl, by rw [hrsp, hsp], ⟨g1.trans h1, g2.trans h2, g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6⟩,
    hdf'.trans hdf, ⟨j1.trans k1, j2.trans k2, j3.trans k3, j4.trans k4⟩, hax'.trans hax, ?_⟩
  rw [← hsp, ← h5]
  exact hm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem r_probe {k : Nat} (hk : XInfixAt pcode k) (s0 : MachineData) {T : SideImg} {h v : Nat} (F : SepProp)
    (ra : Int64) (hok : PwmOK T) (hh : h < 2 ^ 32) (hM : WrOK T.base (8 * T.slots.length)) (d : Nat) :
    (pcuts s0 T h v F ra).Region (Done s0 ra (sidePut T h v) F) (.probe d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hax, hdi, hsi, hS, hrs⟩, hr8, hrcx, hd, hstop, hprev⟩ := hpre
  simp only [PwmCells]
  rw [← hr8]
  rw [← hr8] at hM
  have hwl' : (SX T).walk ((SX T).home h) d < (SX T).n := XGet.XL.walk_lt _ _ _
  have hlen : T.slots.length = (SX T).n := hok.side.len
  have hwl : (SX T).walk ((SX T).home h) d < T.slots.length := by rw [hlen]; exact hwl'
  have hi : s.regs.rcx.toBitVec.toNat / 8 = (SX T).walk ((SX T).home h) d := by omega
  have hmw : s.regs.r8.toBitVec.toNat + 8 * T.slots.length < 2 ^ 64 := by rw [hr8]; exact hok.side.wrap
  have hnd : (SX T).n - d = ((SX T).n - (d + 1)) + 1 := by omega
  have hsl : T.slots.getD (s.regs.rcx.toBitVec.toNat / 8) 0#64 = (SX T).slot ((SX T).walk ((SX T).home h) d) := by
    rw [hi]; rfl
  xrun hk
  ·
    have hnz := XGet.XB.ne_of_beq0 (by assumption)
    have hne := XGet.XB.lo32_of_ne hdi hh (by assumption)
    rw [hsl] at hnz hne
    have hd1 : d + 1 < (SX T).n := by
      refine Nat.lt_of_not_le fun hc => ?_
      obtain ⟨de, hde, hz⟩ := SP.exists_empty hok.side ((SX T).home h)
      rcases Nat.lt_or_ge de d with h' | h'
      · exact hprev de h' hz
      · have : de = d := by omega
        subst this; exact hnz hz
    xcut (.probe (d + 1))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hax, hdi, hsi, hS, hrs⟩, hr8, ?_, hd1, ?_, ?_⟩
      · show ((s.regs.rcx.toBitVec + 8#64) &&& 16777208#64).toNat = 8 * (SX T).walk ((SX T).home h) (d + 1)
        rw [wrap8i T hrcx hwl' hok.lg, XGet.XL.walk_succ]
      · rw [← hstop, hnd, ConLecheX86.Prove.Kept.XPut.PL.stopAux_next (SX T) hnz hne]
      · intro e he
        rcases Nat.lt_or_ge e d with h' | h'
        · exact hprev e h'
        · have : e = d := by omega
          subst this; exact hnz
    · simp only [PwmCells]
      rw [hr8] at hm
      xsep hm
    · show (SX T).n - (d + 1) < (SX T).n - d
      omega
  ·
    have hz : (SX T).slot ((SX T).walk ((SX T).home h) d) = 0#64 := by rw [← hsl]; assumption
    have hstop' : (SX T).stop h = (SX T).walk ((SX T).home h) d := by
      rw [← hstop, hnd, ConLecheX86.Prove.Kept.XPut.PL.stopAux_empty (SX T) hz]
    have hc : (BitVec.ofNat 64 T.count).ult 1048576#64 = false := by assumption
    have hlt : T.limit < 2 ^ 64 := by rw [hok.limit]; decide
    have hct : T.count < 2 ^ 64 := by have := hok.side.limit; omega
    have elim : (1048576#64 : BitVec 64) = BitVec.ofNat 64 T.limit := by rw [hok.limit]
    rw [elim, ConLecheX86.Prove.Kept.XPut.PL.ult_ofNat hct hlt] at hc
    have heq : sidePut T h v = T := SP.sidePut_full T (by rw [hstop']; exact hz)
      (fun hc' => by simp only [decide_eq_false_iff_not] at hc; exact hc hc')
    xend
    rw [heq]
    refine done_of hsp hsaved hdf hkept hax rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ rfl ?_
    rw [hr8] at hm
    simp only [PwmCells]; xsep hm
  ·
    have hz : (SX T).slot ((SX T).walk ((SX T).home h) d) = 0#64 := by rw [← hsl]; assumption
    have hstop' : (SX T).stop h = (SX T).walk ((SX T).home h) d := by
      rw [← hstop, hnd, ConLecheX86.Prove.Kept.XPut.PL.stopAux_empty (SX T) hz]
    have hc : (BitVec.ofNat 64 T.count).ult 1048576#64 = true := by assumption
    have hlt : T.limit < 2 ^ 64 := by rw [hok.limit]; decide
    have hct : T.count < 2 ^ 64 := by have := hok.side.limit; omega
    have elim : (1048576#64 : BitVec 64) = BitVec.ofNat 64 T.limit := by rw [hok.limit]
    rw [elim, ConLecheX86.Prove.Kept.XPut.PL.ult_ofNat hct hlt, decide_eq_true_iff] at hc
    have heq := SP.sidePut_new T (v := v) (by rw [hstop']; exact hz) hc
    xend
    rw [heq]
    refine done_of hsp hsaved hdf hkept hax rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ rfl ?_
    rw [SP.word_val hdi hh hsi, hr8, hi, ← hstop', BitVec.ofNat_add_ofNat] at hm
    simp only [PwmCells] at hm ⊢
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
    refine done_of hsp hsaved hdf hkept hax rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ rfl ?_
    rw [SP.word_val hdi hh hsi, hr8, hi, ← hstop'] at hm
    simp only [PwmCells] at hm ⊢
    xsep hm

/-- **The piece from `pwm_put__probe`**: with the key `h < 2^32` in `rdi`, the value in `esi` (`v` = its low 32
bits), PWM's image `T` (`PwmOK`) and any frame `F`, the slots' base in `r8` and the home slot's byte offset in `rcx`,
the return cell holding `ra`, and the access facts, every run returns to `ra` with PWM's image `sidePut T h v` and
`rax` as it was. -/
theorem probe_runs {k : Nat} (hk : XInfixAt pcode k) {s : MachineData} {m : DataMem} {T : SideImg} {h v : Nat}
    {F : SepProp} {ra : Int64}
    (hok : PwmOK T) (hdi : s.regs.rdi.toBitVec.toNat = h) (hh : h < 2 ^ 32)
    (hsi : s.regs.rsi.toBitVec.toNat % 2 ^ 32 = v)
    (hS : WrOK s.regs.r14.toBitVec 4096) (hM : WrOK T.base (8 * T.slots.length)) (hrs : RdOK s.regs.rsp.toBitVec 8)
    (hr8 : s.regs.r8.toBitVec = T.base) (hrcx : s.regs.rcx.toBitVec.toNat = 8 * (SX T).walk ((SX T).home h) 0)
    (hm : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (PwmCells s.regs.r14.toBitVec T ∗ F)) :
    Runs (Kraken.Labels.label! "pwm_put__probe") { s with dmem := m } (Done s ra (sidePut T h v) F) :=
  (pcuts s T h v F ra).runs_label
    (fun | .probe d => r_probe hk s F ra hok hh hM d)
    (.probe 0) rfl
    ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, hdi, hsi, hS, hrs⟩, hr8, hrcx,
      Nat.two_pow_pos _, by rw [Nat.sub_zero]; rfl, fun e he => absurd he (Nat.not_lt_zero e)⟩ hm

end ConLecheX86.F2.Prove.Kept.PwmPut
