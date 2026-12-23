import ConLecheX86.F2.Prove.Kept.PwmPutProbe

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.Kept (SX)
open ConLecheX86.F2.Prove.Kept.PwmPut (PwmCells PwmOK rcx0 wrap8i)

namespace ConLecheX86.F2.Prove.Kept.PwmGet

/-- `prop_pw__const:` (5 instructions): the home slot's byte offset and the slots' base. -/
def g0 : Program := ⸨prog|
prop_pw__const:
  movabsq $11400714819323198485, %rax
  imulq %rdi, %rax
  shrq $40, %rax
  andq $-8, %rax
  movq 1576(%r14), %rcx⸩

/-- `prop_pw__pwm_probe:` (8 instructions). -/
def g1 : Program := ⸨prog|
prop_pw__pwm_probe:
  movq (%rcx,%rax), %rdx
  testq %rdx, %rdx
  je prop_pw__pwm_miss
  cmpl %edi, %edx
  je prop_pw__pwm_hit
  addq $8, %rax
  andq $16777208, %rax
  jmp prop_pw__pwm_probe⸩

/-- `prop_pw__pwm_hit:` (3 instructions). -/
def g2 : Program := ⸨prog|
prop_pw__pwm_hit:
  shrq $32, %rdx
  movl %edx, %eax
  retq⸩

/-- The piece's blocks: from `prop_pw__const` to `prop_pw__pwm_hit`. -/
def gcode : Program := g0 ++ g1 ++ g2

/-- The value as `shrq $32, %rdx; movl %edx, %eax` leaves it: the high half of the slot. -/
theorem hi_val (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32))).toNat = w.toNat / 2 ^ 32 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := w.isLt
  omega

variable [XHost]

/-- The registers the piece does not write (all but `rax`, `rcx`, `rdx`) and DF, as at `s0`. -/
def GKeep (s0 s : MachineData) : Prop :=
  s.regs.rbx = s0.regs.rbx ∧ s.regs.rsp = s0.regs.rsp ∧ s.regs.rbp = s0.regs.rbp ∧ s.regs.rsi = s0.regs.rsi ∧
  s.regs.rdi = s0.regs.rdi ∧ s.regs.r8 = s0.regs.r8 ∧ s.regs.r9 = s0.regs.r9 ∧ s.regs.r10 = s0.regs.r10 ∧
  s.regs.r11 = s0.regs.r11 ∧ s.regs.r12 = s0.regs.r12 ∧ s.regs.r13 = s0.regs.r13 ∧ s.regs.r14 = s0.regs.r14 ∧
  s.regs.r15 = s0.regs.r15 ∧ s.df = s0.df

/-- The two ends of the piece from `s0` at `prop_pw__const` (key `h`, PWM's image `m`, frame `F`): a return to `ra`
with `rax` the value of the key's slot, or `prop_pw__pwm_miss` with no slot of the key; the memory as at `s0`. -/
def GEnd (s0 : MachineData) (ra : Int64) (m : SideImg) (h : Nat) (F : SepProp) : MachineState → Prop := fun st =>
  ((st.pc = ra ∧ st.data.regs.rsp.toBitVec = s0.regs.rsp.toBitVec + 8#64 ∧
      Kraken.X64.SysV.SavedRegs s0 st.data ∧ st.data.df = s0.df ∧
      ∃ i, m.find h = some i ∧ st.data.regs.rax.toBitVec.toNat = m.val i) ∨
    (st.pc = Kraken.Labels.label! "prop_pw__pwm_miss" ∧ GKeep s0 st.data ∧ m.find h = none)) ∧
  st.data.dmem ⊨ (s0.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (PwmCells s0.regs.r14.toBitVec m ∗ F)

inductive GCut | entry | probe (d : Nat)

/-- What holds of the registers everywhere in the piece. -/
def GRegs (s0 : MachineData) (h : Nat) (s : MachineData) : Prop :=
  GKeep s0 s ∧ s.regs.rdi.toBitVec.toNat = h ∧ RdOK s.regs.r14.toBitVec 4096 ∧ RdOK s.regs.rsp.toBitVec 8

/-- The cut table of the piece: its head and the probe loop's head after `d` probes. -/
def gcuts (s0 : MachineData) (m : SideImg) (h : Nat) (F : SepProp) (ra : Int64) : Cuts GCut where
  lab | .entry => "prop_pw__const" | .probe _ => "prop_pw__pwm_probe"
  pre
    | .entry => GRegs s0 h
    | .probe d => fun s => GRegs s0 h s ∧ s.regs.rcx.toBitVec = m.base ∧
        s.regs.rax.toBitVec.toNat = 8 * (SX m).walk ((SX m).home h) d ∧ d < (SX m).n ∧
        (SX m).findAux h ((SX m).n - d) d = (SX m).find h ∧
        (∀ e, e < d → (SX m).slot ((SX m).walk ((SX m).home h) e) ≠ 0#64)
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (PwmCells s.regs.r14.toBitVec m ∗ F))
  meas
    | .entry => fun _ => 2 ^ 64
    | .probe d => fun _ => (SX m).n - d

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt gcode k) (s0 : MachineData) {T : SideImg} {h : Nat} (F : SepProp)
    (ra : Int64) (hok : PwmOK T) :
    (gcuts s0 T h F ra).Region (GEnd s0 ra T h F) .entry := by
  xenter hk
  obtain ⟨hkeep, hdi, hS, hrs⟩ := hpre
  simp only [PwmCells]
  have hr0 := rcx0 T hdi hok.lg
  have hf0 : (SX T).findAux h ((SX T).n - 0) 0 = (SX T).find h := by rw [Nat.sub_zero]; rfl
  xrun hk
  xcut (.probe 0)
  · exact ⟨⟨hkeep, hdi, hS, hrs⟩, rfl, hr0, Nat.two_pow_pos _, hf0, fun e he => absurd he (Nat.not_lt_zero e)⟩
  · simp only [PwmCells]; xsep hm
  · show (SX T).n - 0 < 2 ^ 64
    have : (SX T).n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hok.side.lg_le
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem r_probe {k : Nat} (hk : XInfixAt gcode k) (s0 : MachineData) {T : SideImg} {h : Nat} (F : SepProp)
    (ra : Int64) (hok : PwmOK T) (hh : h < 2 ^ 32) (hM : RdOK T.base (8 * T.slots.length)) (d : Nat) :
    (gcuts s0 T h F ra).Region (GEnd s0 ra T h F) (.probe d) := by
  xenter hk
  obtain ⟨⟨hkeep, hdi, hS, hrs⟩, hrcx, hrax, hd, hfind, hprev⟩ := hpre
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14⟩ := hkeep
  simp only [PwmCells]
  rw [← hrcx]
  rw [← hrcx] at hM
  have hwl' : (SX T).walk ((SX T).home h) d < (SX T).n := XGet.XL.walk_lt _ _ _
  have hlen : T.slots.length = (SX T).n := hok.side.len
  have hwl : (SX T).walk ((SX T).home h) d < T.slots.length := by rw [hlen]; exact hwl'
  have hi : s.regs.rax.toBitVec.toNat / 8 = (SX T).walk ((SX T).home h) d := by omega
  have hmw : s.regs.rcx.toBitVec.toNat + 8 * T.slots.length < 2 ^ 64 := by rw [hrcx]; exact hok.side.wrap
  have hnd : (SX T).n - d = ((SX T).n - (d + 1)) + 1 := by omega
  have hsl : T.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = (SX T).slot ((SX T).walk ((SX T).home h) d) := by
    rw [hi]; rfl
  xrun hk
  ·
    have hz : (SX T).slot ((SX T).walk ((SX T).home h) d) = 0#64 := by rw [← hsl]; assumption
    have hnone : (SX T).find h = none := by rw [← hfind, hnd, XGet.XL.findAux_miss (SX T) hz]
    xend
    refine ⟨Or.inr ⟨rfl, ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14⟩, ?_⟩, ?_⟩
    · rw [SideGet.find_SX]; exact hnone
    · rw [hrcx, k2, k12] at hm
      simp only [PwmCells]; xsep hm
  ·
    have hnz := XGet.XB.ne_of_beq0 (v := T.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) (by assumption)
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
    · refine ⟨⟨⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14⟩, hdi, hS, hrs⟩, hrcx, ?_, hd1, ?_, ?_⟩
      · show ((s.regs.rax.toBitVec + 8#64) &&& 16777208#64).toNat = 8 * (SX T).walk ((SX T).home h) (d + 1)
        rw [wrap8i T hrax hwl' hok.lg, XGet.XL.walk_succ]
      · rw [← hfind, hnd, XGet.XL.findAux_next (SX T) hnz hne]
      · intro e he
        rcases Nat.lt_or_ge e d with h' | h'
        · exact hprev e h'
        · have : e = d := by omega
          subst this; exact hnz
    · simp only [PwmCells]
      rw [hrcx] at hm
      xsep hm
    · show (SX T).n - (d + 1) < (SX T).n - d
      omega
  ·
    have hnz := XGet.XB.ne_of_beq0 (v := T.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) (by assumption)
    have hl := XGet.XB.lo32_of_eq hdi hh (by assumption)
    rw [hsl] at hnz hl
    have hsome : (SX T).find h = some ((SX T).walk ((SX T).home h) d) := by
      rw [← hfind, hnd, XGet.XL.findAux_hit (SX T) hnz hl]
    xend
    refine ⟨Or.inl ⟨rfl, by show s.regs.rsp.toBitVec + 8#64 = _; rw [k2], ⟨k1, k3, k10, k11, k12, k13⟩, k14,
      (SX T).walk ((SX T).home h) d, by rw [SideGet.find_SX]; exact hsome, ?_⟩, ?_⟩
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (T.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32))).toNat =
        T.val ((SX T).walk ((SX T).home h) d)
      rw [hi_val, hsl, SideGet.hi32_val]
    · rw [hrcx, k2, k12] at hm
      simp only [PwmCells]; xsep hm

/-- **The inline get of PWM from `prop_pw__const`**: with the key `h < 2 ^ 32` in `rdi`, PWM's image `T` (`PwmOK`)
and any frame `F`, the return cell holding `ra`, and the read access, every run ends in `GEnd`: a return with the
value of the key's slot, or `prop_pw__pwm_miss` with no slot of the key. -/
theorem get_runs {k : Nat} (hk : XInfixAt gcode k) {s : MachineData} {m : DataMem} {T : SideImg} {h : Nat}
    {F : SepProp} {ra : Int64}
    (hok : PwmOK T) (hdi : s.regs.rdi.toBitVec.toNat = h) (hh : h < 2 ^ 32)
    (hS : RdOK s.regs.r14.toBitVec 4096) (hM : RdOK T.base (8 * T.slots.length)) (hrs : RdOK s.regs.rsp.toBitVec 8)
    (hm : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (PwmCells s.regs.r14.toBitVec T ∗ F)) :
    Runs (Kraken.Labels.label! "prop_pw__const") { s with dmem := m } (GEnd s ra T h F) :=
  (gcuts s T h F ra).runs_label
    (fun | .entry => r_entry hk s F ra hok | .probe d => r_probe hk s F ra hok hh hM d)
    .entry rfl ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hdi, hS, hrs⟩ hm

end ConLecheX86.F2.Prove.Kept.PwmGet
