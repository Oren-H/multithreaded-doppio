import ConLecheX86.Prove.Cap16.ZeroSide.Defs
import ConLecheX86.Prove.Cap16.ZeroSide.Lemmas

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.Cap16.ZeroSide

/-! ## The code -/

def b0 : Program := ⸨prog|
cap_zero_words:
  xorl %ecx, %ecx
  xorl %eax, %eax⸩

def b1 : Program := ⸨prog|
cap_zero_words__loop:
  movq %rcx, (%rdi,%rax)
  movq %rcx, 8(%rdi,%rax)
  movq %rcx, 16(%rdi,%rax)
  movq %rcx, 24(%rdi,%rax)
  movq %rcx, 32(%rdi,%rax)
  movq %rcx, 40(%rdi,%rax)
  movq %rcx, 48(%rdi,%rax)
  movq %rcx, 56(%rdi,%rax)
  addq $64, %rax
  cmpq %rsi, %rax
  jne cap_zero_words__loop
  retq⸩

def code : Program := b0 ++ b1

variable [XHost]

/-! ## The cut table -/

inductive Cut | entry | loop (i : Nat)

def ArgsKept (t s : MachineData) : Prop :=
  s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧
  s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9 ∧ s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11

/-- The number of turns: the `m` of `n = 64 m`. -/
abbrev ZwArgs.m (x : ZwArgs) : Nat := x.ws.length / 8

/-- What holds at the loop head with `i` turns done. -/
def LoopRegs (x : ZwArgs) (t : MachineData) (i : Nat) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ ArgsKept t s ∧
  x.ws.length = 8 * x.m ∧ 1 ≤ x.m ∧ s.regs.rdi.toBitVec = x.p ∧ s.regs.rsi.toBitVec.toNat = x.n ∧
  s.regs.rcx.toBitVec = 0#64 ∧ s.regs.rax.toBitVec.toNat = 64 * i ∧ i < x.m ∧
  x.p.toNat + x.n ≤ 2 ^ 64 ∧ WrOK x.p x.n ∧ RdOK s.regs.rsp.toBitVec 8

def cuts (x : ZwArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "cap_zero_words" | .loop _ => "cap_zero_words__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
        Kept t s ∧ ArgsKept t s ∧ zwC.args x s ∧ zwC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .loop i => fun s => LoopRegs x t i s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (zwC.pre x t.noMem ∗ R))
    | .loop i => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        ((s.regs.rdi.toBitVec ↦₆₄* zeroPrefix (8 * i) x.ws) ∗ R))
  meas
    | .entry => fun _ => x.m + 1
    | .loop i => fun _ => x.m - i

/-- A return of `cap_zero_words`: what the contract's outcome asks. -/
theorem zw_ret {x : ZwArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : zwC.res x t.noMem st.noMem)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((x.p ↦₆₄* List.replicate x.ws.length 0#64) ∗ R)) :
    zwC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  simp only [zwC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono ?_ hm
  exact SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)

/-! ## The two regions -/

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : ZwArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (zwC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hargk, ⟨hal, ⟨m, hm1, hlen⟩, hnw, hdi, hsi⟩, hacc, hrS⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hm' : x.m = m := by rw [ZwArgs.m, hlen]; omega
  xrun hk
  xcut (.loop 0)
  · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hargk, by rw [hlen, hm'],
      by omega, hdi, hsi, rfl, rfl, by omega, hnw, hacc, hrS⟩
  · rw [zeroPrefix_zero, hdi]
    exact hm
  · omega

theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : ZwArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (i : Nat) :
    (cuts x R ra t).Region (zwC.Outcome 0 x R ra t) (.loop i) := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hargk, hlen, hm1, hdi, hsi, hcx, hrax, hi, hnw, hacc, hrS⟩ := hpre
  have hlen' : (zeroPrefix (8 * i) x.ws).length = x.ws.length := length_zeroPrefix _ _
  have hn64 : x.n = 64 * x.m := by show 8 * x.ws.length = 64 * x.m; omega
  have hwrap : 64 * i + 64 ≤ 2 ^ 64 := by omega
  have hj0 : s.regs.rax.toBitVec.toNat / 8 = 8 * i := by rw [hrax]; omega
  have hj1 : (s.regs.rax.toBitVec.toNat + 8) / 8 = 8 * i + 1 := by rw [hrax]; omega
  have hj2 : (s.regs.rax.toBitVec.toNat + 16) / 8 = 8 * i + 2 := by rw [hrax]; omega
  have hj3 : (s.regs.rax.toBitVec.toNat + 24) / 8 = 8 * i + 3 := by rw [hrax]; omega
  have hj4 : (s.regs.rax.toBitVec.toNat + 32) / 8 = 8 * i + 4 := by rw [hrax]; omega
  have hj5 : (s.regs.rax.toBitVec.toNat + 40) / 8 = 8 * i + 5 := by rw [hrax]; omega
  have hj6 : (s.regs.rax.toBitVec.toNat + 48) / 8 = 8 * i + 6 := by rw [hrax]; omega
  have hj7 : (s.regs.rax.toBitVec.toNat + 56) / 8 = 8 * i + 7 := by rw [hrax]; omega
  have ho0 : s.regs.rax.toBitVec.toNat % 8 = 0 := by rw [hrax]; omega
  have ho1 : (s.regs.rax.toBitVec.toNat + 8) % 8 = 0 := by rw [hrax]; omega
  have ho2 : (s.regs.rax.toBitVec.toNat + 16) % 8 = 0 := by rw [hrax]; omega
  have ho3 : (s.regs.rax.toBitVec.toNat + 24) % 8 = 0 := by rw [hrax]; omega
  have ho4 : (s.regs.rax.toBitVec.toNat + 32) % 8 = 0 := by rw [hrax]; omega
  have ho5 : (s.regs.rax.toBitVec.toNat + 40) % 8 = 0 := by rw [hrax]; omega
  have ho6 : (s.regs.rax.toBitVec.toNat + 48) % 8 = 0 := by rw [hrax]; omega
  have ho7 : (s.regs.rax.toBitVec.toNat + 56) % 8 = 0 := by rw [hrax]; omega
  have hw7 : s.regs.rax.toBitVec.toNat + 56 < 2 ^ 64 := by rw [hrax]; omega
  have hbnd : 8 * i + 7 < (zeroPrefix (8 * i) x.ws).length := by rw [hlen', hlen]; omega
  have hacc' : WrOK s.regs.rdi.toBitVec x.n := by rw [hdi]; exact hacc
  have hadd : (s.regs.rax.toBitVec + 64#64).toNat = 64 * (i + 1) := by
    rw [BitVec.toNat_add, hrax]; simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  xrun hk
  ·
    have hne : (s.regs.rax.toBitVec + 64#64 == s.regs.rsi.toBitVec) = false := by assumption
    have hne' : (s.regs.rax.toBitVec + 64#64).toNat ≠ s.regs.rsi.toBitVec.toNat := by
      intro e; have := BitVec.eq_of_toNat_eq e; simp [this] at hne
    have hi' : i + 1 < x.m := by
      rw [hsi, ZwArgs.n, hlen] at hne'; omega
    xcut (.loop (i + 1))
    · exact ⟨hsp, hsaved, hdf, hkept, hargk, hlen, hm1, hdi, hsi, hcx, hadd, hi', hnw, hacc, hrS⟩
    · rw [hcx] at hm
      simp only [hj0, hj1, hj2, hj3, hj4, hj5, hj6, hj7, ho1, ho2, ho3, ho4, ho5, ho6, ho7,
        putW_W64_zero] at hm
      rw [zeroPrefix_eight] at hm
      rw [show 8 * (i + 1) = 8 * i + 8 from by omega]
      xsep hm
    · omega
  ·
    have heq : s.regs.rax.toBitVec + 64#64 = s.regs.rsi.toBitVec := by assumption
    have hn : x.ws.length ≤ 8 * i + 8 := by
      have := congrArg BitVec.toNat heq
      rw [hadd, hsi, ZwArgs.n] at this; omega
    have hraxn : s.regs.rax.toBitVec.toNat + 64 = x.n := by
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_add, hrax, hsi] at this
      simp only [BitVec.toNat_ofNat] at this; omega
    xend
    rw [hcx] at hm
    simp only [hj0, hj1, hj2, hj3, hj4, hj5, hj6, hj7, ho1, ho2, ho3, ho4, ho5, ho6,
      ho7, putW_W64_zero] at hm
    rw [zeroPrefix_eight, zeroPrefix_full _ _ hn, hdi] at hm
    obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
    obtain ⟨hdi, hsi', hdx, hr8, hr9, hr10, hr11⟩ := hargk
    refine zw_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
      ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ⟨by show (s.regs.rax.toBitVec + 64#64).toNat = x.n; omega,
        hcx, hdi, hsi', hdx, hr8, hr9, hr10, hr11⟩ ?_
    show m ⊨ _
    rw [hsp] at hm
    xsep hm

theorem zw_meets_code {k : Nat} (hk : XInfixAt code k) :
    zwC.Meets 0 (Kraken.Labels.label! "cap_zero_words") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .loop i => r_loop hk x R ra t i)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩ hmem

end ConLecheX86.Prove.Cap16.ZeroSide
