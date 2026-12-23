import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86Text.Lps

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.F9.LpsHas

/-! ## The code -/

def b0 : Program := ⸨prog|
lps_has:
  xorl %ecx, %ecx⸩

def b1 : Program := ⸨prog|
lps_has__loop:
  cmpq %rsi, %rcx
  jae lps_has__no
  cmpl (%rdi,%rcx,4), %edx
  je lps_has__yes
  addq $1, %rcx
  jmp lps_has__loop⸩

def b2 : Program := ⸨prog|
lps_has__yes:
  movl $1, %eax
  retq⸩

def b3 : Program := ⸨prog|
lps_has__no:
  xorl %eax, %eax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3

/-! ## The contract -/

/-- The ghost values of a call: the list's address, its u32 cells, the handle looked for. -/
structure Args where
  p : BitVec 64
  as : List (BitVec 32)
  h : BitVec 32

/-- The caller-saved registers `lps_has` does not write (it writes `rax rcx` and the flags only). -/
def Untouched (t s : MachineData) : Prop :=
  s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧
  s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9 ∧ s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11

/-- The contract of `lps_has` (System V: rdi p, rsi n as a 64-bit count, edx h). The list is lent read-only. -/
def lpsHasC [XHost] : Contract Args where
  pre x _ := x.p ↦₃₂ᵣ* x.as
  args x t := t.regs.rdi.toBitVec = x.p ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.as.length ∧
    t.regs.rdx.toBitVec.setWidth 32 = x.h ∧ x.as.length < 2 ^ 60
  post x _ _ := x.p ↦₃₂ᵣ* x.as
  res x t s := s.regs.rax.toBitVec = (if x.h ∈ x.as then 1#64 else 0#64) ∧ Untouched t s
  acc x _ := X86WP.RdOK x.p (4 * x.as.length)

theorem ult_ofNat (j : BitVec 64) {n : Nat} (hn : n < 2 ^ 64) :
    j.ult (BitVec.ofNat 64 n) = decide (j.toNat < n) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-! ## The cut table -/

inductive Cut | entry | loop

variable [XHost]

/-- What holds at the loop head besides the counter. -/
def LoopRegs (x : Args) (t : MachineData) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ Untouched t s ∧
  s.regs.rdi.toBitVec = x.p ∧ s.regs.rsi.toBitVec = BitVec.ofNat 64 x.as.length ∧
  s.regs.rdx.toBitVec.setWidth 32 = x.h ∧ x.as.length < 2 ^ 60 ∧
  X86WP.RdOK s.regs.rdi.toBitVec (4 * x.as.length) ∧ X86WP.RdOK s.regs.rsp.toBitVec 8

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "lps_has" | .loop => "lps_has__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        Untouched t s ∧ lpsHasC.args x s ∧ lpsHasC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .loop => fun s => LoopRegs x t s ∧ s.regs.rcx.toBitVec.toNat ≤ x.as.length ∧
        x.h ∉ x.as.take s.regs.rcx.toBitVec.toNat
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (lpsHasC.pre x t.noMem ∗ R))
    | .loop => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((s.regs.rdi.toBitVec ↦₃₂ᵣ* x.as) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop => fun s => x.as.length - s.regs.rcx.toBitVec.toNat

/-- A return of `lps_has`. -/
theorem lh_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hun : Untouched t st)
    (hres : st.regs.rax.toBitVec = if x.h ∈ x.as then 1#64 else 0#64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
      ((x.p ↦₃₂ᵣ* x.as) ∗ R)) :
    lpsHasC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres, hun⟩
  apply sysv_ret_mem (by omega)
  simp only [lpsHasC, BitVec.sub_zero]
  refine SepProp.Satisfies.mono ?_ hm
  exact SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)

omit [XHost] in
theorem not_mem_take_succ {as : List (BitVec 32)} {h : BitVec 32} {i : Nat} (hi : i < as.length)
    (hn : h ∉ as.take i) (hne : h ≠ as.getD i 0#32) : h ∉ as.take (i + 1) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hne
  simp only [Option.toList_some, List.mem_append, List.mem_singleton, not_or]
  exact ⟨hn, hne⟩

omit [XHost] in
theorem mem_of_getD {as : List (BitVec 32)} {h : BitVec 32} {i : Nat} (hi : i < as.length)
    (he : h = as.getD i 0#32) : h ∈ as := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at he
  rw [he]; exact List.getElem_mem hi

theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (lpsHasC.Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hun, hdi, hsi, hdx, h60, hrA, hrS⟩, hi, hnot⟩ := hpre
  have hi1 : (s.regs.rcx.toBitVec + 1#64).toNat = s.regs.rcx.toBitVec.toNat + 1 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  xrun hk
  · rename_i hlt
    rw [hsi, ult_ofNat _ (by omega)] at hlt
    simp only [decide_eq_true_eq] at hlt
    rw [words32RO_splitB _ s.regs.rcx.toBitVec x.as hlt]
    xrun hk
    ·
      rename_i hne
      simp only [beq_eq_false_iff_ne, ne_eq] at hne
      rw [hdx] at hne
      xcut .loop
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hun, hdi, hsi, hdx, h60, hrA, hrS⟩, by rw [hi1]; omega,
          by rw [hi1]; exact not_mem_take_succ hlt hnot hne⟩
      · rw [words32RO_splitB _ s.regs.rcx.toBitVec x.as hlt]
        exact hm
      · rw [hi1]; omega
    ·
      rename_i heq
      rw [hdx] at heq
      xend
      rw [← words32RO_splitB _ s.regs.rcx.toBitVec x.as hlt, hdi, hsp] at hm
      refine lh_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun ?_ hm
      show (1#64 : BitVec 64) = _
      simp only [mem_of_getD hlt heq, ↓reduceIte]
  ·
    rename_i hge _
    rw [hsi, ult_ofNat _ (by omega)] at hge
    simp only [decide_eq_false_iff_not] at hge
    have hn : s.regs.rcx.toBitVec.toNat = x.as.length := by omega
    rw [hn, List.take_length] at hnot
    xend
    rw [hdi, hsp] at hm
    refine lh_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun ?_ hm
    show (0#64 : BitVec 64) = _
    simp only [hnot, ↓reduceIte]

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (lpsHasC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hun, ⟨hdi, hsi, hdx, h60⟩, hra, hrS⟩ := hpre
  simp only [lpsHasC] at hmem hra
  xrun hk
  xcut .loop
  · exact ⟨⟨hsp, hsaved, hdf, hkept, hun, hdi, hsi, hdx, h60, hdi ▸ hra, hrS⟩, Nat.zero_le _,
      by simp⟩
  · simp only [lpsHasC] at hm
    rw [hdi]
    exact hm
  · show x.as.length - 0 < 2 ^ 64; omega

/-- **`lps_has` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem lpsHas_meets_code {k : Nat} (hk : XInfixAt code k) :
    lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .loop => r_loop hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

omit [XHost] in
/-- The hand-written blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Lps.fn.lps_has := by rfl

/-- **`lps_has` meets `lpsHasC`**: the code the reader reads from the pinned text, placed
anywhere in any host program, for every input, every caller's frame and return address. -/
theorem lps_has_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Lps.fn.lps_has k) :
    lpsHasC.Meets 0 (Kraken.Labels.label! "lps_has") :=
  lpsHas_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.F9.LpsHas
