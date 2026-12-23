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

namespace ConLecheX86.Prove.F9.LpsEq

/-! ## The code -/

def b0 : Program := ⸨prog|
lps_eq:
  cmpq %rcx, %rsi
  jne lps_eq__no
  xorl %ecx, %ecx⸩

def b1 : Program := ⸨prog|
lps_eq__loop:
  cmpq %rsi, %rcx
  jae lps_eq__yes
  movl (%rdi,%rcx,4), %eax
  cmpl (%rdx,%rcx,4), %eax
  jne lps_eq__no
  addq $1, %rcx
  jmp lps_eq__loop⸩

def b2 : Program := ⸨prog|
lps_eq__yes:
  movl $1, %eax
  retq⸩

def b3 : Program := ⸨prog|
lps_eq__no:
  xorl %eax, %eax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3

/-! ## The contract -/

/-- The ghost values of a call: the two lists' addresses and their u32 cells. -/
structure Args where
  pa : BitVec 64
  pb : BitVec 64
  as : List (BitVec 32)
  bs : List (BitVec 32)

/-- The caller-saved registers `lps_eq` does not write (it writes `rax rcx` and the flags only). -/
def Untouched (t s : MachineData) : Prop :=
  s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧
  s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9 ∧ s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11

/-- The contract of `lps_eq` (System V: rdi pa, rsi na, rdx pb, rcx nb; counts as 64-bit values). Both lists are
lent read-only and may overlap. No stack beyond the return cell. -/
def lpsEqC [XHost] : Contract Args where
  pre x _ := (x.pa ↦₃₂ᵣ* x.as) ∗ (x.pb ↦₃₂ᵣ* x.bs)
  args x t := t.regs.rdi.toBitVec = x.pa ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.as.length ∧
    t.regs.rdx.toBitVec = x.pb ∧ t.regs.rcx.toBitVec = BitVec.ofNat 64 x.bs.length ∧
    x.as.length < 2 ^ 60 ∧ x.bs.length < 2 ^ 60
  post x _ _ := (x.pa ↦₃₂ᵣ* x.as) ∗ (x.pb ↦₃₂ᵣ* x.bs)
  res x t s := s.regs.rax.toBitVec = (if x.as = x.bs then 1#64 else 0#64) ∧ Untouched t s
  acc x _ := X86WP.RdOK x.pa (4 * x.as.length) ∧ X86WP.RdOK x.pb (4 * x.bs.length)

/-! ## Lemmas on lists -/

theorem take_succ_eq {as bs : List (BitVec 32)} {i : Nat} (hi : i < as.length) (hib : i < bs.length)
    (ht : as.take i = bs.take i) (he : as.getD i 0#32 = bs.getD i 0#32) :
    as.take (i + 1) = bs.take (i + 1) := by
  rw [List.take_add_one, List.take_add_one, ht]
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hib] at he
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hib]
  simp only [Option.getD_some] at he
  rw [he]

theorem ne_of_getD {as bs : List (BitVec 32)} {i : Nat}
    (he : as.getD i 0#32 ≠ bs.getD i 0#32) : as ≠ bs := by
  intro h; exact he (h ▸ rfl)

theorem eq_of_take {as bs : List (BitVec 32)} {n : Nat} (ha : as.length = n) (hb : bs.length = n)
    (ht : as.take n = bs.take n) : as = bs := by
  rw [← List.take_length (l := as), ← List.take_length (l := bs), ha, hb, ht]

theorem ult_ofNat (j : BitVec 64) {n : Nat} (hn : n < 2 ^ 64) :
    j.ult (BitVec.ofNat 64 n) = decide (j.toNat < n) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-! ## The cut table -/

inductive Cut | entry | loop

variable [XHost]

/-- What holds at the loop head besides the counter. -/
def LoopRegs (x : Args) (t : MachineData) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ Untouched t s ∧
  s.regs.rdi.toBitVec = x.pa ∧ s.regs.rdx.toBitVec = x.pb ∧
  s.regs.rsi.toBitVec = BitVec.ofNat 64 x.as.length ∧ x.bs.length = x.as.length ∧ x.as.length < 2 ^ 60 ∧
  X86WP.RdOK s.regs.rdi.toBitVec (4 * x.as.length) ∧ X86WP.RdOK s.regs.rdx.toBitVec (4 * x.bs.length) ∧
  X86WP.RdOK s.regs.rsp.toBitVec 8

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "lps_eq" | .loop => "lps_eq__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        Untouched t s ∧ lpsEqC.args x s ∧ lpsEqC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .loop => fun s => LoopRegs x t s ∧ s.regs.rcx.toBitVec.toNat ≤ x.as.length ∧
        x.as.take s.regs.rcx.toBitVec.toNat = x.bs.take s.regs.rcx.toBitVec.toNat
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (lpsEqC.pre x t.noMem ∗ R))
    | .loop => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((s.regs.rdi.toBitVec ↦₃₂ᵣ* x.as) ∗ (s.regs.rdx.toBitVec ↦₃₂ᵣ* x.bs)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop => fun s => x.as.length - s.regs.rcx.toBitVec.toNat

/-- A return of `lps_eq`. -/
theorem le_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hun : Untouched t st)
    (hres : st.regs.rax.toBitVec = if x.as = x.bs then 1#64 else 0#64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
      (((x.pa ↦₃₂ᵣ* x.as) ∗ (x.pb ↦₃₂ᵣ* x.bs)) ∗ R)) :
    lpsEqC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres, hun⟩
  apply sysv_ret_mem (by omega)
  simp only [lpsEqC, BitVec.sub_zero]
  refine SepProp.Satisfies.mono ?_ hm
  exact SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)

theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (lpsEqC.Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hun, hdi, hdx, hsi, hlen, h60, hrA, hrB, hrS⟩, hi, ht⟩ := hpre
  have hi1 : (s.regs.rcx.toBitVec + 1#64).toNat = s.regs.rcx.toBitVec.toNat + 1 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  xrun hk
  ·
    rename_i hlt
    rw [hsi, ult_ofNat _ (by omega)] at hlt
    simp only [decide_eq_true_eq] at hlt
    have hltb : s.regs.rcx.toBitVec.toNat < x.bs.length := by omega
    rw [words32RO_splitB _ s.regs.rcx.toBitVec x.as hlt, words32RO_splitB _ s.regs.rcx.toBitVec x.bs hltb]
    xrun hk
    ·
      rename_i heq
      xcut .loop
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hun, hdi, hdx, hsi, hlen, h60, hrA, hrB, hrS⟩, by rw [hi1]; omega,
          by rw [hi1]; exact take_succ_eq hlt hltb ht heq⟩
      · rw [words32RO_splitB _ s.regs.rcx.toBitVec x.as hlt, words32RO_splitB _ s.regs.rcx.toBitVec x.bs hltb]
        exact hm
      · rw [hi1]; omega
    ·
      rename_i hne _
      simp only [beq_eq_false_iff_ne, ne_eq] at hne
      xend
      rw [← words32RO_splitB _ s.regs.rcx.toBitVec x.as hlt, ← words32RO_splitB _ s.regs.rcx.toBitVec x.bs hltb,
        hdi, hdx, hsp] at hm
      refine le_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun ?_ hm
      show (0#64 : BitVec 64) = _
      simp only [ne_of_getD hne, ↓reduceIte]
  ·
    rename_i hge
    rw [hsi, ult_ofNat _ (by omega)] at hge
    simp only [decide_eq_false_iff_not] at hge
    have hn : s.regs.rcx.toBitVec.toNat = x.as.length := by omega
    rw [hn] at ht
    have heq : x.as = x.bs := eq_of_take rfl hlen ht
    xend
    rw [hdi, hdx, hsp] at hm
    refine le_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun ?_ hm
    show (1#64 : BitVec 64) = _
    simp only [heq, ↓reduceIte]

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (lpsEqC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hun, ⟨hdi, hsi, hdx, hcx, ha60, hb60⟩, ⟨hra, hrb⟩, hrS⟩ := hpre
  simp only [lpsEqC] at hmem
  xrun hk
  ·
    rename_i heqn _
    rw [hsi, hcx] at heqn
    have hlen : x.bs.length = x.as.length := by
      have := congrArg BitVec.toNat heqn
      simp only [BitVec.toNat_ofNat] at this; omega
    xcut .loop
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hun, hdi, hdx, hsi, hlen, ha60, hdi ▸ hra, hdx ▸ hrb, hrS⟩,
        Nat.zero_le _, rfl⟩
    · simp only [lpsEqC] at hm
      rw [hdi, hdx]
      exact hm
    · show x.as.length - 0 < 2 ^ 64; omega
  ·
    rename_i hne _
    simp only [beq_eq_false_iff_ne, ne_eq] at hne
    rw [hsi, hcx] at hne
    have hl : x.as ≠ x.bs := fun h => hne (by rw [h])
    xend
    simp only [lpsEqC] at hm
    rw [hsp] at hm
    refine le_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun ?_ hm
    show (0#64 : BitVec 64) = _
    simp only [hl, ↓reduceIte]

/-- **`lps_eq` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem lpsEq_meets_code {k : Nat} (hk : XInfixAt code k) :
    lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq") := by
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
theorem code_eq_text : code = ConLecheX86.Text.Lps.fn.lps_eq := by rfl

/-- **`lps_eq` meets `lpsEqC`**: the code the reader reads from the pinned text, placed
anywhere in any host program, for every input, every caller's frame and return address. -/
theorem lps_eq_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Lps.fn.lps_eq k) :
    lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq") :=
  lpsEq_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.F9.LpsEq
