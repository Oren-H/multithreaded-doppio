import ConLecheX86.Prove.F1.ValBase
import ConLecheX86Text.F1Ind

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche.Frontend

namespace ConLecheX86.Prove.F1.PvNamesEq

open ConLecheX86.Prove.F1

def b0 : Program := ⸨prog|
pv_names_eq:
  xorl %eax, %eax
  cmpq %rcx, %rsi
  jnz pv_names_eq__ret
  xorl %r8d, %r8d⸩

def b1 : Program := ⸨prog|
pv_names_eq__loop:
  cmpq %rsi, %r8
  jae pv_names_eq__yes
  movq (%rdi, %r8, 8), %r9
  cmpq 80(%rdx), %r9
  jnz pv_names_eq__ret
  addq $160, %rdx
  addq $1, %r8
  jmp pv_names_eq__loop⸩

def b2 : Program := ⸨prog|
pv_names_eq__yes:
  movl $1, %eax⸩

def b3 : Program := ⸨prog|
pv_names_eq__ret:
  ret⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3

theorem code_eq_text : code = ConLecheX86.Text.F1Ind.fn.pv_names_eq := by rfl

/-- The ghost values of a call: LISTBUF (base, words) and the list's word offset and length; INDBUF (base, words),
the word offset of the first TYPE block and the number of types. -/
structure Args where
  lb : BitVec 64
  LW : List (BitVec 64)
  ol : Nat
  m : Nat
  ib : BitVec 64
  IW : List (BitVec 64)
  o : Nat
  n : Nat

/-- The list is the type names: same length, word by word (`IT_NAME` = word 10 of a TYPE block). -/
def NamesEq (x : Args) : Prop :=
  x.m = x.n ∧ ∀ j, j < x.n → x.LW.getD (x.ol + j) 0#64 = x.IW.getD (x.o + 20 * j + 10) 0#64

/-- What the caller gives: `rdi` the list, `rsi` its length, `rdx` the first TYPE block, `rcx` their number. -/
def ArgsOK (x : Args) (s : MachineData) : Prop :=
  s.regs.rdi.toBitVec = x.lb + BitVec.ofNat 64 (8 * x.ol) ∧ s.regs.rsi.toBitVec = BitVec.ofNat 64 x.m ∧
  s.regs.rdx.toBitVec = x.ib + BitVec.ofNat 64 (8 * x.o) ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 x.n ∧
  x.ol + x.m ≤ x.LW.length ∧ x.o + 20 * x.n ≤ x.IW.length ∧
  8 * x.LW.length < 2 ^ 64 ∧ 8 * x.IW.length < 2 ^ 64

variable [XHost]

def pvNamesEqC : Contract Args where
  pre x _ := (x.lb ↦₆₄* x.LW) ∗ (x.ib ↦₆₄* x.IW)
  args x t := ArgsOK x t
  acc x _ := X86WP.RdOK x.lb (8 * x.LW.length) ∧ X86WP.RdOK x.ib (8 * x.IW.length)
  post x _ _ := (x.lb ↦₆₄* x.LW) ∗ (x.ib ↦₆₄* x.IW)
  res x _ s := (s.regs.rax.toBitVec = 1#64 ∧ NamesEq x) ∨ (s.regs.rax.toBitVec = 0#64 ∧ ¬NamesEq x)

inductive Cut | entry | loop

/-- At the loop head: `i` names compared and equal, `rax = 0`, the lengths equal. -/
def LoopRegs (x : Args) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rax.toBitVec = 0#64 ∧
  x.ol + x.m ≤ x.LW.length ∧ x.o + 20 * x.n ≤ x.IW.length ∧
  8 * x.LW.length < 2 ^ 64 ∧ 8 * x.IW.length < 2 ^ 64 ∧ x.m = x.n ∧
  s.regs.rdi.toBitVec = x.lb + BitVec.ofNat 64 (8 * x.ol) ∧ s.regs.rsi.toBitVec = BitVec.ofNat 64 x.m ∧
  X86WP.RdOK s.regs.rsp.toBitVec 8 ∧ X86WP.RdOK s.regs.rdi.toBitVec (8 * x.m) ∧
  ∃ i, i ≤ x.n ∧ s.regs.r8.toBitVec = BitVec.ofNat 64 i ∧
    s.regs.rdx.toBitVec = x.ib + BitVec.ofNat 64 (8 * (x.o + 20 * i)) ∧
    X86WP.RdOK s.regs.rdx.toBitVec (8 * (x.IW.length - (x.o + 20 * i))) ∧
    ∀ j, j < i → x.LW.getD (x.ol + j) 0#64 = x.IW.getD (x.o + 20 * j + 10) 0#64

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pv_names_eq" | .loop => "pv_names_eq__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        pvNamesEqC.args x s ∧ pvNamesEqC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .loop => fun s => LoopRegs x t s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (pvNamesEqC.pre x t.noMem ∗ R))
    | .loop => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((x.lb ↦₆₄* x.LW) ∗ (x.ib ↦₆₄* x.IW)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64 + 1
    | .loop => fun s => s.regs.rsi.toBitVec.toNat - s.regs.r8.toBitVec.toNat

omit [XHost] in
theorem ult_true {u v : BitVec 64} (h : u.ult v = true) : u.toNat < v.toNat := by
  simpa [BitVec.ult] using h

omit [XHost] in
theorem ult_false {u v : BitVec 64} (h : u.ult v = false) : ¬u.toNat < v.toNat := by
  simpa [BitVec.ult] using h

omit [XHost] in
theorem ofNat_inj_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have := congrArg BitVec.toNat h
  rwa [ofNat_toNat_lt ha, ofNat_toNat_lt hb] at this

/-- A return of `pv_names_eq`: what the contract's outcome asks, from the result and the memory. -/
theorem ne_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : (st.regs.rax.toBitVec = 1#64 ∧ NamesEq x) ∨ (st.regs.rax.toBitVec = 0#64 ∧ ¬NamesEq x))
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((x.lb ↦₆₄* x.LW) ∗ (x.ib ↦₆₄* x.IW)) ∗ R)) :
    pvNamesEqC.Outcome 0 x R ra t ⟨st, ra⟩ :=
  Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, sysv_ret_mem (by omega) (ret_mem0 hm)⟩, hkept, hres⟩

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (pvNamesEqC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hsi, hdx, hcx, hll, hil, hl64, hi64⟩, ⟨hal, hai⟩, hrs⟩ := hpre
  xrun hk
  ·
    have heq : s.regs.rsi.toBitVec = s.regs.rcx.toBitVec := by assumption
    rw [hsi, hcx] at heq
    have hmn : x.m = x.n := ofNat_inj_lt (by omega) (by omega) heq
    xcut .loop
    · refine ⟨hsp, hsaved, hdf, hkept, rfl, hll, hil, hl64, hi64, hmn, hdi, hsi, hrs, ?_, 0, Nat.zero_le _, rfl,
        by simpa using hdx, ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      · show X86WP.RdOK s.regs.rdi.toBitVec (8 * x.m)
        rw [hdi]
        exact hal.within (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega)
      · show X86WP.RdOK s.regs.rdx.toBitVec (8 * (x.IW.length - (x.o + 20 * 0)))
        rw [hdx]
        exact hai.within (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega)
    · simpa [pvNamesEqC] using hm
    · show s.regs.rsi.toBitVec.toNat - (0#64 : BitVec 64).toNat < 2 ^ 64 + 1
      have := s.regs.rsi.toBitVec.isLt
      omega
  ·
    have hne : (s.regs.rsi.toBitVec == s.regs.rcx.toBitVec) = false := by assumption
    xend
    refine ne_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      (Or.inr ⟨rfl, ?_⟩) (by rw [← hsp]; simpa [pvNamesEqC] using hm)
    rintro ⟨hmn, -⟩
    rw [hsi, hcx, hmn] at hne
    simp at hne

theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (pvNamesEqC.Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hax, hll, hil, hl64, hi64, hmn, hdi, hsi, hrs, hrdl, i, hi, h8, hdx, hrdi,
    hdone⟩ := hpre
  have hm64 : x.m < 2 ^ 64 := by omega
  have hi64' : i < 2 ^ 64 := by omega
  xrun hk
  ·
    have hlt' : s.regs.r8.toBitVec.ult s.regs.rsi.toBitVec = true := by assumption
    have hlt : i < x.n := by
      have := ult_true hlt'
      rw [h8, hsi, ofNat_toNat_lt hi64', ofNat_toNat_lt hm64] at this
      omega
    have hacc1 : X86WP.RdOK (s.regs.rdi.toBitVec + s.regs.r8.toBitVec * 8#64) 8 :=
      hrdl.word (by rw [h8, ofNat_toNat_lt hi64']; omega)
    have r0 := rd_word (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (x.lb ↦₆₄* x.LW ∗ x.ib ↦₆₄* x.IW) ∗ R)
      (a := x.lb) (ws := x.LW) (by xent) (x.ol + i) (by omega) (addr := s.regs.rdi.toBitVec + s.regs.r8.toBitVec * 8#64)
      (by rw [hdi, h8, ConLecheX86.WordArrays.ofNat_mul8, addr_add,
        show 8 * x.ol + 8 * i = 8 * (x.ol + i) by omega])
    have r1 := rd_word (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (x.lb ↦₆₄* x.LW ∗ x.ib ↦₆₄* x.IW) ∗ R)
      (a := x.ib) (ws := x.IW) (by xent) (x.o + 20 * i + 10) (by omega) (addr := s.regs.rdx.toBitVec + 80#64)
      (by rw [hdx, show (80#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl, addr_add,
        show 8 * (x.o + 20 * i) + 80 = 8 * (x.o + 20 * i + 10) by omega])
    have hr8 : s.regs.r8.toBitVec + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [h8, BitVec.ofNat_add]
    xrun hk
    ·
      have heqw : x.LW.getD (x.ol + i) 0#64 = x.IW.getD (x.o + 20 * i + 10) 0#64 := by assumption
      xcut .loop
      · refine ⟨hsp, hsaved, hdf, hkept, hax, hll, hil, hl64, hi64, hmn, hdi, hsi, hrs, hrdl, i + 1, hlt, hr8,
          ?_, ?_, ?_⟩
        · show s.regs.rdx.toBitVec + 160#64 = _
          rw [hdx, show (160#64 : BitVec 64) = BitVec.ofNat 64 160 from rfl, addr_add,
            show 8 * (x.o + 20 * i) + 160 = 8 * (x.o + 20 * (i + 1)) by omega]
        · exact hrdi.within (by
            rw [X86WP.bv_add_sub_cancel_left, show (160#64 : BitVec 64).toNat = 160 from rfl]; omega)
        · intro j hj
          rcases Nat.lt_or_ge j i with h | h
          · exact hdone j h
          · have e : j = i := by omega
            subst e; exact heqw
      · exact hm
      · show s.regs.rsi.toBitVec.toNat - (s.regs.r8.toBitVec + 1#64).toNat <
          s.regs.rsi.toBitVec.toNat - s.regs.r8.toBitVec.toNat
        rw [hr8, h8, hsi, ofNat_toNat_lt hm64, ofNat_toNat_lt hi64', ofNat_toNat_lt (show i + 1 < 2 ^ 64 by omega)]
        omega
    ·
      have hne : (x.LW.getD (x.ol + i) 0#64 == x.IW.getD (x.o + 20 * i + 10) 0#64) = false := by assumption
      xend
      refine ne_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (Or.inr ⟨hax, ?_⟩)
        (by rw [← hsp]; exact hm)
      rintro ⟨-, hall⟩
      rw [hall i hlt] at hne
      simp at hne
  ·
    have hge' : s.regs.r8.toBitVec.ult s.regs.rsi.toBitVec = false := by assumption
    have hin : i = x.n := by
      have := ult_false hge'
      rw [h8, hsi, ofNat_toNat_lt hi64', ofNat_toNat_lt hm64] at this
      omega
    xend
    refine ne_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      (Or.inl ⟨rfl, hmn, fun j hj => hdone j (by omega)⟩) (by rw [← hsp]; exact hm)

/-- **`pv_names_eq` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem pvNamesEq_meets_code {k : Nat} (hk : XInfixAt code k) :
    pvNamesEqC.Meets 0 (Kraken.Labels.label! "pv_names_eq") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .loop => r_loop hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

/-- **`pv_names_eq`, the pinned text**, placed anywhere in any host program. -/
theorem pv_names_eq_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F1Ind.fn.pv_names_eq k) :
    pvNamesEqC.Meets 0 (Kraken.Labels.label! "pv_names_eq") :=
  pvNamesEq_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.F1.PvNamesEq
