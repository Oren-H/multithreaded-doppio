import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.Pilot.Words
import ConLecheX86.Pilot.WordArrays
import ConLecheX86.Prove.Nat.Limbs
import ConLecheX86Text.Nat6

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86 ConLecheX86.Limbs

namespace ConLecheX86.Prove.Nat.Cmp

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

def b0 : Program := ⸨prog|
nat_cmp:
  cmpq %rcx, %rsi
  jb nat_cmp__lt
  ja nat_cmp__gt⸩

def b1 : Program := ⸨prog|
nat_cmp__loop:
  testq %rsi, %rsi
  je nat_cmp__eq
  decq %rsi
  movq (%rdi,%rsi,8), %rax
  cmpq (%rdx,%rsi,8), %rax
  jb nat_cmp__lt
  ja nat_cmp__gt
  jmp nat_cmp__loop⸩

def b2 : Program := ⸨prog|
nat_cmp__eq:
  movl $1, %eax
  retq⸩

def b3 : Program := ⸨prog|
nat_cmp__lt:
  xorl %eax, %eax
  retq⸩

def b4 : Program := ⸨prog|
nat_cmp__gt:
  movl $2, %eax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

/-! ## The contract -/

/-- The ghost values of a call: the two arrays' addresses and the words they hold. -/
structure Args where
  pa : BitVec 64
  pb : BitVec 64
  a : List (BitVec 64)
  b : List (BitVec 64)

/-- The contract of `nat_cmp` (System V: rdi a.ptr, rsi a.len, rdx b.ptr, rcx b.len). `a` and `b` are lent
read-only and may overlap; both canonical. The result in `rax`: `ordCode (compare (natOfWords a) (natOfWords b))`. -/
def natCmpC [XHost] : Contract Args where
  pre x _ := (x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b)
  args x t := t.regs.rdi.toBitVec = x.pa ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.a.length ∧
    t.regs.rdx.toBitVec = x.pb ∧ t.regs.rcx.toBitVec = BitVec.ofNat 64 x.b.length ∧
    x.a.length < 2 ^ 53 ∧ x.b.length < 2 ^ 53 ∧ Canonical x.a ∧ Canonical x.b
  post x _ _ := (x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b)
  res x _ s := s.regs.rax.toBitVec.toNat = ordCode (compare (natOfWords x.a) (natOfWords x.b))
  acc x _ := X86WP.RdOK x.pa (8 * x.a.length) ∧ X86WP.RdOK x.pb (8 * x.b.length)

/-! ## The cut table -/

inductive Cut | entry | loop

variable [XHost]

/-- The access facts at the loop head, at the registers that hold the arrays. -/
def Acc (x : Args) (s : MachineData) : Prop :=
  X86WP.RdOK s.regs.rdi.toBitVec (8 * x.a.length) ∧ X86WP.RdOK s.regs.rdx.toBitVec (8 * x.b.length) ∧
  X86WP.RdOK s.regs.rsp.toBitVec 8

/-- What holds at the loop head besides the counter. -/
def LoopRegs (x : Args) (t : MachineData) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rdi.toBitVec = x.pa ∧ s.regs.rdx.toBitVec = x.pb ∧
  x.a.length = x.b.length ∧ x.a.length < 2 ^ 53 ∧
  s.regs.rsi.toBitVec.toNat ≤ x.a.length ∧
  x.a.drop s.regs.rsi.toBitVec.toNat = x.b.drop s.regs.rsi.toBitVec.toNat

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "nat_cmp" | .loop => "nat_cmp__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        natCmpC.args x s ∧ natCmpC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .loop => fun s => LoopRegs x t s ∧ Acc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (natCmpC.pre x t.noMem ∗ R))
    | .loop => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((s.regs.rdi.toBitVec ↦₆₄ᵣ* x.a) ∗ (s.regs.rdx.toBitVec ↦₆₄ᵣ* x.b)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop => fun s => s.regs.rsi.toBitVec.toNat

/-- A return of `nat_cmp`: what the contract's outcome asks, from the result and the memory. -/
theorem cmp_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec.toNat = ordCode (compare (natOfWords x.a) (natOfWords x.b)))
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
      (((x.pa ↦₆₄ᵣ* x.a) ∗ (x.pb ↦₆₄ᵣ* x.b)) ∗ R)) :
    natCmpC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  simp only [natCmpC, BitVec.sub_zero]
  refine SepProp.Satisfies.mono ?_ hm
  exact SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)

omit [XHost] in
theorem ult_true {u v : BitVec 64} (h : u.ult v = true) : u.toNat < v.toNat := by
  simpa [BitVec.ult] using h

omit [XHost] in
theorem ult_false {u v : BitVec 64} (h : u.ult v = false) : ¬u.toNat < v.toNat := by
  simpa [BitVec.ult] using h

theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natCmpC.Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hlen, ha53, hi, hdrop⟩, hacc⟩ := hpre
  obtain ⟨hrA, hrB, hrS⟩ := hacc
  xrun hk
  ·
    rename_i _ hnz
    have hne : s.regs.rsi.toBitVec ≠ 0#64 := by simpa using hnz
    have hpos : 0 < s.regs.rsi.toBitVec.toNat := by
      rcases Nat.eq_zero_or_pos s.regs.rsi.toBitVec.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) hne
      · exact h
    have hj : (s.regs.rsi.toBitVec - 1#64).toNat = s.regs.rsi.toBitVec.toNat - 1 := by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    have hja : (s.regs.rsi.toBitVec - 1#64).toNat < x.a.length := by omega
    have hjb : (s.regs.rsi.toBitVec - 1#64).toNat < x.b.length := by omega
    have hd : x.a.drop ((s.regs.rsi.toBitVec - 1#64).toNat + 1) =
        x.b.drop ((s.regs.rsi.toBitVec - 1#64).toNat + 1) := by
      rw [hj, Nat.sub_add_cancel hpos]; exact hdrop
    rw [ConLecheX86.WordArrays.wordsRO_splitB _ (s.regs.rsi.toBitVec - 1#64) x.a hja,
      ConLecheX86.WordArrays.wordsRO_splitB _ (s.regs.rsi.toBitVec - 1#64) x.b hjb]
    xrun hk
    ·
      rename_i hnlt hngt
      have he : x.a.getD (s.regs.rsi.toBitVec - 1#64).toNat 0#64 =
          x.b.getD (s.regs.rsi.toBitVec - 1#64).toNat 0#64 := by
        have h1 := ult_false hnlt; have h2 := ult_false hngt
        exact BitVec.eq_of_toNat_eq (by omega)
      xcut .loop
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hlen, ha53,
          show (s.regs.rsi.toBitVec - 1#64).toNat ≤ x.a.length by omega,
          drop_eq_of_getD_eq x.a x.b _ hja hjb hd he⟩, hrA, hrB, hrS⟩
      · rw [ConLecheX86.WordArrays.wordsRO_splitB _ (s.regs.rsi.toBitVec - 1#64) x.a hja,
          ConLecheX86.WordArrays.wordsRO_splitB _ (s.regs.rsi.toBitVec - 1#64) x.b hjb]
        exact hm
      · show (s.regs.rsi.toBitVec - 1#64).toNat < s.regs.rsi.toBitVec.toNat
        omega
    ·
      rename_i hlt _
      xend
      rw [← ConLecheX86.WordArrays.wordsRO_splitB _ _ x.a hja,
        ← ConLecheX86.WordArrays.wordsRO_splitB _ _ x.b hjb, hdi, hdx, hsp] at hm
      refine cmp_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
      show (0#64 : BitVec 64).toNat = _
      rw [ordCode_lt (natOfWords_lt_of_top x.a x.b _ hja hjb hd (ult_true hlt))]; rfl
    ·
      rename_i _ hgt
      xend
      rw [← ConLecheX86.WordArrays.wordsRO_splitB _ _ x.a hja,
        ← ConLecheX86.WordArrays.wordsRO_splitB _ _ x.b hjb, hdi, hdx, hsp] at hm
      refine cmp_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
      show (2#64 : BitVec 64).toNat = _
      rw [ordCode_gt (natOfWords_lt_of_top x.b x.a _ hjb hja hd.symm (ult_true hgt))]; rfl
  ·
    rename_i _ hz
    rw [hz] at hdrop
    have hab : x.a = x.b := by simpa using hdrop
    xend
    rw [hdi, hdx, hsp] at hm
    refine cmp_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    show (1#64 : BitVec 64).toNat = _
    rw [ordCode_eq (congrArg natOfWords hab)]; rfl

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (natCmpC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hsi, hdx, hcx, ha53, hb53, hca, hcb⟩, ⟨hra, hrb⟩, hrS⟩ := hpre
  have hrA : X86WP.RdOK s.regs.rdi.toBitVec (8 * x.a.length) := hdi ▸ hra
  have hrB : X86WP.RdOK s.regs.rdx.toBitVec (8 * x.b.length) := hdx ▸ hrb
  simp only [natCmpC] at hmem
  have hsn : s.regs.rsi.toBitVec.toNat = x.a.length := by rw [hsi, BitVec.toNat_ofNat]; omega
  have hcn : s.regs.rcx.toBitVec.toNat = x.b.length := by rw [hcx, BitVec.toNat_ofNat]; omega
  xrun hk
  ·
    rename_i hnlt hngt
    have h1 := ult_false hnlt; have h2 := ult_false hngt
    xcut .loop
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, by omega, ha53,
        show s.regs.rsi.toBitVec.toNat ≤ x.a.length by omega, ?_⟩, hrA, hrB, hrS⟩
      show x.a.drop s.regs.rsi.toBitVec.toNat = x.b.drop s.regs.rsi.toBitVec.toNat
      rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]
    · simp only [natCmpC] at hm
      rw [hdi, hdx]
      exact hm
    · show s.regs.rsi.toBitVec.toNat < 2 ^ 64
      omega
  ·
    rename_i hlt _
    have h1 := ult_true hlt
    xend
    simp only [natCmpC] at hm
    rw [hsp] at hm
    refine cmp_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    show (0#64 : BitVec 64).toNat = _
    rw [ordCode_lt (natOfWords_lt_of_length_lt x.a x.b hcb (by omega))]; rfl
  ·
    rename_i _ hgt
    have h1 := ult_true hgt
    xend
    simp only [natCmpC] at hm
    rw [hsp] at hm
    refine cmp_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    show (2#64 : BitVec 64).toNat = _
    rw [ordCode_gt (natOfWords_lt_of_length_lt x.b x.a hca (by omega))]; rfl

/-- **`nat_cmp` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem natCmp_meets_code {k : Nat} (hk : XInfixAt code k) :
    natCmpC.Meets 0 (Kraken.Labels.label! "nat_cmp") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .loop => r_loop hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

end ConLecheX86.Prove.Nat.Cmp
