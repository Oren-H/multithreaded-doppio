import ConLecheX86.Prove.F9.BlkMember
import ConLecheX86.Prove.F9.PinRec

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.F9.BasisHitAt

open ConLecheX86.Prove.F9.BlkMember

/-! ## The code -/

def b0 : Program := ⸨prog|
basis_hit_at:
  movq (%rdi), %rax
  movzwl %ax, %r10d
  movq %rax, %rcx
  shrq $16, %rcx
  movzwl %cx, %ecx
  addq %rcx, %r10
  shrq $32, %rax
  movzwl %ax, %eax
  addq %r10, %rax
  cmpq %rdx, %rax
  jne basis_hit_at__no
  leaq 8(%rdi), %r8
  movq %rsi, %r9
  xorl %r11d, %r11d⸩

def b1 : Program := ⸨prog|
basis_hit_at__m:
  cmpq %rdx, %r11
  je basis_hit_at__yes
  movl 8(%r8), %eax
  cmpl 4(%r9), %eax
  jne basis_hit_at__no
  cmpq %r10, %r11
  jb basis_hit_at__m32
  movl 20(%r8), %eax
  shlq $4, %rax
  addq %rax, %r8⸩

def b2 : Program := ⸨prog|
basis_hit_at__m32:
  addq $32, %r8
  addq $128, %r9
  addq $1, %r11
  jmp basis_hit_at__m⸩

def b3 : Program := ⸨prog|
basis_hit_at__yes:
  movl $1, %eax
  retq⸩

def b4 : Program := ⸨prog|
basis_hit_at__no:
  xorl %eax, %eax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

/-- The function of `basis_names_ok.s` before `basis_hit_at` (`basis_names_ok`): 123 directives. -/
def front : Program := ConLecheX86.Text.F9A2.fn.basis_names_ok.take 123

/-- The function after it (`basis_reserved`). -/
def back : Program := ConLecheX86.Text.F9A2.fn.basis_names_ok.drop 160

/-- **The hand-written blocks are inside the reader's reading of `basis_names_ok.s`**, between `basis_names_ok` and `basis_reserved`. -/
theorem code_in_text : ConLecheX86.Text.F9A2.fn.basis_names_ok = front ++ (code ++ back) := by
  have h : (ConLecheX86.Text.F9A2.fn.basis_names_ok.drop 123).take 37 = code := by rfl
  rw [front, back, ← h, show 160 = 123 + 37 from rfl, ← List.drop_drop, List.take_append_drop,
    List.take_append_drop]

/-! ## The machine function -/

/-- The header's member count `nT + nC + nR` (its three low 16-bit fields). -/
def nTot (bw : List (BitVec 64)) (o : Nat) : Nat := nTC bw o + (bw.getD o 0#64).toNat / 2 ^ 32 % 2 ^ 16

/-- The name handle of member `i`: the low half of its word 1. -/
def nameW (bw : List (BitVec 64)) (o i : Nat) : Nat := (bw.getD (memW bw o i + 1) 0#64).toNat % 2 ^ 32

/-- The name slot of pinned record `i` from slot `b` (records are 32 slots): slot `b + 32 i + 1`. -/
def pinName (hs : List (BitVec 32)) (b i : Nat) : Nat := (hs.getD (b + 32 * i + 1) 0#32).toNat

/-- **What `basis_hit_at` answers**: the block has `c` members, and member `i`'s name handle is record `i`'s name
slot for every `i < c`. -/
def hitM (bw : List (BitVec 64)) (o : Nat) (hs : List (BitVec 32)) (b c : Nat) : Bool :=
  nTot bw o == c && (List.range c).all fun i => nameW bw o i == pinName hs b i

theorem hitM_true {bw : List (BitVec 64)} {o : Nat} {hs : List (BitVec 32)} {b c : Nat} :
    hitM bw o hs b c = true ↔ nTot bw o = c ∧ ∀ i, i < c → nameW bw o i = pinName hs b i := by
  simp [hitM, List.all_eq_true, List.mem_range]

/-! ## The contract -/

structure Args where
  bb : BitVec 64
  bw : List (BitVec 64)
  o : Nat
  S : BitVec 64
  hs : List (BitVec 32)
  b : Nat
  c : Nat

/-- The caller-saved registers `basis_hit_at` does not write (it writes `rax rcx r8-r11` and the flags only). -/
def Untouched (t s : MachineData) : Prop :=
  s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx

/-- **The contract of `basis_hit_at`** (System V: rdi = `H`, rsi = `P` = `S + 8192 + 4 b`, rdx = `c`). BLOCK and
the H area are held and given back unchanged; every member the walk reads before `c` is inside BLOCK, every name
slot of the `c` records inside H; no stack beyond the return cell. -/
def hitC [XHost] : Contract Args where
  pre x _ := (x.bb ↦₆₄* x.bw) ∗ ((x.S + 8192#64) ↦₃₂* x.hs)
  args x t := t.regs.rdi.toBitVec = x.bb + BitVec.ofNat 64 (8 * x.o) ∧
    t.regs.rsi.toBitVec = x.S + BitVec.ofNat 64 (8192 + 4 * x.b) ∧ t.regs.rdx.toBitVec = BitVec.ofNat 64 x.c ∧
    x.o < x.bw.length ∧ (∀ i, i < x.c → memW x.bw x.o i + 4 ≤ x.bw.length) ∧ x.bw.length < 2 ^ 60 ∧
    (∀ i, i < x.c → x.b + 32 * i + 2 ≤ x.hs.length) ∧ x.hs.length < 2 ^ 60 ∧ x.c < 2 ^ 32
  post x _ _ := (x.bb ↦₆₄* x.bw) ∗ ((x.S + 8192#64) ↦₃₂* x.hs)
  res x t s := s.regs.rax.toBitVec = (if hitM x.bw x.o x.hs x.b x.c then 1#64 else 0#64) ∧ Untouched t s
  acc x _ := X86WP.RdOK x.bb (8 * x.bw.length) ∧ X86WP.RdOK (x.S + 8192#64) (4 * x.hs.length)

/-! ## Loads -/

/-- A 32-bit load of the low half of word `j` of a word list. -/
theorem rd_lo {Q F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {j : Nat} (h : Q ⊢ (a ↦₆₄* ws) ∗ F)
    (hea : ea = a + BitVec.ofNat 64 (8 * j)) (hj : j < ws.length) :
    X86WP.MemRd (SepProp.Satisfies Q) ea .W32 ((ws.getD j 0#64).setWidth 32) := by
  have := MemRd.of_words64_word (w := .W32) (o := 0) h (by decide) hj
  simp only [BitVec.add_zero, Nat.mul_zero, BitVec.ushiftRight_zero] at this
  rw [hea]
  exact this

/-- A load of cell `j` of a list of 32-bit cells. -/
theorem rd_slot {Q F : SepProp} {a ea : BitVec 64} {vs : List (BitVec 32)} {j : Nat} (h : Q ⊢ (a ↦₃₂* vs) ∗ F)
    (hea : ea = a + BitVec.ofNat 64 (4 * j)) (hj : j < vs.length) :
    X86WP.MemRd (SepProp.Satisfies Q) ea .W32 (vs.getD j 0#32) := by
  rw [WordList.words32_cell a vs _ hj, SepProp.sepConj_assoc] at h
  rw [hea]
  exact MemRd.of_pts32 h

/-- The header's three low 16-bit fields, as the entry block leaves their sum. -/
theorem tot_fields (w : BitVec 64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (w >>> 16))) +
        BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 w)) +
      BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (w >>> 32))) =
    BitVec.ofNat 64 (w.toNat % 2 ^ 16 + w.toNat / 2 ^ 16 % 2 ^ 16 + w.toNat / 2 ^ 32 % 2 ^ 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.reducePow]
  have hu : w.toNat % 65536 < 65536 := Nat.mod_lt _ (by decide)
  have hv : w.toNat / 65536 % 65536 < 65536 := Nat.mod_lt _ (by decide)
  have hz : w.toNat / 4294967296 % 65536 < 65536 := Nat.mod_lt _ (by decide)
  generalize w.toNat % 65536 = u at hu ⊢
  generalize w.toNat / 65536 % 65536 = v at hv ⊢
  generalize w.toNat / 4294967296 % 65536 = z at hz ⊢
  omega

theorem nTot_eq (bw : List (BitVec 64)) (o : Nat) :
    nTot bw o = (bw.getD o 0#64).toNat % 2 ^ 16 + (bw.getD o 0#64).toNat / 2 ^ 16 % 2 ^ 16 +
      (bw.getD o 0#64).toNat / 2 ^ 32 % 2 ^ 16 := rfl

theorem nTot_lt (bw : List (BitVec 64)) (o : Nat) : nTot bw o < 2 ^ 18 := by
  rw [nTot_eq]; omega

theorem hitM_of_ne {bw : List (BitVec 64)} {o : Nat} {hs : List (BitVec 32)} {b c : Nat} (h : nTot bw o ≠ c) :
    hitM bw o hs b c = false := by
  cases hh : hitM bw o hs b c
  · rfl
  · exact absurd (hitM_true.mp hh).1 h

theorem hitM_of_name {bw : List (BitVec 64)} {o : Nat} {hs : List (BitVec 32)} {b c i : Nat} (hi : i < c)
    (h : nameW bw o i ≠ pinName hs b i) : hitM bw o hs b c = false := by
  cases hh : hitM bw o hs b c
  · rfl
  · exact absurd ((hitM_true.mp hh).2 i hi) h

theorem addr_lo (a : BitVec 64) (m : Nat) :
    a + BitVec.ofNat 64 (8 * m) + 8#64 = a + BitVec.ofNat 64 (8 * (m + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem addr_slot (S : BitVec 64) (b i : Nat) :
    S + BitVec.ofNat 64 (8192 + 4 * (b + 32 * i)) + 4#64 =
      S + 8192#64 + BitVec.ofNat 64 (4 * (b + 32 * i + 1)) := by
  rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem addr_rec (S : BitVec 64) (b i : Nat) :
    S + BitVec.ofNat 64 (8192 + 4 * (b + 32 * i)) = S + 8192#64 + BitVec.ofNat 64 (4 * (b + 32 * i)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem name_eq {bw : List (BitVec 64)} {o : Nat} {hs : List (BitVec 32)} {b i : Nat} :
    BitVec.setWidth 32 (bw.getD (memW bw o i + 1) 0#64) = hs.getD (b + 32 * i + 1) 0#32 ↔
      nameW bw o i = pinName hs b i := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_setWidth] at this
    exact this
  · intro e
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth]
    exact e

theorem ext_names {bw : List (BitVec 64)} {o : Nat} {hs : List (BitVec 32)} {b i : Nat}
    (hpre : ∀ j, j < i → nameW bw o j = pinName hs b j) (he : nameW bw o i = pinName hs b i) :
    ∀ j, j < i + 1 → nameW bw o j = pinName hs b j := by
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
  · exact hpre j hj
  · subst hj; exact he

theorem addr_next (S : BitVec 64) (b i : Nat) :
    S + BitVec.ofNat 64 (8192 + 4 * (b + 32 * i)) + 128#64 =
      S + BitVec.ofNat 64 (8192 + 4 * (b + 32 * (i + 1))) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-! ## The cut table -/

inductive Cut | entry | loop

variable [XHost]

/-- What holds at the loop head besides the counter and the two cursors. -/
def LoopRegs (x : Args) (t : MachineData) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ Untouched t s ∧
  s.regs.rdx.toBitVec = BitVec.ofNat 64 x.c ∧ s.regs.r10.toBitVec = BitVec.ofNat 64 (nTC x.bw x.o) ∧
  nTot x.bw x.o = x.c ∧
  (∀ i, i < x.c → memW x.bw x.o i + 4 ≤ x.bw.length) ∧ x.bw.length < 2 ^ 60 ∧
  (∀ i, i < x.c → x.b + 32 * i + 2 ≤ x.hs.length) ∧ x.hs.length < 2 ^ 60 ∧ x.c < 2 ^ 32 ∧
  X86WP.RdOK x.bb (8 * x.bw.length) ∧ X86WP.RdOK (x.S + 8192#64) (4 * x.hs.length) ∧
  X86WP.RdOK s.regs.rsp.toBitVec 8

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "basis_hit_at" | .loop => "basis_hit_at__m"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        Untouched t s ∧ hitC.args x s ∧ hitC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .loop => fun s => LoopRegs x t s ∧ s.regs.r11.toBitVec.toNat ≤ x.c ∧
        s.regs.r8.toBitVec = x.bb + BitVec.ofNat 64 (8 * memW x.bw x.o s.regs.r11.toBitVec.toNat) ∧
        s.regs.r9.toBitVec = x.S + BitVec.ofNat 64 (8192 + 4 * (x.b + 32 * s.regs.r11.toBitVec.toNat)) ∧
        ∀ j, j < s.regs.r11.toBitVec.toNat → nameW x.bw x.o j = pinName x.hs x.b j
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (hitC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop => fun s => x.c - s.regs.r11.toBitVec.toNat

/-- A return of `basis_hit_at`. -/
theorem hit_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hun : Untouched t st)
    (hres : st.regs.rax.toBitVec = if hitM x.bw x.o x.hs x.b x.c then 1#64 else 0#64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (hitC.pre x t.noMem ∗ R)) :
    hitC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres, hun⟩
  apply sysv_ret_mem (by omega)
  simp only [hitC, BitVec.sub_zero] at hm ⊢
  have hm' : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
      (((x.bb ↦₆₄* x.bw) ∗ ((x.S + 8192#64) ↦₃₂* x.hs)) ∗ R) := by
    rw [memRegion_zero, emp_sepConj]; exact hm
  refine SepProp.Satisfies.mono ?_ hm'
  exact SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)

theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (hitC.Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hun, hdx, h10, htot, hin, h60, hinH, hH60, hc32, haccB, haccH, hrS⟩,
    hi, h8, h9, hpre⟩ := hpre
  simp only [hitC] at hmem
  xrun hk
  ·
    rename_i hne
    simp only [beq_eq_false_iff_ne, ne_eq] at hne
    rw [hdx] at hne
    have hne' := ne_ofNat (by omega) hne
    have hlt : s.regs.r11.toBitVec.toNat < x.c := by omega
    have hb := hin _ hlt
    have hbH := hinH _ hlt
    have rN : X86WP.MemRd (SepProp.Satisfies (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ hitC.pre x t.noMem ∗ R))
        (s.regs.r8.toBitVec + 8#64) .W32
        ((x.bw.getD (memW x.bw x.o s.regs.r11.toBitVec.toNat + 1) 0#64).setWidth 32) :=
      rd_lo (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((x.S + 8192#64) ↦₃₂* x.hs) ∗ R))
        (by simp only [hitC]; xent) (by rw [h8, addr_lo]) (by omega)
    have rP : X86WP.MemRd (SepProp.Satisfies (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ hitC.pre x t.noMem ∗ R))
        (s.regs.r9.toBitVec + 4#64) .W32 (x.hs.getD (x.b + 32 * s.regs.r11.toBitVec.toNat + 1) 0#32) :=
      rd_slot (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((x.bb ↦₆₄* x.bw) ∗ R))
        (by simp only [hitC]; xent) (by rw [h9, addr_slot]) (by omega)
    have rR : X86WP.MemRd (SepProp.Satisfies (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ hitC.pre x t.noMem ∗ R))
        (s.regs.r8.toBitVec + 20#64) .W32
        ((x.bw.getD (memW x.bw x.o s.regs.r11.toBitVec.toNat + 2) 0#64 >>> 32).setWidth 32) :=
      rd_hi (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((x.S + 8192#64) ↦₃₂* x.hs) ∗ R))
        (by simp only [hitC]; xent) (by rw [h8, addr_hi]) (by omega)
    have a8 : X86WP.RdOK s.regs.r8.toBitVec 32 := by
      rw [h8]; exact haccB.sub _ _ (by omega)
    have a9 : X86WP.RdOK s.regs.r9.toBitVec 8 := by
      rw [h9, addr_rec]; exact haccH.sub _ _ (by omega)
    have hi1 : (s.regs.r11.toBitVec + 1#64).toNat = s.regs.r11.toBitVec.toNat + 1 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    xrun hk
    ·
      rename_i hne2 _
      simp only [beq_eq_false_iff_ne, ne_eq] at hne2
      have hn : nameW x.bw x.o s.regs.r11.toBitVec.toNat ≠ pinName x.hs x.b s.regs.r11.toBitVec.toNat :=
        fun e => hne2 (name_eq.mpr e)
      xend
      rw [hsp] at hm
      refine hit_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun ?_ hm
      show (0#64 : BitVec 64) = _
      rw [hitM_of_name hlt hn]; rfl
    ·
      rename_i heq2 hlt2
      xcut .loop
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hun, hdx, h10, htot, hin, h60, hinH, hH60, hc32, haccB, haccH, hrS⟩,
          ?_, ?_, ?_, ?_⟩
        · show (s.regs.r11.toBitVec + 1#64).toNat ≤ x.c; omega
        · rw [h10, ult_ofNat _ (by have := nTC_lt x.bw x.o; omega)] at hlt2
          simp only [decide_eq_true_eq] at hlt2
          show s.regs.r8.toBitVec + 32#64 =
            x.bb + BitVec.ofNat 64 (8 * memW x.bw x.o (s.regs.r11.toBitVec + 1#64).toNat)
          rw [hi1, h8, BitVec.add_assoc]
          congr 1
          have hnot : ¬ nTC x.bw x.o ≤ s.regs.r11.toBitVec.toNat := by omega
          simp only [memW, hnot, ↓reduceIte]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        · show s.regs.r9.toBitVec + 128#64 =
            x.S + BitVec.ofNat 64 (8192 + 4 * (x.b + 32 * (s.regs.r11.toBitVec + 1#64).toNat))
          rw [hi1, h9, addr_next]
        · show ∀ j, j < (s.regs.r11.toBitVec + 1#64).toNat → nameW x.bw x.o j = pinName x.hs x.b j
          rw [hi1]; exact ext_names hpre (name_eq.mp heq2)
      · exact hm
      · show x.c - (s.regs.r11.toBitVec + 1#64).toNat < x.c - s.regs.r11.toBitVec.toNat; omega
    ·
      rename_i heq2 hge2 _ _
      xcut .loop
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hun, hdx, h10, htot, hin, h60, hinH, hH60, hc32, haccB, haccH, hrS⟩,
          ?_, ?_, ?_, ?_⟩
        · show (s.regs.r11.toBitVec + 1#64).toNat ≤ x.c; omega
        · rw [h10, ult_ofNat _ (by have := nTC_lt x.bw x.o; omega)] at hge2
          simp only [decide_eq_false_iff_not, Nat.not_lt] at hge2
          show BitVec.setWidth 64
              (BitVec.setWidth 32 (x.bw.getD (memW x.bw x.o s.regs.r11.toBitVec.toNat + 2) 0#64 >>> 32)) <<< 4 +
              s.regs.r8.toBitVec + 32#64 =
            x.bb + BitVec.ofNat 64 (8 * memW x.bw x.o (s.regs.r11.toBitVec + 1#64).toNat)
          rw [hi1, h8]
          simp only [memW, hge2, ↓reduceIte]
          generalize x.bw.getD (memW x.bw x.o s.regs.r11.toBitVec.toNat + 2) 0#64 = w
          generalize memW x.bw x.o s.regs.r11.toBitVec.toNat = mi
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
            BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.reducePow]
          have := w.isLt
          omega
        · show s.regs.r9.toBitVec + 128#64 =
            x.S + BitVec.ofNat 64 (8192 + 4 * (x.b + 32 * (s.regs.r11.toBitVec + 1#64).toNat))
          rw [hi1, h9, addr_next]
        · show ∀ j, j < (s.regs.r11.toBitVec + 1#64).toNat → nameW x.bw x.o j = pinName x.hs x.b j
          rw [hi1]; exact ext_names hpre (name_eq.mp heq2)
      · exact hm
      · show x.c - (s.regs.r11.toBitVec + 1#64).toNat < x.c - s.regs.r11.toBitVec.toNat; omega
  ·
    rename_i heq
    rw [hdx] at heq
    have he := eq_ofNat (by omega) heq
    have hhit : hitM x.bw x.o x.hs x.b x.c = true :=
      hitM_true.mpr ⟨htot, fun j hj => hpre j (by omega)⟩
    xend
    rw [hsp] at hm
    refine hit_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun ?_ hm
    show (1#64 : BitVec 64) = _
    rw [hhit]; rfl

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (hitC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hun, ⟨hdi, hsi, hdx, ho, hin, h60, hinH, hH60, hc32⟩, ⟨haccB, haccH⟩, hrS⟩ := hpre
  simp only [hitC] at hmem
  have hrd : X86WP.MemRd (SepProp.Satisfies (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ hitC.pre x t.noMem ∗ R))
      s.regs.rdi.toBitVec .W64 (x.bw.getD x.o 0#64) :=
    rd_word (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((x.S + 8192#64) ↦₃₂* x.hs) ∗ R))
      (by simp only [hitC]; xent) hdi ho
  have hra : X86WP.RdOK s.regs.rdi.toBitVec 8 := by
    rw [hdi]; exact haccB.sub _ _ (by omega)
  xrun hk
  ·
    rename_i heq _
    rw [tot_fields, hdx] at heq
    have he := eq_ofNat (by omega) heq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ← nTot_eq] at he
    xcut .loop
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hun, hdx, ?_, he, hin, h60, hinH, hH60, hc32, haccB, haccH, hrS⟩, ?_, ?_, ?_, ?_⟩
      · exact hdr_fields _
      · show (0#64 : BitVec 64).toNat ≤ x.c; simp
      · show s.regs.rdi.toBitVec + 8#64 = x.bb + BitVec.ofNat 64 (8 * memW x.bw x.o (0#64 : BitVec 64).toNat)
        rw [hdi, BitVec.add_assoc, show (0#64 : BitVec 64).toNat = 0 from rfl]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [memW, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      · show s.regs.rsi.toBitVec =
          x.S + BitVec.ofNat 64 (8192 + 4 * (x.b + 32 * (0#64 : BitVec 64).toNat))
        rw [hsi, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero]
      · intro j hj; exact absurd hj (by simp)
    · exact hm
    · show x.c - (0#64 : BitVec 64).toNat < 2 ^ 64; omega
  ·
    rename_i hne _
    simp only [beq_eq_false_iff_ne, ne_eq] at hne
    rw [tot_fields, hdx] at hne
    have hne' : nTot x.bw x.o ≠ x.c := by
      intro e; apply hne; rw [← nTot_eq, e]
    xend
    rw [hsp] at hm
    refine hit_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun ?_ hm
    show (0#64 : BitVec 64) = _
    rw [hitM_of_ne hne']; rfl

/-! ## The link with the views: `hitM` is the comparison of `basisNameHitN` for one basis kind -/

section Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link ConLecheX86.Prove.F9.Pin
  ConLecheX86.Prove.F1.Decl

omit [XHost]

/-- A defined name slot is inside the H area (M6's `rdS` reads only below `cBIH`). -/
theorem gN_lt {H : Nat → Option BV} {i : Nat} {x : Name} (h : gN H i = some x) : i < cBIH := by
  refine Nat.lt_of_not_le fun hi => ?_
  have hn : ¬ i < cBIH := Nat.not_lt.mpr hi
  have e : rdS H i = none := by delta rdS; simp only [hn, ↓reduceIte]
  have e2 : gN H i = none := by delta gN; rw [e]
  rw [e2] at h; cases h

theorem recBase_add (r i : Nat) : recBase (r + i) = recBase r + 32 * i := by
  show 128 + 32 * (r + i) = 128 + 32 * r + 32 * i; omega

end Link

end ConLecheX86.Prove.F9.BasisHitAt
