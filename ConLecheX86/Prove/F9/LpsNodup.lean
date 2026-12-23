import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import X86WP.Heap.Store
import ConLecheX86.Prove.F1.DeclView
import ConLecheX86.M4a.Walks
import ConLecheX86Text.F9A2

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F1.Decl (u32At lpsWords)

namespace ConLecheX86.Prove.F9.LpsNodup

/-! ## The code -/

def b0 : Program := ⸨prog|
lps_nodup:
  xorl %ecx, %ecx⸩

def b1 : Program := ⸨prog|
lps_nodup__i:
  cmpq %rsi, %rcx
  je lps_nodup__yes
  movl (%rdi,%rcx,4), %eax
  leaq 1(%rcx), %rdx⸩

def b2 : Program := ⸨prog|
lps_nodup__j:
  cmpq %rsi, %rdx
  je lps_nodup__inext
  cmpl (%rdi,%rdx,4), %eax
  je lps_nodup__no
  addq $1, %rdx
  jmp lps_nodup__j⸩

def b3 : Program := ⸨prog|
lps_nodup__inext:
  addq $1, %rcx
  jmp lps_nodup__i⸩

def b4 : Program := ⸨prog|
lps_nodup__yes:
  movl $1, %eax
  retq⸩

def b5 : Program := ⸨prog|
lps_nodup__no:
  xorl %eax, %eax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5

/-- The hand-written blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F9A2.fn.lps_nodup := by rfl

/-! ## The model: `nodupH` as "no two positions hold the same handle" -/

theorem nodupH_iff : ∀ (as : List Nat),
    ConLecheX86.Model.nodupH as = true ↔
      ∀ i j, i < j → j < as.length → as.getD i 0 ≠ as.getD j 0
  | [] => by
    have e : ConLecheX86.Model.nodupH [] = true := rfl
    simp only [e, List.length_nil, true_iff]
    intro i j _ hj; omega
  | a :: l => by
    have ih := nodupH_iff l
    have e : ConLecheX86.Model.nodupH (a :: l) = (!l.contains a && ConLecheX86.Model.nodupH l) := rfl
    rw [e]
    simp only [Bool.and_eq_true, Bool.not_eq_true', ih, List.length_cons]
    constructor
    · rintro ⟨hc, hl⟩ i j hij hj
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j =>
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          intro he
          have hj' : j < l.length := by omega
          have hm : a ∈ l := by
            rw [he, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
            exact List.getElem_mem hj'
          rw [List.contains_iff_mem.mpr hm] at hc
          exact absurd hc (by decide)
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          simp only [List.getD_cons_succ]
          exact hl i j (by omega) (by omega)
    · intro h
      refine ⟨?_, fun i j hij hj => ?_⟩
      · rw [Bool.eq_false_iff]
        intro hc
        rw [List.contains_iff_mem] at hc
        obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hc
        apply h 0 (k + 1) (by omega) (by omega)
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hke]
      · have := h (i + 1) (j + 1) (by omega) (by omega)
        simpa only [List.getD_cons_succ] using this

/-- No pair of positions `a < b` with `a < i` holds equal handles (the outer loop's invariant). -/
def Outer (as : List Nat) (i : Nat) : Prop :=
  ∀ a b, a < i → a < b → b < as.length → as.getD a 0 ≠ as.getD b 0

/-- No position `b` in `(i, j)` holds the handle of position `i` (the inner loop's invariant). -/
def Inner (as : List Nat) (i j : Nat) : Prop :=
  ∀ b, i < b → b < j → as.getD b 0 ≠ as.getD i 0

theorem outer_zero (as : List Nat) : Outer as 0 := fun _ _ h => absurd h (Nat.not_lt_zero _)

theorem inner_start (as : List Nat) (i : Nat) : Inner as i (i + 1) := fun _ h1 h2 => absurd h2 (by omega)

theorem inner_succ {as : List Nat} {i j : Nat} (h : Inner as i j) (hne : as.getD j 0 ≠ as.getD i 0) :
    Inner as i (j + 1) := by
  intro b h1 h2
  by_cases hb : b = j
  · subst hb; exact hne
  · exact h b h1 (by omega)

theorem outer_succ {as : List Nat} {i : Nat} (ho : Outer as i) (hi : Inner as i as.length) : Outer as (i + 1) := by
  intro a b h1 h2 h3
  by_cases ha : a = i
  · subst ha; exact fun e => hi b h2 h3 e.symm
  · exact ho a b (by omega) h2 h3

theorem nodupH_of_outer {as : List Nat} (h : Outer as as.length) : ConLecheX86.Model.nodupH as = true :=
  (nodupH_iff as).mpr fun i j hij hj => h i j (by omega) hij hj

theorem not_nodupH {as : List Nat} {i j : Nat} (hij : i < j) (hj : j < as.length)
    (he : as.getD j 0 = as.getD i 0) : ConLecheX86.Model.nodupH as = false := by
  rw [Bool.eq_false_iff]
  intro h
  exact (nodupH_iff as).mp h i j hij hj he.symm

/-! ## The contract -/

/-- The ghost values of a call: the word list `lw` at `lb` holding the counted u32 list at its word `o`, the
handles `as`. -/
structure Args where
  lb : BitVec 64
  lw : List (BitVec 64)
  o : Nat
  as : List Nat

/-- The caller-saved registers `lps_nodup` does not write (it writes `rax rcx rdx` and the flags only). -/
def Untouched (t s : MachineData) : Prop :=
  s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧
  s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9 ∧ s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11

/-- The contract of `lps_nodup` (System V: `rdi` the first handle, one u32 after the count at word `o` of `lw`;
`rsi` the count as a 64-bit value). The word list is held read-write and given back unchanged. -/
def lpsNodupC [XHost] : Contract Args where
  pre x _ := x.lb ↦₆₄* x.lw
  args x t := t.regs.rdi.toBitVec = x.lb + BitVec.ofNat 64 (8 * x.o) + 4#64 ∧
    t.regs.rsi.toBitVec = BitVec.ofNat 64 x.as.length ∧
    (∀ i (hi : i < x.as.length), u32At x.lw x.o (i + 1) = x.as[i]) ∧
    x.o + lpsWords x.as.length ≤ x.lw.length ∧ x.lw.length < 2 ^ 58
  post x _ _ := x.lb ↦₆₄* x.lw
  res x t s := s.regs.rax.toBitVec = (if ConLecheX86.Model.nodupH x.as then 1#64 else 0#64) ∧ Untouched t s
  acc x _ := X86WP.RdOK x.lb (8 * x.lw.length)

/-! ## The load of handle `r` -/

theorem ld_addr (lb r : BitVec 64) (o : Nat) :
    lb + BitVec.ofNat 64 (8 * o) + 4#64 + r * 4#64 =
      lb + BitVec.ofNat 64 (8 * (o + (r.toNat + 1) / 2)) + BitVec.ofNat 64 (4 * ((r.toNat + 1) % 2)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  have := r.isLt
  omega

theorem ld_val {lw : List (BitVec 64)} {o : Nat} {as : List Nat}
    (hcells : ∀ i (hi : i < as.length), u32At lw o (i + 1) = as[i]) {j : Nat} (hj : j < as.length) :
    (lw.getD (o + (j + 1) / 2) 0#64 >>> (8 * (4 * ((j + 1) % 2)))).setWidth 32 =
      BitVec.ofNat 32 (as.getD j 0) := by
  have e : as.getD j 0 = u32At lw o (j + 1) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hcells j hj]
  have e2 : u32At lw o (j + 1) = (lw.getD (o + (j + 1) / 2) 0#64).toNat / 2 ^ (32 * ((j + 1) % 2)) % 2 ^ 32 := rfl
  rw [e, e2]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  rw [show 8 * (4 * ((j + 1) % 2)) = 32 * ((j + 1) % 2) by omega, Nat.mod_mod]

theorem ld_cell {P F : SepProp} {lb rdi r : BitVec 64} {lw : List (BitVec 64)} {o : Nat} {as : List Nat}
    (h : P ⊢ (lb ↦₆₄* lw) ∗ F) (hdi : rdi = lb + BitVec.ofNat 64 (8 * o) + 4#64)
    (hcells : ∀ i (hi : i < as.length), u32At lw o (i + 1) = as[i])
    (hlen : o + lpsWords as.length ≤ lw.length) (hr : r.toNat < as.length) :
    X86WP.MemRd (SepProp.Satisfies P) (rdi + r * 4#64) .W32 (BitVec.ofNat 32 (as.getD r.toNat 0)) := by
  rw [hdi, ld_addr, ← ld_val hcells hr]
  have hw : lpsWords as.length = (as.length + 2) / 2 := rfl
  exact MemRd.of_words64_word h (by have : (r.toNat + 1) % 2 < 2 := Nat.mod_lt _ (by decide)
                                    show 4 * ((r.toNat + 1) % 2) + 4 ≤ 8; omega)
    (by rw [hw] at hlen; omega)

theorem ld_acc [XHost] {lb rdi r : BitVec 64} {lw : List (BitVec 64)} {o : Nat} {as : List Nat}
    (hacc : X86WP.RdOK lb (8 * lw.length)) (hdi : rdi = lb + BitVec.ofNat 64 (8 * o) + 4#64)
    (hlen : o + lpsWords as.length ≤ lw.length) (hr : r.toNat < as.length) :
    X86WP.RdOK (rdi + r * 4#64) 4 := by
  rw [hdi, ld_addr, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  apply hacc.sub
  have hw : lpsWords as.length = (as.length + 2) / 2 := rfl
  rw [hw] at hlen
  have : (r.toNat + 1) % 2 < 2 := Nat.mod_lt _ (by decide)
  omega

theorem as_lt {lw : List (BitVec 64)} {o : Nat} {as : List Nat}
    (hcells : ∀ i (hi : i < as.length), u32At lw o (i + 1) = as[i]) {j : Nat} (hj : j < as.length) :
    as.getD j 0 < 2 ^ 32 := by
  have e2 : u32At lw o (j + 1) = (lw.getD (o + (j + 1) / 2) 0#64).toNat / 2 ^ (32 * ((j + 1) % 2)) % 2 ^ 32 := rfl
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, ← hcells j hj, e2]
  exact Nat.mod_lt _ (by decide)

theorem len_lt {as : List Nat} {o n : Nat} (hlen : o + lpsWords as.length ≤ n) : as.length < 2 * n + 1 := by
  have hw : lpsWords as.length = (as.length + 2) / 2 := rfl
  rw [hw] at hlen; omega

/-! ## The measure (lexicographic: the outer index, then the inner one) -/

theorem m_entry (n : Nat) : (n - 0) * (n + 2) + n + 1 < (n + 1) * (n + 2) := by
  rw [Nat.sub_zero, Nat.succ_mul]; omega

theorem m_in (n i j : Nat) (hj : j < n) : (n - i) * (n + 2) + (n - (j + 1)) < (n - i) * (n + 2) + (n - j) := by
  omega

theorem m_out_in (n i : Nat) (hi : i < n) : (n - i) * (n + 2) + (n - (i + 1)) < (n - i) * (n + 2) + n + 1 := by
  omega

theorem m_in_out (n i : Nat) (hi : i < n) : (n - (i + 1)) * (n + 2) + n + 1 < (n - i) * (n + 2) + (n - n) := by
  have e : n - i = (n - (i + 1)) + 1 := by omega
  rw [e, Nat.succ_mul]; omega

/-! ## The cut table -/

inductive Cut | entry | outer | inner

variable [XHost]

/-- What holds at both loop heads besides the indices. -/
def LoopRegs (x : Args) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ Untouched t s ∧
  s.regs.rdi.toBitVec = x.lb + BitVec.ofNat 64 (8 * x.o) + 4#64 ∧
  s.regs.rsi.toBitVec = BitVec.ofNat 64 x.as.length ∧
  (∀ i (hi : i < x.as.length), u32At x.lw x.o (i + 1) = x.as[i]) ∧
  x.o + lpsWords x.as.length ≤ x.lw.length ∧ x.lw.length < 2 ^ 58 ∧
  X86WP.RdOK x.lb (8 * x.lw.length) ∧ X86WP.RdOK s.regs.rsp.toBitVec 8

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "lps_nodup" | .outer => "lps_nodup__i" | .inner => "lps_nodup__j"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        Untouched t s ∧ lpsNodupC.args x s ∧ lpsNodupC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .outer => fun s => LoopRegs x t s ∧ s.regs.rcx.toBitVec.toNat ≤ x.as.length ∧
        Outer x.as s.regs.rcx.toBitVec.toNat
    | .inner => fun s => LoopRegs x t s ∧ s.regs.rcx.toBitVec.toNat < s.regs.rdx.toBitVec.toNat ∧
        s.regs.rdx.toBitVec.toNat ≤ x.as.length ∧
        s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (x.as.getD s.regs.rcx.toBitVec.toNat 0) ∧
        Outer x.as s.regs.rcx.toBitVec.toNat ∧
        Inner x.as s.regs.rcx.toBitVec.toNat s.regs.rdx.toBitVec.toNat
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((x.lb ↦₆₄* x.lw) ∗ R))
  meas
    | .entry => fun _ => (x.as.length + 1) * (x.as.length + 2)
    | .outer => fun s => (x.as.length - s.regs.rcx.toBitVec.toNat) * (x.as.length + 2) + x.as.length + 1
    | .inner => fun s => (x.as.length - s.regs.rcx.toBitVec.toNat) * (x.as.length + 2) +
        (x.as.length - s.regs.rdx.toBitVec.toNat)

/-- A return of `lps_nodup`. -/
theorem ln_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hun : Untouched t st)
    (hres : st.regs.rax.toBitVec = if ConLecheX86.Model.nodupH x.as then 1#64 else 0#64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((x.lb ↦₆₄* x.lw) ∗ R)) :
    lpsNodupC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres, hun⟩
  apply sysv_ret_mem (by omega)
  simp only [lpsNodupC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono ?_ hm
  exact SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)

omit [XHost] in
/-- The memory of the loops, with the word list in front (for a load from it). -/
theorem mem_front (A B C : SepProp) : (A ∗ (B ∗ C)) ⊢ B ∗ (A ∗ C) := by
  rw [SepProp.sepConj_left_comm]; exact SepProp.entails_refl _

omit [XHost] in
theorem ofNat32_eq_iff {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofNat 32 a = BitVec.ofNat 32 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · intro h; rw [h]

omit [XHost] in
theorem idx_lt {r rsi : BitVec 64} {n : Nat} (hsi : rsi = BitVec.ofNat 64 n) (hn : n < 2 ^ 64)
    (hle : r.toNat ≤ n) (hne : (r == rsi) = false) : r.toNat < n := by
  have h1 : r ≠ rsi := by simpa using hne
  have h2 : r.toNat ≠ n := fun h => h1 (by
    rw [hsi]; apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn])
  omega

omit [XHost] in
theorem idx_eq {r rsi : BitVec 64} {n : Nat} (hsi : rsi = BitVec.ofNat 64 n) (hn : n < 2 ^ 64)
    (he : r = rsi) : r.toNat = n := by
  rw [he, hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

omit [XHost] in
theorem succ_toNat {r : BitVec 64} {n : Nat} (hr : r.toNat < n) (hn : n < 2 ^ 64) :
    (r + 1#64).toNat = r.toNat + 1 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
theorem r_outer {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (lpsNodupC.Outcome 0 x R ra t) .outer := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hun, hdi, hsi, hcells, hlen, h58, hacc, hrS⟩, hi, ho⟩ := hpre
  have hn : x.as.length < 2 ^ 60 := by have := len_lt hlen; omega
  xrun hk
  ·
    rename_i hne
    have hlt := idx_lt hsi (by omega) hi hne
    have hrd := ld_cell (mem_front (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) (x.lb ↦₆₄* x.lw) R) hdi hcells hlen hlt
    have hra : X86WP.RdOK (s.regs.rdi.toBitVec + s.regs.rcx.toBitVec * 4#64) 4 := ld_acc hacc hdi hlen hlt
    have hs1 := succ_toNat hlt (by omega)
    xrun hk
    xcut .inner
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hun, hdi, hsi, hcells, hlen, h58, hacc, hrS⟩, ?_, ?_, ?_, ho, ?_⟩
      · rw [hs1]; omega
      · rw [hs1]; omega
      · rfl
      · rw [hs1]; exact inner_start _ _
    · exact hm
    · rw [hs1]; exact m_out_in _ _ hlt
  ·
    rename_i heq
    have hn' := idx_eq hsi (by omega) heq
    xend
    rw [hsp] at hm
    refine ln_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun ?_ hm
    show (1#64 : BitVec 64) = _
    rw [hn'] at ho
    simp only [nodupH_of_outer ho, ↓reduceIte]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
theorem r_inner {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (lpsNodupC.Outcome 0 x R ra t) .inner := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hun, hdi, hsi, hcells, hlen, h58, hacc, hrS⟩, hij, hj, hax, ho, hin⟩ := hpre
  have hn : x.as.length < 2 ^ 60 := by have := len_lt hlen; omega
  xrun hk
  ·
    rename_i hne
    have hlt := idx_lt hsi (by omega) hj hne
    have hrd := ld_cell (mem_front (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) (x.lb ↦₆₄* x.lw) R) hdi hcells hlen hlt
    have hra : X86WP.RdOK (s.regs.rdi.toBitVec + s.regs.rdx.toBitVec * 4#64) 4 := ld_acc hacc hdi hlen hlt
    have hs1 := succ_toNat hlt (by omega)
    have hlti : s.regs.rcx.toBitVec.toNat < x.as.length := by omega
    have hvi := as_lt hcells hlti
    have hvj := as_lt hcells hlt
    xrun hk
    ·
      rename_i hne2
      have hne3 : x.as.getD s.regs.rdx.toBitVec.toNat 0 ≠ x.as.getD s.regs.rcx.toBitVec.toNat 0 := by
        intro he
        rw [hax, he] at hne2
        simp at hne2
      xcut .inner
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hun, hdi, hsi, hcells, hlen, h58, hacc, hrS⟩, ?_, ?_, hax, ho, ?_⟩
        · rw [hs1]; omega
        · rw [hs1]; omega
        · rw [hs1]; exact inner_succ hin hne3
      · exact hm
      · rw [hs1]; exact m_in _ _ _ hlt
    ·
      rename_i heq2 _
      rw [hax, ofNat32_eq_iff hvi hvj] at heq2
      xend
      rw [hsp] at hm
      refine ln_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun ?_ hm
      show (0#64 : BitVec 64) = _
      simp only [not_nodupH hij hlt heq2.symm, Bool.false_eq_true, ↓reduceIte]
  ·
    rename_i heq
    have hn' := idx_eq hsi (by omega) heq
    have hlti : s.regs.rcx.toBitVec.toNat < x.as.length := by omega
    have hs1 := succ_toNat hlti (by omega)
    xrun hk
    xcut .outer
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hun, hdi, hsi, hcells, hlen, h58, hacc, hrS⟩, ?_, ?_⟩
      · rw [hs1]; omega
      · rw [hs1]; rw [hn'] at hin; exact outer_succ ho hin
    · exact hm
    · rw [hs1, hn']; exact m_in_out _ _ hlti

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (lpsNodupC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hun, ⟨hdi, hsi, hcells, hlen, h58⟩, hacc, hrS⟩ := hpre
  xrun hk
  xcut .outer
  · exact ⟨⟨hsp, hsaved, hdf, hkept, hun, hdi, hsi, hcells, hlen, h58, hacc, hrS⟩, Nat.zero_le _, outer_zero _⟩
  · exact hm
  · exact m_entry _

/-- **`lps_nodup` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem lpsNodup_meets_code {k : Nat} (hk : XInfixAt code k) :
    lpsNodupC.Meets 0 (Kraken.Labels.label! "lps_nodup") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .outer => r_outer hk x R ra t | .inner => r_inner hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

/-- **`lps_nodup` meets `lpsNodupC`**: the code the reader reads from the pinned text, placed anywhere in any host program, for every input, every caller's frame and return
address. -/
theorem lps_nodup_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F9A2.fn.lps_nodup k) :
    lpsNodupC.Meets 0 (Kraken.Labels.label! "lps_nodup") :=
  lpsNodup_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.F9.LpsNodup
