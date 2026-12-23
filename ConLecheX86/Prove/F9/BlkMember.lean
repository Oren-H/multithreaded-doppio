import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import X86WP.Heap.Store
import ConLecheX86Text.F9A2
import ConLecheX86.Prove.F1.DeclView

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.F9.BlkMember

/-! ## The code -/

def b0 : Program := ⸨prog|
blk_member:
  movq (%rdi), %rax
  movzwl %ax, %ecx
  shrq $16, %rax
  movzwl %ax, %eax
  addq %rax, %rcx
  leaq 8(%rdi), %rax
  xorl %edx, %edx⸩

def b1 : Program := ⸨prog|
blk_member__l:
  cmpq %rsi, %rdx
  je blk_member__done
  cmpq %rcx, %rdx
  jb blk_member__s32
  movl 20(%rax), %r8d
  shlq $4, %r8
  addq %r8, %rax⸩

def b2 : Program := ⸨prog|
blk_member__s32:
  addq $32, %rax
  addq $1, %rdx
  jmp blk_member__l⸩

def b3 : Program := ⸨prog|
blk_member__done:
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3

/-- The functions of `pin_list_ok.s` before `blk_member` (`pin_list_ok`, `pin_link_ok`): 255 directives. -/
def front : Program := ConLecheX86.Text.F9A2.fn.pin_list_ok.take 255

/-- **The hand-written blocks are the end of the reader's reading of `pin_list_ok.s`**. -/
theorem code_in_text : ConLecheX86.Text.F9A2.fn.pin_list_ok = front ++ code := by
  have h : ConLecheX86.Text.F9A2.fn.pin_list_ok.drop 255 = code := by rfl
  rw [front, ← h, List.take_append_drop]

/-! ## The machine walk -/

/-- `nT + nC`: the members before the RECs (the two low 16-bit fields of the header word `o`). -/
def nTC (bw : List (BitVec 64)) (o : Nat) : Nat :=
  (bw.getD o 0#64).toNat % 2 ^ 16 + (bw.getD o 0#64).toNat / 2 ^ 16 % 2 ^ 16

/-- **The word index of member `i`** of the block whose header is word `o` of `bw`, as `blk_member` walks: member
0 right after the header; each member 4 words, a member from `nT + nC` on (a REC) followed by 2 words per rule,
its rule count the high half of its word 2. -/
def memW (bw : List (BitVec 64)) (o : Nat) : Nat → Nat
  | 0 => o + 1
  | i + 1 => memW bw o i + 4 +
      (if nTC bw o ≤ i then 2 * ((bw.getD (memW bw o i + 2) 0#64).toNat / 2 ^ 32) else 0)

theorem memW_ge (bw : List (BitVec 64)) (o : Nat) : ∀ i, o + 1 + 4 * i ≤ memW bw o i
  | 0 => by simp [memW]
  | i + 1 => by have := memW_ge bw o i; simp only [memW]; omega

/-! ## The contract -/

/-- The ghost values of a call: BLOCK's base and words, the header's word index, the member index. -/
structure Args where
  bb : BitVec 64
  bw : List (BitVec 64)
  o : Nat
  n : Nat

/-- The caller-saved registers `blk_member` does not write (it writes `rax rcx rdx r8` and the flags only). -/
def Untouched (t s : MachineData) : Prop :=
  s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.r9 = t.regs.r9 ∧ s.regs.r10 = t.regs.r10 ∧
  s.regs.r11 = t.regs.r11

/-- **The contract of `blk_member`** (System V: rdi = `H` = the header's address, rsi = `t`). The word list is held
and given back unchanged; every word the walk reads lies inside it (each member before `t` is inside); no stack
beyond the return cell. -/
def blkMemberC [XHost] : Contract Args where
  pre x _ := x.bb ↦₆₄* x.bw
  args x t := t.regs.rdi.toBitVec = x.bb + BitVec.ofNat 64 (8 * x.o) ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.n ∧
    x.o < x.bw.length ∧ (∀ i, i < x.n → memW x.bw x.o i + 4 ≤ x.bw.length) ∧ x.bw.length < 2 ^ 60
  post x _ _ := x.bb ↦₆₄* x.bw
  res x t s := s.regs.rax.toBitVec = x.bb + BitVec.ofNat 64 (8 * memW x.bw x.o x.n) ∧ Untouched t s
  acc x _ := X86WP.RdOK x.bb (8 * x.bw.length)

/-! ## Loads inside the word list -/

/-- A 64-bit load of word `j`. -/
theorem rd_word {Q F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {j : Nat} (h : Q ⊢ (a ↦₆₄* ws) ∗ F)
    (hea : ea = a + BitVec.ofNat 64 (8 * j)) (hj : j < ws.length) :
    X86WP.MemRd (SepProp.Satisfies Q) ea .W64 (ws.getD j 0#64) := by
  have := MemRd.of_words64_word (w := .W64) (o := 0) h (by decide) hj
  simp only [BitVec.add_zero, Nat.mul_zero, BitVec.ushiftRight_zero] at this
  rw [hea]
  exact this

/-- A 32-bit load of the high half of word `j`. -/
theorem rd_hi {Q F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {j : Nat} (h : Q ⊢ (a ↦₆₄* ws) ∗ F)
    (hea : ea = a + BitVec.ofNat 64 (8 * j) + 4#64) (hj : j < ws.length) :
    X86WP.MemRd (SepProp.Satisfies Q) ea .W32 ((ws.getD j 0#64 >>> 32).setWidth 32) := by
  have := MemRd.of_words64_word (w := .W32) (o := 4) h (by decide) hj
  rw [hea]
  exact this

theorem nTC_lt (bw : List (BitVec 64)) (o : Nat) : nTC bw o < 2 ^ 17 := by
  unfold nTC; omega

theorem ult_ofNat (j : BitVec 64) {n : Nat} (hn : n < 2 ^ 64) :
    j.ult (BitVec.ofNat 64 n) = decide (j.toNat < n) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem ne_ofNat {j : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) (h : ¬ j = BitVec.ofNat 64 n) : j.toNat ≠ n := by
  intro e; apply h; apply BitVec.eq_of_toNat_eq; rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem eq_ofNat {j : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) (h : j = BitVec.ofNat 64 n) : j.toNat = n := by
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem addr_hi (a : BitVec 64) (m : Nat) :
    a + BitVec.ofNat 64 (8 * m) + 20#64 = a + BitVec.ofNat 64 (8 * (m + 2)) + 4#64 := by
  rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- The header's two low 16-bit fields, as `movzwl` / `shrq $16` / `movzwl` / `addq` leave them. -/
theorem hdr_fields (w : BitVec 64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (w >>> 16))) +
      BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 w)) =
    BitVec.ofNat 64 (w.toNat % 2 ^ 16 + w.toNat / 2 ^ 16 % 2 ^ 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.reducePow]
  have hu : w.toNat % 65536 < 65536 := Nat.mod_lt _ (by decide)
  have hv : w.toNat / 65536 % 65536 < 65536 := Nat.mod_lt _ (by decide)
  generalize w.toNat % 65536 = u at hu ⊢
  generalize w.toNat / 65536 % 65536 = v at hv ⊢
  omega

/-! ## The cut table -/

inductive Cut | entry | loop

variable [XHost]

/-- What holds at the loop head besides the counter and the cursor. -/
def LoopRegs (x : Args) (t : MachineData) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ Untouched t s ∧
  s.regs.rsi.toBitVec = BitVec.ofNat 64 x.n ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 (nTC x.bw x.o) ∧
  (∀ i, i < x.n → memW x.bw x.o i + 4 ≤ x.bw.length) ∧ x.bw.length < 2 ^ 60 ∧ x.n < 2 ^ 60 ∧
  X86WP.RdOK x.bb (8 * x.bw.length) ∧ X86WP.RdOK s.regs.rsp.toBitVec 8

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "blk_member" | .loop => "blk_member__l"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        Untouched t s ∧ blkMemberC.args x s ∧ blkMemberC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .loop => fun s => LoopRegs x t s ∧ s.regs.rdx.toBitVec.toNat ≤ x.n ∧
        s.regs.rax.toBitVec = x.bb + BitVec.ofNat 64 (8 * memW x.bw x.o s.regs.rdx.toBitVec.toNat)
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (blkMemberC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop => fun s => x.n - s.regs.rdx.toBitVec.toNat

/-- A return of `blk_member`. -/
theorem bm_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hun : Untouched t st)
    (hres : st.regs.rax.toBitVec = x.bb + BitVec.ofNat 64 (8 * memW x.bw x.o x.n))
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (blkMemberC.pre x t.noMem ∗ R)) :
    blkMemberC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres, hun⟩
  apply sysv_ret_mem (by omega)
  simp only [blkMemberC, BitVec.sub_zero] at hm ⊢
  have hm' : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
      ((x.bb ↦₆₄* x.bw) ∗ R) := by
    rw [memRegion_zero, emp_sepConj]; exact hm
  refine SepProp.Satisfies.mono ?_ hm'
  exact SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)

theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (blkMemberC.Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hun, hsi, hcx, hin, h60, hn60, hacc, hrS⟩, hi, hax⟩ := hpre
  simp only [blkMemberC] at hmem
  xrun hk
  ·
    rename_i hne hge
    simp only [beq_eq_false_iff_ne, ne_eq] at hne
    rw [hsi] at hne
    have hne' := ne_ofNat (by omega) hne
    rw [hcx, ult_ofNat _ (by have := nTC_lt x.bw x.o; omega)] at hge
    simp only [decide_eq_false_iff_not, Nat.not_lt] at hge
    have hlt : s.regs.rdx.toBitVec.toNat < x.n := by omega
    have hb := hin _ hlt
    have hrd : X86WP.MemRd (SepProp.Satisfies (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ blkMemberC.pre x t.noMem ∗ R))
        (s.regs.rax.toBitVec + 20#64) .W32
        ((x.bw.getD (memW x.bw x.o s.regs.rdx.toBitVec.toNat + 2) 0#64 >>> 32).setWidth 32) :=
      rd_hi (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R) (by simp only [blkMemberC]; xent)
        (by rw [hax, addr_hi]) (by omega)
    have hra : X86WP.RdOK s.regs.rax.toBitVec 32 := by
      rw [hax]; exact hacc.sub _ _ (by omega)
    have hi1 : (s.regs.rdx.toBitVec + 1#64).toNat = s.regs.rdx.toBitVec.toNat + 1 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    xrun hk
    xcut .loop
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hun, hsi, hcx, hin, h60, hn60, hacc, hrS⟩, ?_, ?_⟩
      · show (s.regs.rdx.toBitVec + 1#64).toNat ≤ x.n; omega
      · show BitVec.setWidth 64
            (BitVec.setWidth 32 (x.bw.getD (memW x.bw x.o s.regs.rdx.toBitVec.toNat + 2) 0#64 >>> 32)) <<< 4 +
            s.regs.rax.toBitVec + 32#64 =
          x.bb + BitVec.ofNat 64 (8 * memW x.bw x.o (s.regs.rdx.toBitVec + 1#64).toNat)
        rw [hi1, hax]
        simp only [memW, hge, ↓reduceIte]
        generalize x.bw.getD (memW x.bw x.o s.regs.rdx.toBitVec.toNat + 2) 0#64 = w
        generalize memW x.bw x.o s.regs.rdx.toBitVec.toNat = mi
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
          BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.reducePow]
        have := w.isLt
        omega
    · exact hm
    · show x.n - (s.regs.rdx.toBitVec + 1#64).toNat < x.n - s.regs.rdx.toBitVec.toNat; omega
  ·
    rename_i heq
    rw [hsi] at heq
    have he := eq_ofNat (by omega) heq
    xend
    rw [hsp] at hm
    refine bm_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun ?_ hm
    show s.regs.rax.toBitVec = _
    rw [hax, he]
  ·
    rename_i hne hlt
    simp only [beq_eq_false_iff_ne, ne_eq] at hne
    rw [hsi] at hne
    have hne' := ne_ofNat (by omega) hne
    rw [hcx, ult_ofNat _ (by have := nTC_lt x.bw x.o; omega)] at hlt
    simp only [decide_eq_true_eq] at hlt
    have hi1 : (s.regs.rdx.toBitVec + 1#64).toNat = s.regs.rdx.toBitVec.toNat + 1 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    xcut .loop
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hun, hsi, hcx, hin, h60, hn60, hacc, hrS⟩, ?_, ?_⟩
      · show (s.regs.rdx.toBitVec + 1#64).toNat ≤ x.n; omega
      · show s.regs.rax.toBitVec + 32#64 =
          x.bb + BitVec.ofNat 64 (8 * memW x.bw x.o (s.regs.rdx.toBitVec + 1#64).toNat)
        rw [hi1, hax, BitVec.add_assoc]
        congr 1
        have hnot : ¬ nTC x.bw x.o ≤ s.regs.rdx.toBitVec.toNat := by omega
        simp only [memW, hnot, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
    · exact hm
    · show x.n - (s.regs.rdx.toBitVec + 1#64).toNat < x.n - s.regs.rdx.toBitVec.toNat; omega

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (blkMemberC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hun, ⟨hdi, hsi, ho, hin, h60⟩, hacc, hrS⟩ := hpre
  simp only [blkMemberC] at hmem hacc
  have hrd : X86WP.MemRd (SepProp.Satisfies (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ blkMemberC.pre x t.noMem ∗ R))
      s.regs.rdi.toBitVec .W64 (x.bw.getD x.o 0#64) :=
    rd_word (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R) (by simp only [blkMemberC]; xent) hdi ho
  have hra : X86WP.RdOK s.regs.rdi.toBitVec 8 := by
    rw [hdi]; exact hacc.sub _ _ (by omega)
  xrun hk
  have hn60 : x.n < 2 ^ 60 := by
    rcases Nat.eq_zero_or_pos x.n with h0 | hpos
    · omega
    · have := hin (x.n - 1) (by omega); have := memW_ge x.bw x.o (x.n - 1); omega
  xcut .loop
  · refine ⟨⟨hsp, hsaved, hdf, hkept, hun, hsi, ?_, hin, h60, hn60, hacc, hrS⟩, ?_, ?_⟩
    · exact hdr_fields _
    · show (0#64 : BitVec 64).toNat ≤ x.n; simp
    · show s.regs.rdi.toBitVec + 8#64 = x.bb + BitVec.ofNat 64 (8 * memW x.bw x.o (0#64 : BitVec 64).toNat)
      rw [hdi, BitVec.add_assoc, show (0#64 : BitVec 64).toNat = 0 from rfl]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [memW, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  · exact hm
  · show x.n - (0#64 : BitVec 64).toNat < 2 ^ 64; omega

/-- **`blk_member` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem blkMember_meets_code {k : Nat} (hk : XInfixAt code k) :
    blkMemberC.Meets 0 (Kraken.Labels.label! "blk_member") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .loop => r_loop hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

/-- **`blk_member` meets `blkMemberC`**: the code the reader reads from the pinned text, placed anywhere in any host program, for every input, every caller's
frame and return address. -/
theorem blk_member_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F9A2.fn.pin_list_ok k) :
    blkMemberC.Meets 0 (Kraken.Labels.label! "blk_member") := by
  rw [code_in_text] at hk
  exact blkMember_meets_code hk.append_right

/-! ## The link with the BLOCK view -/

section Link

open ConLecheX86.Model ConLecheX86.Prove.F1.Decl

omit [XHost]

theorem mw_nil : membersWords [] = 0 := rfl

theorem mw_cons (m : CInfoH) (ms : List CInfoH) : membersWords (m :: ms) = ciWords m + membersWords ms := rfl

theorem cw_rec (cv : CValH) (a b : Nat) (k : Bool) (rules : List RecRuleH) :
    ciWords (.recInfo cv a b k rules) = 4 + 2 * rules.length := rfl

/-- A member that is not a REC takes 4 words. -/
theorem cw_four {c : CInfoH} (h : ciKind c ≠ 3) : ciWords c = 4 := by
  cases c with
  | recInfo cv a b k rules => exact absurd rfl h
  | _ => rfl

theorem ciWords_ge (c : CInfoH) : 4 ≤ ciWords c := by
  cases c with
  | recInfo cv a b k rules => rw [cw_rec]; omega
  | _ => exact Nat.le_refl 4

theorem membersWords_take_succ : ∀ (l : List CInfoH) (i : Nat) (hi : i < l.length),
    membersWords (l.take (i + 1)) = membersWords (l.take i) + ciWords l[i]
  | [], _, hi => by simp at hi
  | c :: l, 0, _ => by
    simp only [List.take_succ_cons, List.take_zero, mw_cons, mw_nil, List.getElem_cons_zero]
    omega
  | c :: l, i + 1, hi => by
    simp only [List.length_cons] at hi
    simp only [List.take_succ_cons, mw_cons, List.getElem_cons_succ]
    rw [membersWords_take_succ l i (by omega)]
    omega

theorem membersWords_take_le : ∀ (l : List CInfoH) (i : Nat), membersWords (l.take i) ≤ membersWords l
  | [], _ => by simp only [List.take_nil]; exact Nat.le_refl _
  | c :: l, 0 => by simp only [List.take_zero, mw_nil]; exact Nat.zero_le _
  | c :: l, i + 1 => by
    simp only [List.take_succ_cons, mw_cons]
    have := membersWords_take_le l i
    omega

/-- Member `i` of a run of members starts at its offset. -/
theorem MembersAt.get {ws : List (BitVec 64)} {top : Nat} :
    ∀ {p : Nat} {ms : List CInfoH} {i : Nat} (hi : i < ms.length), MembersAt ws top p ms →
      MemberAt ws top (p + membersWords (ms.take i)) ms[i]
  | _, [], _, hi, _ => by simp at hi
  | p, m :: ms, 0, _, h => by
    simpa only [List.take_zero, mw_nil, Nat.add_zero, List.getElem_cons_zero] using h.1
  | p, m :: ms, i + 1, hi, h => by
    simp only [List.length_cons] at hi
    have := MembersAt.get (i := i) (by omega) h.2
    simp only [List.take_succ_cons, mw_cons, List.getElem_cons_succ]
    rwa [Nat.add_assoc] at this

/-- The header's `nT + nC` under the view. -/
theorem nTC_eq_of_hdr {bw : List (BitVec 64)} {o : Nat} {nT nC nR : Nat}
    (hT : nT < 2 ^ 16) (hC : nC < 2 ^ 16) (h : (bw.getD o 0#64).toNat = nT + 2 ^ 16 * nC + 2 ^ 32 * nR) :
    nTC bw o = nT + nC := by
  unfold nTC
  rw [h]
  omega

/-- **The walk of `blk_member` is the view's member offsets**: under `BlockAt bw top o block`, member `t` (for
`t ≤ |block|`) is at word `o + 1 + membersWords (block.take t)`. -/
theorem blockAt_memW {bw : List (BitVec 64)} {top o : Nat} {block : List CInfoH}
    (hb : BlockAt bw top o block) : ∀ {t : Nat}, t ≤ block.length →
      memW bw o t = o + 1 + membersWords (block.take t)
  | 0, _ => by simp only [memW, List.take_zero, mw_nil, Nat.add_zero]
  | t + 1, ht => by
    obtain ⟨nT, nC, nR, hT, hC, hR, hlen, hhdr, hkind, htop, hms⟩ := hb
    have hb' : BlockAt bw top o block := ⟨nT, nC, nR, hT, hC, hR, hlen, hhdr, hkind, htop, hms⟩
    have hlt : t < block.length := by omega
    have ih := blockAt_memW hb' (t := t) (by omega)
    have hm := MembersAt.get hlt hms
    have hk := hkind t hlt
    simp only [memW, nTC_eq_of_hdr hT hC hhdr]
    rw [membersWords_take_succ _ _ hlt, ih]
    generalize block[t] = c at hm hk
    by_cases hc : nT + nC ≤ t
    · simp only [hc, ↓reduceIte]
      have h3 : ciKind c = 3 := by rw [hk]; simp only [show ¬ t < nT by omega, show ¬ t < nT + nC by omega,
        ↓reduceIte]
      cases c with
      | recInfo cv major pre isK rules =>
        obtain ⟨-, -, h2, -⟩ := hm
        rw [cw_rec, h2]
        omega
      | indInfo _ _ => cases h3
      | ctorInfo _ _ _ _ => cases h3
      | axiomInfo _ => cases h3
      | defnInfo _ _ _ => cases h3
      | thmInfo _ => cases h3
    · simp only [hc, ↓reduceIte]
      have h12 : ciKind c ≠ 3 := by
        rw [hk]; by_cases h1 : t < nT <;> simp [h1] <;> omega
      rw [cw_four h12]
      omega

/-- **The walk reads inside BLOCK**: under `BlockAt bw top o block` with `top ≤ |bw|`, the header is in `bw` and
every member before `n ≤ |block|` is (the hypotheses of `blkMemberC.args`). -/
theorem blockAt_reads {bw : List (BitVec 64)} {top o : Nat} {block : List CInfoH}
    (hb : BlockAt bw top o block) (htop : top ≤ bw.length) {n : Nat} (hn : n ≤ block.length) :
    o < bw.length ∧ ∀ i, i < n → memW bw o i + 4 ≤ bw.length := by
  have hle : o + 1 + membersWords block ≤ top := by
    obtain ⟨_, _, _, _, _, _, _, _, _, h, _⟩ := hb; exact h
  refine ⟨by omega, fun i hi => ?_⟩
  have hil : i < block.length := by omega
  rw [blockAt_memW hb (by omega)]
  have h1 := membersWords_take_succ block i hil
  have h2 := membersWords_take_le block (i + 1)
  have h3 := ciWords_ge block[i]
  omega

end Link

end ConLecheX86.Prove.F9.BlkMember
