import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Heap.Window
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLeche.Json.Text
import ConLecheX86.Pilot.WordArrays
import ConLecheX86.Prove.F1.PiBool
import ConLecheX86Text.F1Ind
import ConLecheX86.Prove.F1.KeyLemmas

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.F1.Key

def b0 : Program := ⸨prog|
pi_key:
  cmpb $34, (%rdi)
  jne cl_reject
  addq $1, %rdi
  xorl %eax, %eax
  xorl %r8d, %r8d
  xorl %ecx, %ecx⸩

def b1 : Program := ⸨prog|
pi_key__next:
  movzbl (%rdi), %r9d
  cmpl $34, %r9d
  je pi_key__end
  cmpl $15, %ecx
  jae cl_reject
  cmpl $92, %r9d
  je pi_key__esc
  addq $1, %rdi⸩

def b2 : Program := ⸨prog|
pi_key__char:
  movl %r9d, %r10d
  orl $32, %r10d
  subl $97, %r10d
  cmpl $25, %r10d
  ja cl_reject
  shlq $8, %r8
  movq %rax, %r10
  shrq $56, %r10
  orq %r10, %r8
  shlq $8, %rax
  orq %r9, %rax
  addl $1, %ecx
  jmp pi_key__next⸩

def b3 : Program := ⸨prog|
pi_key__esc:
  cmpb $117, 1(%rdi)
  jne cl_reject
  cmpb $48, 2(%rdi)
  jne cl_reject
  cmpb $48, 3(%rdi)
  jne cl_reject
  movzbl 4(%rdi), %r9d
  subl $48, %r9d
  cmpl $7, %r9d
  ja cl_reject
  movzbl 5(%rdi), %r10d
  movl %r10d, %r11d
  subl $48, %r11d
  cmpl $9, %r11d
  jbe pi_key__hex
  orl $32, %r10d
  subl $97, %r10d
  cmpl $5, %r10d
  ja cl_reject
  leal 10(%r10), %r11d⸩

def b4 : Program := ⸨prog|
pi_key__hex:
  shll $4, %r9d
  orl %r11d, %r9d
  addq $6, %rdi
  jmp pi_key__char⸩

def b5 : Program := ⸨prog|
pi_key__end:
  leaq 1(%rdi), %r11
  movq %rcx, %r9
  shlq $56, %r9
  orq %r9, %r8
  xorl %r10d, %r10d⸩

def b6 : Program := ⸨prog|
pi_key__scan:
  cmpl %edx, %r10d
  jae cl_reject
  cmpq (%rsi), %rax
  jne pi_key__skip
  cmpq 8(%rsi), %r8
  je pi_key__found⸩

def b7 : Program := ⸨prog|
pi_key__skip:
  addq $32, %rsi
  addl $1, %r10d
  jmp pi_key__scan⸩

def b8 : Program := ⸨prog|
pi_key__found:
  movl %r10d, %eax
  movq %r11, %rdx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8

/-- The ghost values of a call: the cursor and the bytes from it on, the rows' address, their words, their
number. -/
structure Args where
  p : BitVec 64
  L : List (BitVec 8)
  rs : BitVec 64
  W : List (BitVec 64)
  m : Nat

/-- Row `r`'s packed spelling: words `4r` and `4r + 1` of the rows. -/
def rowPack (W : List (BitVec 64)) (r : Nat) : Nat :=
  (W.getD (4 * r) 0#64).toNat + 2 ^ 64 * (W.getD (4 * r + 1) 0#64).toNat

def KeyRes (x : Args) (rax rdx : BitVec 64) : Prop :=
  ∃ n cs r, rdx = x.p + BitVec.ofNat 64 n ∧ rax = BitVec.ofNat 64 r ∧ r < x.m ∧ n ≤ x.L.length ∧
    0x0A#8 ∉ x.L.take n ∧ ConLeche.Json.StringText (bytesU (x.L.take n)) (String.ofList cs) ∧
    (∀ c ∈ cs, IsLetter c) ∧ cs.length ≤ 15 ∧ PACK cs = rowPack x.W r

variable [XHost]

def keyC : Contract Args where
  pre x _ := (x.p ↦ᵣ x.L) ∗ (x.rs ↦₆₄ᵣ* x.W)
  args x t := t.regs.rdi.toBitVec = x.p ∧ LineInv x.L ∧
    t.regs.rsi.toBitVec = x.rs ∧ t.regs.rdx.toBitVec.toNat % 2 ^ 32 = x.m ∧ x.m < 2 ^ 31 ∧
    4 * x.m ≤ x.W.length
  post x _ _ := (x.p ↦ᵣ x.L) ∗ (x.rs ↦₆₄ᵣ* x.W)
  acc x _ := X86WP.RdOK x.p x.L.length ∧ X86WP.RdOK x.rs (8 * x.W.length)
  res x _ s := KeyRes x s.regs.rax.toBitVec s.regs.rdx.toBitVec
  ends _ t a s := (a = Kraken.Labels.label! "cl_decline" ∨ a = Kraken.Labels.label! "cl_reject" ∨
      a = Kraken.Labels.label! "cl_exhausted") ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s

inductive Cut
  | entry
  /-- the decode loop: `i` bytes read (the quote and the raw text of `cs`) -/
  | next (i : Nat) (cs : List Char)
  | char (i j : Nat) (cs : List Char) (v : Nat)
  /-- the row scan: the key's `n` bytes and its characters `cs` -/
  | scan (n : Nat) (cs : List Char)

/-- What holds at every cut besides the loop's own facts. -/
def Common (x : Args) (t : MachineData) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  LineInv x.L ∧ s.regs.rdx.toBitVec.toNat % 2 ^ 32 = x.m ∧ x.m < 2 ^ 31 ∧
  4 * x.m ≤ x.W.length ∧ keyC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8

/-- The decode loop's facts about the bytes read and the characters decoded. -/
def DecInv (x : Args) (i : Nat) (cs : List Char) : Prop :=
  1 ≤ i ∧ i ≤ x.L.length ∧ x.L.take 1 = [0x22#8] ∧ 0x0A#8 ∉ x.L.take i ∧
  ConLeche.Json.StrChars (bytesU ((x.L.drop 1).take (i - 1))) cs ∧ (∀ c ∈ cs, IsLetter c) ∧ cs.length ≤ 15

/-- The registers of the decode loop. -/
def DecRegs (x : Args) (cs : List Char) (j : Nat) (s : MachineData) : Prop :=
  s.regs.rdi.toBitVec = x.p + BitVec.ofNat 64 j ∧ s.regs.rsi.toBitVec = x.rs ∧
  s.regs.rcx.toBitVec = BitVec.ofNat 64 cs.length ∧
  s.regs.r8.toBitVec.toNat * 2 ^ 64 + s.regs.rax.toBitVec.toNat = packNat cs

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "pi_key" | .next _ _ => "pi_key__next" | .char _ _ _ _ => "pi_key__char"
    | .scan _ _ => "pi_key__scan"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        keyC.args x s ∧ keyC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .next i cs => fun s => Common x t s ∧ DecInv x i cs ∧ DecRegs x cs i s
    | .char i j cs v => fun s => Common x t s ∧ DecInv x i cs ∧ DecRegs x cs j s ∧ cs.length < 15 ∧
        i < j ∧ j ≤ x.L.length ∧ s.regs.r9.toBitVec = BitVec.ofNat 64 v ∧ v < 256 ∧
        (IsLetterN v → 0x0A#8 ∉ (x.L.drop i).take (j - i) ∧
          ConLeche.Json.StrChar (bytesU ((x.L.drop i).take (j - i))) (Char.ofNat v))
    | .scan n cs => fun s => Common x t s ∧ 1 ≤ n ∧ n ≤ x.L.length ∧ 0x0A#8 ∉ x.L.take n ∧
        ConLeche.Json.StringText (bytesU (x.L.take n)) (String.ofList cs) ∧ (∀ c ∈ cs, IsLetter c) ∧
        cs.length ≤ 15 ∧ s.regs.r11.toBitVec = x.p + BitVec.ofNat 64 n ∧
        s.regs.r10.toBitVec.toNat ≤ x.m ∧
        s.regs.rsi.toBitVec = x.rs + BitVec.ofNat 64 (32 * s.regs.r10.toBitVec.toNat) ∧
        s.regs.r8.toBitVec.toNat * 2 ^ 64 + s.regs.rax.toBitVec.toNat = PACK cs ∧
        ∀ j < s.regs.r10.toBitVec.toNat, rowPack x.W j ≠ PACK cs
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (keyC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 * x.L.length + x.m + 10
    | .next i _ => fun _ => 2 * (x.L.length - i) + x.m + 3
    | .char _ j _ _ => fun _ => 2 * (x.L.length - j) + x.m + 4
    | .scan _ _ => fun s => x.m - s.regs.r10.toBitVec.toNat

omit [XHost] in
theorem rdw_at {Q F : SepProp} {a : BitVec 64} {W : List (BitVec 64)} (j : Nat)
    (h : Q ⊢ (a ↦₆₄ᵣ* W) ∗ F) (hj : j < W.length) {addr : BitVec 64}
    (haddr : addr = a + BitVec.ofNat 64 (8 * j)) :
    X86WP.MemRd (SepProp.Satisfies Q) addr .W64 (W.getD j 0#64) := by
  rw [ConLecheX86.WordArrays.wordsRO_split a W j hj, ConLecheX86.WordArrays.ofNat_mul8,
    SepProp.sepConj_assoc, SepProp.sepConj_assoc, SepProp.sepConj_left_comm] at h
  exact haddr ▸ MemRd.of_pts64RO h

omit [XHost] in
/-- No LF among the first `i` bytes, a LF at `e`, 7 bytes after it: 8 bytes from `i` on are there. -/
theorem lf_bound {L : List (BitVec 8)} {e i : Nat} (he : L[e]? = some 0x0A#8) (hlen : e + 8 ≤ L.length)
    (hno : 0x0A#8 ∉ L.take i) : i + 8 ≤ L.length := by
  rcases Nat.lt_or_ge e i with h | h
  · exfalso; apply hno
    rw [List.mem_iff_getElem?]
    exact ⟨e, by rw [List.getElem?_take, if_pos h, he]⟩
  · omega

omit [XHost] in
theorem addr_off (p : BitVec 64) (i c : Nat) :
    p + BitVec.ofNat 64 i + BitVec.ofNat 64 c = p + BitVec.ofNat 64 (i + c) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem key_rej {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64} {A B : SepProp}
    (hm : st.dmem ⊨ A ∗ B ∗ keyC.pre x t.noMem ∗ R)
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st)
    (ha : a = Kraken.Labels.label! "cl_decline" ∨ a = Kraken.Labels.label! "cl_reject" ∨
      a = Kraken.Labels.label! "cl_exhausted" := by
      first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr rfl)) :
    keyC.Outcome 0 x R ra t ⟨st, a⟩ := by
  refine Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, ?_⟩
  rw [← SepProp.sepConj_assoc, ← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

theorem key_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : KeyRes x st.regs.rax.toBitVec st.regs.rdx.toBitVec)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
      (keyC.pre x t.noMem ∗ R)) :
    keyC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  simp only [keyC, BitVec.sub_zero] at hm ⊢
  exact SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

omit [XHost] in
theorem off_toNat' {p : BitVec 64} {j : Nat} (hj : j < 2 ^ 64) :
    (p + BitVec.ofNat 64 j - p).toNat = j := by
  rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj]

/-- A readable span from the cursor on, from the contract's access fact. -/
theorem rd_from {p a : BitVec 64} {N j : Nat} (h : X86WP.RdOK p N) (ha : a = p + BitVec.ofNat 64 j)
    (hj : j ≤ N) (hj64 : j < 2 ^ 64) : X86WP.RdOK a (N - j) := by
  subst ha
  apply h.within
  rw [off_toNat' hj64]; omega

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) : (cuts x R ra t).Region (keyC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, ⟨⟨e, he, hlen⟩, hL64⟩, hsi, hdx, hm31, hW⟩, hacc, hrS⟩ := hpre
  simp only [keyC] at hmem
  have r0 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ memRegion s.regs.rsp.toBitVec 0 ∗
      keyC.pre x t.noMem ∗ R) (addr := s.regs.rdi.toBitVec) 0 .W8 (by simp only [keyC]; xent)
    (by simp only [Width.bytes]; omega) (by rw [hdi]; simp)
  rw [show Width.W8.bytes = 1 from rfl, load8 x.L 0 (by omega)] at r0
  generalize hb0 : x.L.getD 0 0#8 = b0 at r0
  have hrd : X86WP.RdOK s.regs.rdi.toBitVec x.L.length := hdi ▸ hacc.1
  xrun hk
  · xend; exact key_rej hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  · rename_i hq0 _ _ _
    xcut (.next 1 [])
    · refine ⟨⟨hsp, hsaved, hdf, hkept, ⟨⟨e, he, hlen⟩, hL64⟩, hdx, hm31, hW, hacc, hrS⟩,
        ⟨Nat.le_refl 1, by omega, ?_, ?_, ?_, by simp, by simp⟩, ⟨?_, hsi, ?_, ?_⟩⟩
      · have := take_one_drop x.L 0 (by omega)
        rwa [List.drop_zero, hb0, hq0] at this
      · have := take_one_drop x.L 0 (by omega)
        rw [List.drop_zero, hb0, hq0] at this
        rw [this]; decide
      · exact ConLeche.Json.StrChars.nil
      · show s.regs.rdi.toBitVec + 1#64 = _
        rw [hdi]
      · rfl
      · show (0#64 : BitVec 64).toNat * 2 ^ 64 + (0#64 : BitVec 64).toNat = packNat []
        simp [packNat]
    · exact hm
    · omega

theorem r_next {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (i : Nat) (cs : List Char) :
    (cuts x R ra t).Region (keyC.Outcome 0 x R ra t) (.next i cs) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, ⟨⟨e, he, hlen⟩, hL64⟩, hdx, hm31, hW, hacc, hrS⟩,
    ⟨hi1, hiL, hq, hnolf, hsc, hlet, hcs15⟩, hdi, hsi, hcx, hpk⟩ := hpre
  simp only [keyC] at hmem
  have hi8 := lf_bound he hlen hnolf
  have r0 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ memRegion s.regs.rsp.toBitVec 0 ∗
      keyC.pre x t.noMem ∗ R) (addr := s.regs.rdi.toBitVec) i .W8 (by simp only [keyC]; xent)
    (by simp only [Width.bytes]; omega) hdi
  have r1 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ memRegion s.regs.rsp.toBitVec 0 ∗
      keyC.pre x t.noMem ∗ R) (addr := s.regs.rdi.toBitVec + 1#64) (i + 1) .W8 (by simp only [keyC]; xent)
    (by simp only [Width.bytes]; omega) (by rw [hdi]; exact addr_off _ _ 1)
  have r2 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ memRegion s.regs.rsp.toBitVec 0 ∗
      keyC.pre x t.noMem ∗ R) (addr := s.regs.rdi.toBitVec + 2#64) (i + 2) .W8 (by simp only [keyC]; xent)
    (by simp only [Width.bytes]; omega) (by rw [hdi]; exact addr_off _ _ 2)
  have r3 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ memRegion s.regs.rsp.toBitVec 0 ∗
      keyC.pre x t.noMem ∗ R) (addr := s.regs.rdi.toBitVec + 3#64) (i + 3) .W8 (by simp only [keyC]; xent)
    (by simp only [Width.bytes]; omega) (by rw [hdi]; exact addr_off _ _ 3)
  have r4 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ memRegion s.regs.rsp.toBitVec 0 ∗
      keyC.pre x t.noMem ∗ R) (addr := s.regs.rdi.toBitVec + 4#64) (i + 4) .W8 (by simp only [keyC]; xent)
    (by simp only [Width.bytes]; omega) (by rw [hdi]; exact addr_off _ _ 4)
  have r5 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ memRegion s.regs.rsp.toBitVec 0 ∗
      keyC.pre x t.noMem ∗ R) (addr := s.regs.rdi.toBitVec + 5#64) (i + 5) .W8 (by simp only [keyC]; xent)
    (by simp only [Width.bytes]; omega) (by rw [hdi]; exact addr_off _ _ 5)
  rw [show Width.W8.bytes = 1 from rfl, load8 x.L i (by omega)] at r0
  rw [show Width.W8.bytes = 1 from rfl, load8 x.L (i + 1) (by omega)] at r1
  rw [show Width.W8.bytes = 1 from rfl, load8 x.L (i + 2) (by omega)] at r2
  rw [show Width.W8.bytes = 1 from rfl, load8 x.L (i + 3) (by omega)] at r3
  rw [show Width.W8.bytes = 1 from rfl, load8 x.L (i + 4) (by omega)] at r4
  rw [show Width.W8.bytes = 1 from rfl, load8 x.L (i + 5) (by omega)] at r5
  generalize hb0 : x.L.getD i 0#8 = b0 at r0
  generalize hb1 : x.L.getD (i + 1) 0#8 = b1 at r1
  generalize hb2 : x.L.getD (i + 2) 0#8 = b2 at r2
  generalize hb3 : x.L.getD (i + 3) 0#8 = b3 at r3
  generalize hb4 : x.L.getD (i + 4) 0#8 = b4 at r4
  generalize hb5 : x.L.getD (i + 5) 0#8 = b5 at r5
  have hhi := hi_lt hpk hcs15 hlet
  have hrd : X86WP.RdOK s.regs.rdi.toBitVec (x.L.length - i) := rd_from hacc.1 hdi hiL (by omega)
  xrun hk
  · xend; exact key_rej hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  ·
    rename_i hq0 hlt hb92
    rw [q34] at hq0
    rw [hcx, ult15_all _ (by omega)] at hlt
    simp only [decide_eq_false_iff_not, decide_eq_true_eq] at hq0 hlt
    xcut (.char i (i + 1) cs b0.toNat)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, ⟨⟨e, he, hlen⟩, hL64⟩, hdx, hm31, hW, hacc, hrS⟩,
        ⟨hi1, hiL, hq, hnolf, hsc, hlet, hcs15⟩, ⟨?_, hsi, hcx, hpk⟩, hlt, by omega, by omega,
        sw64_sw32 b0, b0.isLt, fun hL => ?_⟩
      · show s.regs.rdi.toBitVec + 1#64 = _
        rw [hdi]; exact addr_off _ _ _
      · rw [show i + 1 - i = 1 by omega, take_one_drop _ _ (by omega), hb0]
        exact letter_char b0 hL
    · exact hm
    · omega
  ·
    rename_i hq0 _ _ _ _
    have hq0 := e_sw32 b0 (by omega) hq0
    xcut (.scan (i + 1) cs)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, ⟨⟨e, he, hlen⟩, hL64⟩, hdx, hm31, hW, hacc, hrS⟩, trivial,
        show i + 1 ≤ x.L.length by omega,
        nolf_quote x.L i (by omega) hnolf (by rw [hb0]; exact hq0),
        key_text x.L i cs hi1 (by omega) hq (by rw [hb0]; exact hq0) hsc, hlet, hcs15, ?_, ?_, ?_, ?_, ?_⟩
      · show s.regs.rdi.toBitVec + 1#64 = _
        rw [hdi]; exact addr_off _ _ _
      · exact Nat.zero_le _
      · exact hsi
      · rw [pack_end _ _ hhi (by rw [hcx, BitVec.toNat_ofNat]; omega), hcx, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show cs.length < 2 ^ 64 by omega)]
        unfold PACK
        rw [← hpk, show (18446744073709551616 : Nat) = 2 ^ 64 from rfl,
          show (2 : Nat) ^ 120 = 2 ^ 56 * 2 ^ 64 from by rw [← Nat.pow_add], Nat.add_mul, Nat.mul_assoc,
          Nat.add_assoc]
      · exact fun j hj => absurd hj (Nat.not_lt_zero _)
    · exact hm
    · omega
  · xend; exact key_rej hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  · xend; exact key_rej hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  · xend; exact key_rej hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  · xend; exact key_rej hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  · xend; exact key_rej hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  ·
    rename_i hq0 hlt h92 h117 h48a h48b hhx hlo _ _ _
    rw [hcx, ult15_all _ (by omega)] at hlt
    simp only [decide_eq_true_eq] at hlt
    have h0 := e_sw32 b0 (by omega) h92
    obtain ⟨ehi, vhi, ahi, nhi⟩ := hex_hi b4 hhx
    obtain ⟨elo, vlo, alo, nlo⟩ := hex_lo_digit b5 hlo
    xcut (.char i (i + 6) cs ((b4.toNat - 48) * 16 + (b5.toNat - 48)))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, ⟨⟨e, he, hlen⟩, hL64⟩, hdx, hm31, hW, hacc, hrS⟩,
        ⟨hi1, hiL, hq, hnolf, hsc, hlet, hcs15⟩, ⟨?_, hsi, hcx, hpk⟩, hlt, by omega, by omega,
        ?_, by omega, fun _ => ?_⟩
      · show s.regs.rdi.toBitVec + 6#64 = _
        rw [hdi]; exact addr_off _ _ _
      · show BitVec.setWidth 64 ((BitVec.setWidth 32 b4 - 48#32) <<< 4 ||| BitVec.setWidth 32 b5 - 48#32) = _
        rw [ehi, elo]; exact hex_r9 _ _ ahi alo
      · rw [show i + 6 - i = 6 by omega, take_six_drop _ _ (by omega), hb0, hb1, hb2, hb3, hb4, hb5]
        exact esc_char b0 b1 b2 b3 b4 b5 h0 h117 h48a h48b _ _ ahi alo vhi vlo nhi nlo
    · exact hm
    · omega
  ·
    rename_i hq0 hlt h92 h117 h48a h48b hhx _ _ h5 _ _ _
    rw [hcx, ult15_all _ (by omega)] at hlt
    simp only [decide_eq_true_eq] at hlt
    have h0 := e_sw32 b0 (by omega) h92
    obtain ⟨ehi, vhi, ahi, nhi⟩ := hex_hi b4 hhx
    obtain ⟨elo, vlo, alo, nlo⟩ := hex_lo_letter b5 h5
    xcut (.char i (i + 6) cs ((b4.toNat - 48) * 16 + ((b5.toNat ||| 32) - 87)))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, ⟨⟨e, he, hlen⟩, hL64⟩, hdx, hm31, hW, hacc, hrS⟩,
        ⟨hi1, hiL, hq, hnolf, hsc, hlet, hcs15⟩, ⟨?_, hsi, hcx, hpk⟩, hlt, by omega, by omega,
        ?_, by omega, fun _ => ?_⟩
      · show s.regs.rdi.toBitVec + 6#64 = _
        rw [hdi]; exact addr_off _ _ _
      · show BitVec.setWidth 64 ((BitVec.setWidth 32 b4 - 48#32) <<< 4 ||| BitVec.setWidth 32
          (BitVec.setWidth 64 ((BitVec.setWidth 32 b5 ||| 32#32) - 97#32) + 10#64)) = _
        rw [ehi, elo]; exact hex_r9 _ _ ahi alo
      · rw [show i + 6 - i = 6 by omega, take_six_drop _ _ (by omega), hb0, hb1, hb2, hb3, hb4, hb5]
        exact esc_char b0 b1 b2 b3 b4 b5 h0 h117 h48a h48b _ _ ahi alo vhi vlo nhi nlo
    · exact hm
    · omega

theorem r_char {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (i j : Nat) (cs : List Char) (v : Nat) :
    (cuts x R ra t).Region (keyC.Outcome 0 x R ra t) (.char i j cs v) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, ⟨⟨e, he, hlen⟩, hL64⟩, hdx, hm31, hW, hacc, hrS⟩,
    ⟨hi1, hiL, hq, hnolf, hsc, hlet, hcs15⟩, ⟨hdi, hsi, hcx, hpk⟩, hlt, hij, hjL, hr9, hv, hchar⟩ := hpre
  have hhi := hi_lt hpk hcs15 hlet
  xrun hk
  · xend; exact key_rej hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  · rename_i hL _ _ _ _ _ _ _ _
    rw [hr9, sw32_ofNat64 _ (by omega), letter_test v hv] at hL
    obtain ⟨hnl, hsch⟩ := hchar hL
    obtain ⟨hcv, -, -, -, -⟩ := letter_facts_all v hv hL
    xcut (.next j (cs ++ [Char.ofNat v]))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, ⟨⟨e, he, hlen⟩, hL64⟩, hdx, hm31, hW, hacc, hrS⟩,
        ⟨by omega, hjL, hq, nolf_app x.L (by omega) hnolf hnl, ?_, ?_, ?_⟩, ⟨hdi, hsi, ?_, ?_⟩⟩
      · rw [body_snoc _ hi1 (by omega), bytesU_append]
        exact strChars_snoc hsc hsch
      · intro c hc
        rcases List.mem_append.1 hc with hc | hc
        · exact hlet c hc
        · rw [List.mem_singleton] at hc
          subst hc
          unfold IsLetter; rw [hcv]; exact hL
      · simp only [List.length_append, List.length_singleton]; omega
      · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec + 1#32) = _
        rw [hcx, inc32 _ (by omega), List.length_append, List.length_singleton]
      · show (s.regs.r8.toBitVec <<< 8 ||| s.regs.rax.toBitVec >>> 56).toNat * 2 ^ 64 +
          (s.regs.rax.toBitVec <<< 8 ||| s.regs.r9.toBitVec).toNat = _
        rw [hr9, pack_step _ _ v hv hhi, hpk, packNat_snoc, hcv]
    · exact hm
    · omega

theorem r_scan {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (n : Nat) (cs : List Char) :
    (cuts x R ra t).Region (keyC.Outcome 0 x R ra t) (.scan n cs) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, ⟨⟨e, he, hlen⟩, hL64⟩, hdx, hm31, hW, hacc, hrS⟩, hn1, hnL, hnolf, htxt, hlet, hcs15,
    hr11, hr10, hsi, hpk, hnone⟩ := hpre
  simp only [keyC] at hmem
  xrun hk
  · xend; exact key_rej hm hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
  · rename_i hlt
    rw [sw32_ult] at hlt
    simp only [decide_eq_true_eq] at hlt
    have hr : s.regs.r10.toBitVec.toNat < x.m := by omega
    have w0 := rdw_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ memRegion s.regs.rsp.toBitVec 0 ∗
        keyC.pre x t.noMem ∗ R) (addr := s.regs.rsi.toBitVec) (4 * s.regs.r10.toBitVec.toNat)
      (by simp only [keyC]; xent) (by omega) (by rw [hsi]; congr 2; omega)
    have w1 := rdw_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ memRegion s.regs.rsp.toBitVec 0 ∗
        keyC.pre x t.noMem ∗ R) (addr := s.regs.rsi.toBitVec + 8#64) (4 * s.regs.r10.toBitVec.toNat + 1)
      (by simp only [keyC]; xent) (by omega)
      (by rw [hsi, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega)
    have hr1 := inc32' _ (show s.regs.r10.toBitVec.toNat < 2 ^ 31 by omega)
    have hrs : X86WP.RdOK s.regs.rsi.toBitVec (8 * x.W.length - 32 * s.regs.r10.toBitVec.toNat) :=
      rd_from hacc.2 hsi (by omega) (by omega)
    have hrs16 : X86WP.RdOK s.regs.rsi.toBitVec 16 := hrs.sub 0 16 (by omega) |>.within (by simp)
    xrun hk
    ·
      rename_i hne
      have hne : ¬ s.regs.rax.toBitVec = x.W.getD (4 * s.regs.r10.toBitVec.toNat) 0#64 := by simpa using hne
      xcut (.scan n cs)
      · refine ⟨⟨hsp, hsaved, hdf, hkept, ⟨⟨e, he, hlen⟩, hL64⟩, hdx, hm31, hW, hacc, hrS⟩, hn1, hnL, hnolf, htxt, hlet,
          hcs15, hr11, ?_, ?_, hpk, ?_⟩
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r10.toBitVec + 1#32)).toNat ≤ x.m
          omega
        · show s.regs.rsi.toBitVec + 32#64 =
            x.rs + BitVec.ofNat 64 (32 * (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r10.toBitVec + 1#32)).toNat)
          rw [hr1, hsi, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
          congr 2
        · show ∀ j < (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r10.toBitVec + 1#32)).toNat,
            rowPack x.W j ≠ PACK cs
          rw [hr1]
          intro j hj heq
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
          · exact hnone j hj heq
          · subst hj
            unfold rowPack at heq
            have hs := row_split (lo := s.regs.rax.toBitVec) (hi := s.regs.r8.toBitVec)
              (a := x.W.getD (4 * s.regs.r10.toBitVec.toNat) 0#64)
              (b := x.W.getD (4 * s.regs.r10.toBitVec.toNat + 1) 0#64) (by omega)
            exact hne hs.1.symm
      · exact hm
      · show x.m - (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r10.toBitVec + 1#32)).toNat <
          x.m - s.regs.r10.toBitVec.toNat
        omega
    ·
      rename_i hlo hhi
      xend
      rw [hsp] at hm
      refine key_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
      refine ⟨n, cs, s.regs.r10.toBitVec.toNat, hr11, sw64_sw32' _ (by omega), hr, hnL, hnolf, htxt, hlet,
        hcs15, ?_⟩
      unfold rowPack
      rw [← hlo, ← hhi, ← hpk]
      omega
    ·
      rename_i hlo hne
      have hne : ¬ s.regs.r8.toBitVec = x.W.getD (4 * s.regs.r10.toBitVec.toNat + 1) 0#64 := by simpa using hne
      xcut (.scan n cs)
      · refine ⟨⟨hsp, hsaved, hdf, hkept, ⟨⟨e, he, hlen⟩, hL64⟩, hdx, hm31, hW, hacc, hrS⟩, hn1, hnL, hnolf, htxt, hlet,
          hcs15, hr11, ?_, ?_, hpk, ?_⟩
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r10.toBitVec + 1#32)).toNat ≤ x.m
          omega
        · show s.regs.rsi.toBitVec + 32#64 =
            x.rs + BitVec.ofNat 64 (32 * (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r10.toBitVec + 1#32)).toNat)
          rw [hr1, hsi, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
          congr 2
        · show ∀ j < (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r10.toBitVec + 1#32)).toNat,
            rowPack x.W j ≠ PACK cs
          rw [hr1]
          intro j hj heq
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
          · exact hnone j hj heq
          · subst hj
            unfold rowPack at heq
            have hs := row_split (lo := s.regs.rax.toBitVec) (hi := s.regs.r8.toBitVec)
              (a := x.W.getD (4 * s.regs.r10.toBitVec.toNat) 0#64)
              (b := x.W.getD (4 * s.regs.r10.toBitVec.toNat + 1) 0#64) (by omega)
            exact hne hs.2.symm
      · exact hm
      · show x.m - (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r10.toBitVec + 1#32)).toNat <
          x.m - s.regs.r10.toBitVec.toNat
        omega

/-- **`pi_key` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem piKey_meets_code {k : Nat} (hk : XInfixAt code k) :
    keyC.Meets 0 (Kraken.Labels.label! "pi_key") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun
      | .entry => r_entry hk x R ra t
      | .next i cs => r_next hk x R ra t i cs
      | .char i j cs v => r_char hk x R ra t i j cs v
      | .scan n cs => r_scan hk x R ra t n cs)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩ hmem

end ConLecheX86.Prove.F1.Key
