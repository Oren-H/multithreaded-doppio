import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import X86WP.Heap.Store
import ConLecheX86.Prove.F1.DeclView
import ConLecheX86Text.F9A2
import ConLecheX86.M1.LinkHC
import ConLecheX86.M4a.Env
import ConLeche.Kernel.Basis

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.F9.PinLinkOk

open ConLecheX86.Prove.F1.Decl (u32At LpsAt)

/-! ## The code -/

def b0 : Program := ⸨prog|
pin_link_ok:
  movl (%rdi), %eax
  cmpl 12(%rcx), %eax
  jne pin_link_ok__no
  movl 12(%rdx), %r8d
  movl (%rsi), %r9d
  cmpq %r8, %r9
  cmovbq %r9, %r8
  xorl %r10d, %r10d⸩

def b1 : Program := ⸨prog|
pin_link_ok__i:
  cmpq %rax, %r10
  je pin_link_ok__yes
  movl 16(%rcx,%r10,4), %r11d
  xorl %r9d, %r9d⸩

def b2 : Program := ⸨prog|
pin_link_ok__s:
  cmpq %r8, %r9
  je pin_link_ok__snone
  cmpl 16(%rdx,%r9,4), %r11d
  je pin_link_ok__sfound
  addq $1, %r9
  jmp pin_link_ok__s⸩

def b3 : Program := ⸨prog|
pin_link_ok__sfound:
  movl 4(%rsi,%r9,4), %r11d⸩

def b4 : Program := ⸨prog|
pin_link_ok__snone:
  cmpl 4(%rdi,%r10,4), %r11d
  jne pin_link_ok__no
  addq $1, %r10
  jmp pin_link_ok__i⸩

def b5 : Program := ⸨prog|
pin_link_ok__yes:
  movl $1, %eax
  retq⸩

def b6 : Program := ⸨prog|
pin_link_ok__no:
  xorl %eax, %eax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6

/-- The directives of the file `pin_list_ok.s` before `pin_link_ok` (the function `pin_list_ok`). -/
def textPre : Program := ConLecheX86.Text.F9A2.fn.pin_list_ok.take 221

/-- The directives of the file after `pin_link_ok` (the function `blk_member`). -/
def textPost : Program := ConLecheX86.Text.F9A2.fn.pin_list_ok.drop (221 + code.length)

set_option maxRecDepth 8192 in
/-- **The hand-written blocks are inside the reader's reading of the pinned text**: the reading is `textPre ++ code ++ textPost`. -/
theorem code_in_text : ConLecheX86.Text.F9A2.fn.pin_list_ok = textPre ++ (code ++ textPost) := by rfl

/-- `b` is the address of word `o` of the word list at `a` (a structure, so that the search's `assumption` never
unfolds it into another fact). -/
structure LAt (b a : BitVec 64) (o : Nat) : Prop where
  eq : b = a + BitVec.ofNat 64 (8 * o)

/-- `b` is the address of slot `o` of the u32 list at `a`. -/
structure HAt (b a : BitVec 64) (o : Nat) : Prop where
  eq : b = a + BitVec.ofNat 64 (4 * o)

/-- `e` is `b + c` (the operand `c(%b)`, normalised). -/
def DispForm (e b : BitVec 64) (c : Nat) : Prop := e = b + BitVec.ofNat 64 c

@[xside] theorem DispForm.intro (b : BitVec 64) (c : Nat) : DispForm (b + BitVec.ofNat 64 c) b c := rfl

theorem u32At_def (ws : List (BitVec 64)) (o j : Nat) :
    u32At ws o j = (ws.getD (o + j / 2) 0#64).toNat / 2 ^ (32 * (j % 2)) % 2 ^ 32 := rfl

theorem u32_lt (ws : List (BitVec 64)) (o j : Nat) : u32At ws o j < 2 ^ 32 := by
  rw [u32At_def]; exact Nat.mod_lt _ (by decide)

/-- The u32 at index `j` of the list at word `o` is the half `j % 2` of word `o + j / 2`. -/
theorem u32_word (ws : List (BitVec 64)) (o j : Nat) :
    ((ws.getD (o + j / 2) 0#64 >>> (8 * (4 * (j % 2)))).setWidth 32) = BitVec.ofNat 32 (u32At ws o j) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [u32At_def]
  rw [show 8 * (4 * (j % 2)) = 32 * (j % 2) by omega, Nat.mod_mod]

theorem lat_addr {a b idx : BitVec 64} {o c : Nat} (hb : LAt b a o) (hc : c % 4 = 0) :
    b + idx * BitVec.ofNat 64 4 + BitVec.ofNat 64 c =
      a + BitVec.ofNat 64 (8 * (o + (idx.toNat + c / 4) / 2)) +
        BitVec.ofNat 64 (4 * ((idx.toNat + c / 4) % 2)) := by
  have hb := hb.eq; subst hb
  apply BitVec.eq_of_toNat_eq
  have := idx.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem lat_addr0 {a b : BitVec 64} {o : Nat} (hb : LAt b a o) :
    b = a + BitVec.ofNat 64 (8 * (o + 0 / 2)) + BitVec.ofNat 64 (4 * (0 % 2)) := by
  have hb := hb.eq; subst hb
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- `movl c(%b,%idx,4)` with `b` at word `o` of a word list: the u32 at index `idx + c / 4` of the list there. -/
@[xside] theorem MemRd.of_lat_ix {P F : SepProp} {a b idx ea e : BitVec 64} {ws : List (BitVec 64)} {o c j : Nat}
    (hk : ea = e) (hf : IxForm e b idx 4 c) (hb : LAt b a o) (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hc : c % 4 = 0)
    (hj : idx.toNat + c / 4 = j) (hjb : o + j / 2 < ws.length) :
    X86WP.MemRd (SepProp.Satisfies P) ea .W32 (BitVec.ofNat 32 (u32At ws o j)) := by
  rw [show ea = b + idx * BitVec.ofNat 64 4 + BitVec.ofNat 64 c from hk.trans hf]; subst hj
  rw [lat_addr hb hc, ← u32_word]
  exact MemRd.of_words64_word h (by have : Width.W32.bytes = 4 := rfl; omega) hjb

/-- `movl (%b)` with `b` at word `o` of a word list: the count of the list there. -/
@[xside] theorem MemRd.of_lat_base {P F : SepProp} {a ea e : BitVec 64} {ws : List (BitVec 64)} {o : Nat}
    (hk : ea = e) (hb : LAt e a o) (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hjb : o < ws.length) :
    X86WP.MemRd (SepProp.Satisfies P) ea .W32 (BitVec.ofNat 32 (u32At ws o 0)) := by
  subst hk
  rw [lat_addr0 hb, ← u32_word]
  exact MemRd.of_words64_word h (by have : Width.W32.bytes = 4 := rfl; omega) (by omega)

theorem hat_addr {a b idx : BitVec 64} {o c : Nat} (hb : HAt b a o) (hc : c % 4 = 0) :
    b + idx * BitVec.ofNat 64 4 + BitVec.ofNat 64 c = a + BitVec.ofNat 64 (4 * (o + (idx.toNat + c / 4))) := by
  have hb := hb.eq; subst hb
  apply BitVec.eq_of_toNat_eq
  have := idx.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem hat_disp {a b : BitVec 64} {o c : Nat} (hb : HAt b a o) (hc : c % 4 = 0) :
    b + BitVec.ofNat 64 c = a + BitVec.ofNat 64 (4 * (o + c / 4)) := by
  have hb := hb.eq; subst hb
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- `movl c(%b,%idx,4)` with `b` at slot `o` of a u32 list: slot `o + idx + c / 4`. -/
@[xside] theorem MemRd.of_hat_ix {P F : SepProp} {a b idx ea e : BitVec 64} {vs : List (BitVec 32)} {o c j : Nat}
    (hk : ea = e) (hf : IxForm e b idx 4 c) (hb : HAt b a o) (h : P ⊢ (a ↦₃₂* vs) ∗ F) (hc : c % 4 = 0)
    (hj : o + (idx.toNat + c / 4) = j) (hjb : j < vs.length) :
    X86WP.MemRd (SepProp.Satisfies P) ea .W32 (vs.getD j 0#32) := by
  rw [show ea = b + idx * BitVec.ofNat 64 4 + BitVec.ofNat 64 c from hk.trans hf]; subst hj
  rw [hat_addr hb hc]
  rw [WordList.words32_cell a vs _ hjb, SepProp.sepConj_assoc] at h
  exact MemRd.of_pts32 h

/-- `movl c(%b)` with `b` at slot `o` of a u32 list: slot `o + c / 4`. -/
@[xside] theorem MemRd.of_hat_disp {P F : SepProp} {a b ea e : BitVec 64} {vs : List (BitVec 32)} {o c j : Nat}
    (hk : ea = e) (hf : DispForm e b c) (hb : HAt b a o) (h : P ⊢ (a ↦₃₂* vs) ∗ F) (hc : c % 4 = 0)
    (hj : o + c / 4 = j) (hjb : j < vs.length) :
    X86WP.MemRd (SepProp.Satisfies P) ea .W32 (vs.getD j 0#32) := by
  subst hk; simp only [DispForm] at hf; subst hf; subst hj
  rw [hat_disp hb hc]
  rw [WordList.words32_cell a vs _ hjb, SepProp.sepConj_assoc] at h
  exact MemRd.of_pts32 h

/-! ## The machine function (what the text computes, on the u32 values as numbers) -/

def substM : List Nat → List Nat → Nat → Nat
  | k :: ks, v :: vs, x => if k = x then v else substM ks vs x
  | _, _, x => x

def linkM (cs rs rps cps : List Nat) : Bool :=
  cs.length == cps.length && (List.range cs.length).all fun i => cs.getD i 0 == substM rps rs (cps.getD i 0)

theorem linkM_true {cs rs rps cps : List Nat} :
    linkM cs rs rps cps = true ↔
      cs.length = cps.length ∧ ∀ i, i < cs.length → cs.getD i 0 = substM rps rs (cps.getD i 0) := by
  simp [linkM, List.all_eq_true, List.mem_range]

/-- A prefix without `x` is skipped. -/
theorem substM_drop : ∀ (m : Nat) (rps rs : List Nat) (x : Nat), m ≤ rps.length → m ≤ rs.length →
    (∀ e, e < m → rps.getD e 0 ≠ x) → substM rps rs x = substM (rps.drop m) (rs.drop m) x
  | 0, _, _, _, _, _, _ => rfl
  | m + 1, k :: ks, v :: vs, x, h1, h2, hne => by
    have hk : k ≠ x := hne 0 (by omega)
    simp only [substM, hk, ↓reduceIte, List.drop_succ_cons]
    exact substM_drop m ks vs x (by simp at h1; omega) (by simp at h2; omega)
      (fun e he => hne (e + 1) (by omega))
  | _ + 1, [], _, _, h1, _, _ => by simp at h1
  | _ + 1, _ :: _, [], _, _, h2, _ => by simp at h2

/-- The scan reached `min |rps| |rs|` without a hit: `x` stays. -/
theorem substM_none {rps rs : List Nat} {x m : Nat} (hm : m = min rps.length rs.length)
    (hne : ∀ e, e < m → rps.getD e 0 ≠ x) : substM rps rs x = x := by
  rw [substM_drop m rps rs x (by omega) (by omega) hne]
  rcases Nat.le_total rps.length rs.length with h | h
  · rw [List.drop_eq_nil_of_le (show rps.length ≤ m by omega)]; simp [substM]
  · rw [List.drop_eq_nil_of_le (as := rs) (show rs.length ≤ m by omega)]
    cases rps.drop m <;> simp [substM]

/-- The scan's first hit at `m`: `rs[m]`. -/
theorem substM_hit {rps rs : List Nat} {x m : Nat} (h1 : m < rps.length) (h2 : m < rs.length)
    (hne : ∀ e, e < m → rps.getD e 0 ≠ x) (hx : rps.getD m 0 = x) : substM rps rs x = rs.getD m 0 := by
  rw [substM_drop m rps rs x (by omega) (by omega) hne, List.drop_eq_getElem_cons h1,
    List.drop_eq_getElem_cons h2]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at hx
  simp [substM, hx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-! ## The pin records' level-parameter lists in the H area -/

def PinLpsAt (hs : List (BitVec 32)) (b : Nat) (l : List Nat) : Prop :=
  b + 4 + l.length ≤ hs.length ∧ (hs.getD (b + 3) 0#32).toNat = l.length ∧
    ∀ i (hi : i < l.length), (hs.getD (b + 4 + i) 0#32).toNat = l[i]

/-- A level-parameter list of a word list below `top` is one below its length. -/
theorem LpsAt.widen {ws : List (BitVec 64)} {top o : Nat} {l : List Nat} (h : LpsAt ws top o l)
    (ht : top ≤ ws.length) : LpsAt ws ws.length o l :=
  ⟨by have := h.1; omega, h.2.1, h.2.2⟩

/-! ## The contract -/

/-- The ghost values of a call: the word list holding `C` and `R` (base, words, the words of the two lists), the H
area (state block `S`, cells, the slots of the two pin records), and the four lists of u32 handles. -/
structure Args where
  lb : BitVec 64
  lw : List (BitVec 64)
  oC : Nat
  oR : Nat
  S : BitVec 64
  hs : List (BitVec 32)
  bR : Nat
  bC : Nat
  cs : List Nat
  rs : List Nat
  rps : List Nat
  cps : List Nat

/-- The caller-saved registers `pin_link_ok` does not write (it writes `rax r8-r11` and the flags only). -/
def Untouched (t s : MachineData) : Prop :=
  s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.rcx = t.regs.rcx

/-- **The contract of `pin_link_ok`** (System V: rdi `C`, rsi `R`, rdx `Rp`, rcx `Cp`). Leaf, no stack beyond the
return cell. The memory (the word list and the H area) is held and given back unchanged. -/
def pinLinkOkC [XHost] : Contract Args where
  pre x _ := (x.lb ↦₆₄* x.lw) ∗ ((x.S + 8192#64) ↦₃₂* x.hs)
  args x t := t.regs.rdi.toBitVec = x.lb + BitVec.ofNat 64 (8 * x.oC) ∧
    t.regs.rsi.toBitVec = x.lb + BitVec.ofNat 64 (8 * x.oR) ∧
    t.regs.rdx.toBitVec = x.S + 8192#64 + BitVec.ofNat 64 (4 * x.bR) ∧
    t.regs.rcx.toBitVec = x.S + 8192#64 + BitVec.ofNat 64 (4 * x.bC) ∧
    LpsAt x.lw x.lw.length x.oC x.cs ∧ LpsAt x.lw x.lw.length x.oR x.rs ∧
    PinLpsAt x.hs x.bR x.rps ∧ PinLpsAt x.hs x.bC x.cps
  post x _ _ := (x.lb ↦₆₄* x.lw) ∗ ((x.S + 8192#64) ↦₃₂* x.hs)
  res x t s := s.regs.rax.toBitVec = (if linkM x.cs x.rs x.rps x.cps then 1#64 else 0#64) ∧ Untouched t s
  acc x _ := X86WP.RdOK x.lb (8 * x.lw.length) ∧ X86WP.RdOK (x.S + 8192#64) (4 * x.hs.length)

/-! ## Values read: u32 numbers as bit vectors -/

theorem ofNat32_eq_iff {a : Nat} {v : BitVec 32} (ha : a < 2 ^ 32) : BitVec.ofNat 32 a = v ↔ a = v.toNat := by
  constructor
  · intro h; rw [← h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  · intro h; rw [h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem setWidth_ofNat32 {a : Nat} (ha : a < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 a) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem setWidth_32 (v : BitVec 32) : BitVec.setWidth 64 v = BitVec.ofNat 64 v.toNat := by
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem min_sel {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = true then BitVec.ofNat 64 a else BitVec.ofNat 64 b) =
      BitVec.ofNat 64 (min b a) := by
  have e : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
    show decide ((BitVec.ofNat 64 a).toNat < (BitVec.ofNat 64 b).toNat) = _
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  simp only [e, decide_eq_true_eq]
  by_cases h : a < b
  · simp only [h, ↓reduceIte]; congr 1; omega
  · simp only [h, ↓reduceIte]; congr 1; omega

theorem linkM_len {cs rs rps cps : List Nat} (h : cs.length ≠ cps.length) : linkM cs rs rps cps = false := by
  cases hl : linkM cs rs rps cps
  · rfl
  · exact absurd (linkM_true.mp hl).1 h

theorem pin_cell {hs : List (BitVec 32)} {b : Nat} {l : List Nat} (h : PinLpsAt hs b l) {i : Nat}
    (hi : i < l.length) : BitVec.ofNat 32 (l.getD i 0) = hs.getD (b + (i + 4)) 0#32 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, ← h.2.2 i hi,
    show b + 4 + i = b + (i + 4) by omega, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem lps_cell {ws : List (BitVec 64)} {top o : Nat} {l : List Nat} (h : LpsAt ws top o l) {i : Nat}
    (hi : i < l.length) : u32At ws o (i + 1) = l.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, h.2.2 i hi]

theorem linkM_of_all {cs rs rps cps : List Nat} (hl : cps.length = cs.length)
    (h : ∀ e, e < cs.length → cs.getD e 0 = substM rps rs (cps.getD e 0)) : linkM cs rs rps cps = true :=
  linkM_true.mpr ⟨hl.symm, h⟩

theorem linkM_of_ne {cs rs rps cps : List Nat} {i : Nat} (hi : i < cs.length)
    (h : cs.getD i 0 ≠ substM rps rs (cps.getD i 0)) : linkM cs rs rps cps = false := by
  cases hl : linkM cs rs rps cps
  · rfl
  · exact absurd ((linkM_true.mp hl).2 i hi) h

theorem pin_lt {hs : List (BitVec 32)} {b : Nat} {l : List Nat} (h : PinLpsAt hs b l) {i : Nat}
    (hi : i < l.length) : l.getD i 0 < 2 ^ 32 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, ← h.2.2 i hi]
  exact BitVec.isLt _

theorem lps_lt {ws : List (BitVec 64)} {top o : Nat} {l : List Nat} (h : LpsAt ws top o l) {i : Nat}
    (hi : i < l.length) : l.getD i 0 < 2 ^ 32 := by
  rw [← lps_cell h hi]; exact u32_lt _ _ _

theorem agreed_succ {cs rs rps cps : List Nat} {i : Nat}
    (hag : ∀ e, e < i → cs.getD e 0 = substM rps rs (cps.getD e 0))
    (he : cs.getD i 0 = substM rps rs (cps.getD i 0)) :
    ∀ e, e < i + 1 → cs.getD e 0 = substM rps rs (cps.getD e 0) := by
  intro e he'
  rcases Nat.lt_succ_iff_lt_or_eq.mp he' with h | h
  · exact hag e h
  · subst h; exact he

theorem toNat_succ64 (r : BitVec 64) (h : r.toNat < 2 ^ 32) : (r + 1#64).toNat = r.toNat + 1 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-! ## The cut table -/

inductive Cut | entry | outer | inner

variable [XHost]

/-- What holds at every loop head besides the counters: the frame, the four lists where the registers point, their
read checks, the counts. -/
def Regs (x : Args) (t : MachineData) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ Untouched t s ∧
  LAt s.regs.rdi.toBitVec x.lb x.oC ∧ LAt s.regs.rsi.toBitVec x.lb x.oR ∧
  HAt s.regs.rdx.toBitVec (x.S + 8192#64) x.bR ∧ HAt s.regs.rcx.toBitVec (x.S + 8192#64) x.bC ∧
  LpsAt x.lw x.lw.length x.oC x.cs ∧ LpsAt x.lw x.lw.length x.oR x.rs ∧
  PinLpsAt x.hs x.bR x.rps ∧ PinLpsAt x.hs x.bC x.cps ∧
  x.cs.length < 2 ^ 32 ∧ x.rs.length < 2 ^ 32 ∧ x.rps.length < 2 ^ 32 ∧ x.cps.length = x.cs.length ∧
  s.regs.rax.toBitVec = BitVec.ofNat 64 x.cs.length ∧
  s.regs.r8.toBitVec = BitVec.ofNat 64 (min x.rps.length x.rs.length) ∧
  X86WP.RdOK s.regs.rdi.toBitVec (4 * (x.cs.length + 1)) ∧ X86WP.RdOK s.regs.rsi.toBitVec (4 * (x.rs.length + 1)) ∧
  X86WP.RdOK s.regs.rdx.toBitVec (4 * (4 + x.rps.length)) ∧
  X86WP.RdOK s.regs.rcx.toBitVec (4 * (4 + x.cps.length)) ∧
  X86WP.RdOK s.regs.rsp.toBitVec 8

def Agreed (x : Args) (i : Nat) : Prop :=
  i ≤ x.cs.length ∧ ∀ e, e < i → x.cs.getD e 0 = substM x.rps x.rs (x.cps.getD e 0)

/-- The inner loop's invariant at index `m` (`r9`) for element `i`: no pin name before `m` is `cps[i]`. -/
def Scanned (x : Args) (i m : Nat) : Prop :=
  i < x.cs.length ∧ m ≤ min x.rps.length x.rs.length ∧ ∀ e, e < m → x.rps.getD e 0 ≠ x.cps.getD i 0

/-- The measure's base: above every inner index. -/
def K : Nat := 2 ^ 33

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pin_link_ok" | .outer => "pin_link_ok__i" | .inner => "pin_link_ok__s"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        Untouched t s ∧ pinLinkOkC.args x s ∧ pinLinkOkC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .outer => fun s => Regs x t s ∧ Agreed x s.regs.r10.toBitVec.toNat
    | .inner => fun s => Regs x t s ∧ Agreed x s.regs.r10.toBitVec.toNat ∧
        Scanned x s.regs.r10.toBitVec.toNat s.regs.r9.toBitVec.toNat ∧
        s.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 (x.cps.getD s.regs.r10.toBitVec.toNat 0)
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (pinLinkOkC.pre x t.noMem ∗ R))
    | .outer | .inner => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
          (((x.lb ↦₆₄* x.lw) ∗ ((x.S + 8192#64) ↦₃₂* x.hs)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 70
    | .outer => fun s => (x.cs.length - s.regs.r10.toBitVec.toNat) * K + (K - 1)
    | .inner => fun s => (x.cs.length - s.regs.r10.toBitVec.toNat) * K + (K - 2 - s.regs.r9.toBitVec.toNat)

/-- A return of `pin_link_ok`. -/
theorem pl_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hun : Untouched t st)
    (hres : st.regs.rax.toBitVec = if linkM x.cs x.rs x.rps x.cps then 1#64 else 0#64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (((x.lb ↦₆₄* x.lw) ∗ ((x.S + 8192#64) ↦₃₂* x.hs)) ∗ R)) :
    pinLinkOkC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres, hun⟩
  apply sysv_ret_mem (by omega)
  simp only [pinLinkOkC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono ?_ hm
  exact SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (pinLinkOkC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hun, ⟨hdi, hsi, hdx, hcx, hC, hR, hRp, hCp⟩, ⟨hrL, hrH⟩, hrS⟩ := hpre
  have hlC : LAt s.regs.rdi.toBitVec x.lb x.oC := ⟨hdi⟩
  have hlR : LAt s.regs.rsi.toBitVec x.lb x.oR := ⟨hsi⟩
  have hlRp : HAt s.regs.rdx.toBitVec (x.S + 8192#64) x.bR := ⟨hdx⟩
  have hlCp : HAt s.regs.rcx.toBitVec (x.S + 8192#64) x.bC := ⟨hcx⟩
  have hC1 : x.oC + (x.cs.length + 2) / 2 ≤ x.lw.length := hC.1
  have hR1 : x.oR + (x.rs.length + 2) / 2 ≤ x.lw.length := hR.1
  have hRp1 := hRp.1
  have hCp1 := hCp.1
  have hrC : X86WP.RdOK s.regs.rdi.toBitVec (4 * (x.cs.length + 1)) := by
    rw [hdi]; exact hrL.sub _ _ (by omega)
  have hrR : X86WP.RdOK s.regs.rsi.toBitVec (4 * (x.rs.length + 1)) := by
    rw [hsi]; exact hrL.sub _ _ (by omega)
  have hrRp : X86WP.RdOK s.regs.rdx.toBitVec (4 * (4 + x.rps.length)) := by
    rw [hdx]; exact hrH.sub _ _ (by omega)
  have hrCp : X86WP.RdOK s.regs.rcx.toBitVec (4 * (4 + x.cps.length)) := by
    rw [hcx]; exact hrH.sub _ _ (by omega)
  clear hdi hsi hdx hcx
  simp only [pinLinkOkC] at hmem
  rw [show pinLinkOkC.pre x t.noMem = (x.lb ↦₆₄* x.lw) ∗ ((x.S + 8192#64) ↦₃₂* x.hs) from rfl]
  have hcl : x.cs.length < 2 ^ 32 := by rw [← hC.2.1]; exact u32_lt _ _ _
  have hrl : x.rs.length < 2 ^ 32 := by rw [← hR.2.1]; exact u32_lt _ _ _
  have hrpl : x.rps.length < 2 ^ 32 := by rw [← hRp.2.1]; exact BitVec.isLt _
  have hcpl : x.cps.length < 2 ^ 32 := by rw [← hCp.2.1]; exact BitVec.isLt _
  xrun hk
  ·
    rename_i heqn _
    have hlen : x.cps.length = x.cs.length := by
      rw [hC.2.1, ofNat32_eq_iff hcl, hCp.2.1] at heqn; exact heqn.symm
    have hax : BitVec.setWidth 64 (BitVec.ofNat 32 (u32At x.lw x.oC 0)) = BitVec.ofNat 64 x.cs.length := by
      rw [hC.2.1, setWidth_ofNat32 hcl]
    have hr8 : (if (BitVec.setWidth 64 (BitVec.ofNat 32 (u32At x.lw x.oR 0))).ult
          (BitVec.setWidth 64 (x.hs.getD (x.bR + 3) 0#32)) = true then
          BitVec.setWidth 64 (BitVec.ofNat 32 (u32At x.lw x.oR 0))
        else BitVec.setWidth 64 (x.hs.getD (x.bR + 3) 0#32)) = BitVec.ofNat 64 (min x.rps.length x.rs.length) := by
      rw [hR.2.1, setWidth_ofNat32 hrl, setWidth_32, hRp.2.1, min_sel (by omega) (by omega)]
    xcut .outer
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hun, hlC, hlR, hlRp, hlCp, hC, hR, hRp, hCp, hcl, hrl, hrpl, hlen, hax, hr8,
        hrC, hrR, hrRp, hrCp, hrS⟩, Nat.zero_le _, fun e he => absurd he (Nat.not_lt_zero _)⟩
    · exact hm
    · simp only [K, Nat.sub_zero]; omega
  ·
    rename_i hne _
    have hl : x.cs.length ≠ x.cps.length := by
      intro h
      simp only [beq_eq_false_iff_ne, ne_eq] at hne
      exact hne (by rw [hC.2.1, ofNat32_eq_iff hcl, hCp.2.1]; exact h)
    xend
    rw [hsp] at hm
    refine pl_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun ?_ hm
    show (0#64 : BitVec 64) = _
    simp only [linkM_len hl, Bool.false_eq_true, ↓reduceIte]

theorem r_outer {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (pinLinkOkC.Outcome 0 x R ra t) .outer := by
  xenter hk
  obtain ⟨hRg, hi, hag⟩ := hpre
  have hRg' := hRg
  obtain ⟨hsp, hsaved, hdf, hkept, hun, hlC, hlR, hlRp, hlCp, hC, hR, hRp, hCp, hcl, hrl, hrpl, hlen, hax, hr8,
    hrC, hrR, hrRp, hrCp, hrS⟩ := hRg'
  have hCp1 := hCp.1
  xrun hk
  ·
    rename_i hne
    have hlt : s.regs.r10.toBitVec.toNat < x.cs.length := by
      simp only [beq_eq_false_iff_ne, ne_eq, hax] at hne
      have : s.regs.r10.toBitVec.toNat ≠ x.cs.length := by
        intro h; apply hne; apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have hlt' : s.regs.r10.toBitVec.toNat < x.cps.length := by omega
    xrun hk
    xcut .inner
    · refine ⟨hRg, ⟨hi, hag⟩, ⟨hlt, Nat.zero_le _, fun e he => absurd he (Nat.not_lt_zero _)⟩, ?_⟩
      exact (pin_cell hCp hlt').symm
    · exact hm
    · show (x.cs.length - s.regs.r10.toBitVec.toNat) * K + (K - 2 - 0) <
        (x.cs.length - s.regs.r10.toBitVec.toNat) * K + (K - 1)
      simp only [K]; omega
  ·
    rename_i heq
    have hn : s.regs.r10.toBitVec.toNat = x.cs.length := by
      rw [heq, hax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hn] at hag
    xend
    rw [hsp] at hm
    refine pl_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun ?_ hm
    show (1#64 : BitVec 64) = _
    simp only [linkM_of_all hlen hag, ↓reduceIte]

set_option maxHeartbeats 1000000 in
theorem r_inner {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (pinLinkOkC.Outcome 0 x R ra t) .inner := by
  xenter hk
  obtain ⟨hRg, ⟨hi, hag⟩, ⟨hlt, hm9, hsc⟩, hr11⟩ := hpre
  have hRg' := hRg
  obtain ⟨hsp, hsaved, hdf, hkept, hun, hlC, hlR, hlRp, hlCp, hC, hR, hRp, hCp, hcl, hrl, hrpl, hlen, hax, hr8,
    hrC, hrR, hrRp, hrCp, hrS⟩ := hRg'
  have hC1 : x.oC + (x.cs.length + 2) / 2 ≤ x.lw.length := hC.1
  have hR1 : x.oR + (x.rs.length + 2) / 2 ≤ x.lw.length := hR.1
  have hRp1 := hRp.1
  have hcsl := lps_lt hC hlt
  have hcpl := pin_lt hCp (show s.regs.r10.toBitVec.toNat < x.cps.length by omega)
  have hcs := lps_cell hC hlt
  have hi1 := toNat_succ64 s.regs.r10.toBitVec (by omega)
  xrun hk
  ·
    rename_i hne
    have hmlt : s.regs.r9.toBitVec.toNat < min x.rps.length x.rs.length := by
      simp only [beq_eq_false_iff_ne, ne_eq, hr8] at hne
      have : s.regs.r9.toBitVec.toNat ≠ min x.rps.length x.rs.length := by
        intro h; apply hne; apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have hmp : s.regs.r9.toBitVec.toNat < x.rps.length := by omega
    have hmr : s.regs.r9.toBitVec.toNat < x.rs.length := by omega
    have hrps := pin_cell hRp hmp
    have hrpl' := pin_lt hRp hmp
    have hrsl := lps_lt hR hmr
    have hrs := lps_cell hR hmr
    have hm1 := toNat_succ64 s.regs.r9.toBitVec (by omega)
    xrun hk
    ·
      rename_i hnf
      have hne' : x.rps.getD s.regs.r9.toBitVec.toNat 0 ≠ x.cps.getD s.regs.r10.toBitVec.toNat 0 := by
        intro h
        simp only [beq_eq_false_iff_ne, ne_eq] at hnf
        apply hnf
        rw [hr11, ← hrps, h]
      xcut .inner
      · refine ⟨hRg, ⟨hi, hag⟩, ⟨hlt, ?_, ?_⟩, hr11⟩
        · show (s.regs.r9.toBitVec + 1#64).toNat ≤ _; omega
        · show ∀ e, e < (s.regs.r9.toBitVec + 1#64).toNat → _
          rw [hm1]
          intro e he
          rcases Nat.lt_succ_iff_lt_or_eq.mp he with h | h
          · exact hsc e h
          · subst h; exact hne'
      · exact hm
      · show (x.cs.length - s.regs.r10.toBitVec.toNat) * K + (K - 2 - (s.regs.r9.toBitVec + 1#64).toNat) <
          (x.cs.length - s.regs.r10.toBitVec.toNat) * K + (K - 2 - s.regs.r9.toBitVec.toNat)
        rw [hm1]; simp only [K]; omega
    ·
      have hf : BitVec.setWidth 32 s.regs.r11.toBitVec = x.hs.getD (x.bR + (s.regs.r9.toBitVec.toNat + 4)) 0#32 := by
        assumption
      have he : BitVec.ofNat 32 (u32At x.lw x.oR (s.regs.r9.toBitVec.toNat + 1)) =
          BitVec.ofNat 32 (u32At x.lw x.oC (s.regs.r10.toBitVec.toNat + 1)) := by assumption
      rw [hr11, ← hrps, ofNat32_eq_iff hcpl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrpl'] at hf
      have hsub := substM_hit hmp hmr hsc hf.symm
      rw [hrs, hcs, ofNat32_eq_iff hrsl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcsl] at he
      xcut .outer
      · refine ⟨hRg, ?_, ?_⟩
        · show (s.regs.r10.toBitVec + 1#64).toNat ≤ _; omega
        · show ∀ e, e < (s.regs.r10.toBitVec + 1#64).toNat → _
          rw [hi1]; exact agreed_succ hag (by rw [hsub]; exact he.symm)
      · exact hm
      · show (x.cs.length - (s.regs.r10.toBitVec + 1#64).toNat) * K + (K - 1) <
          (x.cs.length - s.regs.r10.toBitVec.toNat) * K + (K - 2 - s.regs.r9.toBitVec.toNat)
        rw [hi1]; simp only [K]; omega
    ·
      have hf : BitVec.setWidth 32 s.regs.r11.toBitVec = x.hs.getD (x.bR + (s.regs.r9.toBitVec.toNat + 4)) 0#32 := by
        assumption
      have hne : (BitVec.ofNat 32 (u32At x.lw x.oR (s.regs.r9.toBitVec.toNat + 1)) ==
          BitVec.ofNat 32 (u32At x.lw x.oC (s.regs.r10.toBitVec.toNat + 1))) = false := by assumption
      rw [hr11, ← hrps, ofNat32_eq_iff hcpl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrpl'] at hf
      have hsub := substM_hit hmp hmr hsc hf.symm
      have hd : x.cs.getD s.regs.r10.toBitVec.toNat 0 ≠
          substM x.rps x.rs (x.cps.getD s.regs.r10.toBitVec.toNat 0) := by
        intro h
        simp only [beq_eq_false_iff_ne, ne_eq] at hne
        apply hne
        rw [hrs, hcs, h, hsub]
      xend
      rw [hsp] at hm
      refine pl_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun ?_ hm
      show (0#64 : BitVec 64) = _
      simp only [linkM_of_ne hlt hd, Bool.false_eq_true, ↓reduceIte]
  ·
    rename_i heqm heq
    have hm' : s.regs.r9.toBitVec.toNat = min x.rps.length x.rs.length := by
      rw [heqm, hr8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show min x.rps.length x.rs.length < 2 ^ 64 by omega)]
    have hsub := substM_none hm' hsc
    rw [hr11, hcs, ofNat32_eq_iff hcpl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcsl] at heq
    xcut .outer
    · refine ⟨hRg, ?_, ?_⟩
      · show (s.regs.r10.toBitVec + 1#64).toNat ≤ _; omega
      · show ∀ e, e < (s.regs.r10.toBitVec + 1#64).toNat → _
        rw [hi1]; exact agreed_succ hag (by rw [hsub]; exact heq.symm)
    · exact hm
    · show (x.cs.length - (s.regs.r10.toBitVec + 1#64).toNat) * K + (K - 1) <
        (x.cs.length - s.regs.r10.toBitVec.toNat) * K + (K - 2 - s.regs.r9.toBitVec.toNat)
      rw [hi1]; simp only [K]; omega
  ·
    rename_i heqm hne _
    have hm' : s.regs.r9.toBitVec.toNat = min x.rps.length x.rs.length := by
      rw [heqm, hr8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show min x.rps.length x.rs.length < 2 ^ 64 by omega)]
    have hsub := substM_none hm' hsc
    have hd : x.cs.getD s.regs.r10.toBitVec.toNat 0 ≠ substM x.rps x.rs (x.cps.getD s.regs.r10.toBitVec.toNat 0) := by
      intro h
      simp only [beq_eq_false_iff_ne, ne_eq] at hne
      apply hne
      rw [hr11, hcs, h, hsub]
    xend
    rw [hsp] at hm
    refine pl_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun ?_ hm
    show (0#64 : BitVec 64) = _
    simp only [linkM_of_ne hlt hd, Bool.false_eq_true, ↓reduceIte]

/-- **`pin_link_ok` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem pinLinkOk_meets_code {k : Nat} (hk : XInfixAt code k) :
    pinLinkOkC.Meets 0 (Kraken.Labels.label! "pin_link_ok") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .outer => r_outer hk x R ra t | .inner => r_inner hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

/-- The code sits in the reading of `pin_list_ok.s` after `textPre`. -/
theorem code_at {k : Nat} (hk : XInfixAt ConLecheX86.Text.F9A2.fn.pin_list_ok k) :
    XInfixAt code (k + textPre.length) := by
  rw [code_in_text] at hk
  exact XInfixAt.append_left (XInfixAt.append_right hk)

/-- **`pin_link_ok` meets `pinLinkOkC`**: the code the reader reads from the pinned text, placed anywhere in any host program, for every input, every caller's frame
and return address. -/
theorem pin_link_ok_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F9A2.fn.pin_list_ok k) :
    pinLinkOkC.Meets 0 (Kraken.Labels.label! "pin_link_ok") :=
  pinLinkOk_meets_code (code_at hk)

end ConLecheX86.Prove.F9.PinLinkOk

/-! ## The link: `linkM` on handles is con-leche's `pinLinkOk` on the decoded names -/

namespace ConLecheX86.Prove.F9.PinLinkOk

section Link

open ConLeche ConLecheX86.Model

/-- The handle list `hs` decodes element by element to the names `L` (M1's `decodeN`). -/
inductive DecL (st : Store) : List Handle → List Name → Prop
  | nil : DecL st [] []
  | cons {h : Handle} {n : Name} {hs : List Handle} {L : List Name} :
      st.decodeN h = some n → DecL st hs L → DecL st (h :: hs) (n :: L)

/-- con-leche's `pinLinkOk`, by `rfl`. -/
theorem pinLinkOk_def (R Rp C Cp : List Name) :
    pinLinkOk R Rp C Cp =
      (C.map Level.param == Cp.map fun p => Level.subst Rp (R.map Level.param) (.param p)) := rfl

theorem subst_param (ks : List Name) (vs : List Level) (n : Name) :
    Level.subst ks vs (.param n) = Level.subst.go ks vs n := rfl

theorem go_cons (k : Name) (ks : List Name) (v : Level) (vs : List Level) (n : Name) :
    Level.subst.go (k :: ks) (v :: vs) n = if k = n then v else Level.subst.go ks vs n := rfl

theorem go_nil_left (vs : List Level) (n : Name) : Level.subst.go [] vs n = .param n := by
  cases vs <;> rfl

theorem go_nil_right (ks : List Name) (n : Name) : Level.subst.go ks [] n = .param n := by
  cases ks <;> rfl

theorem decNs_def (st : Store) (hs : List Handle) : st.decNs hs = hs.mapM st.decodeN := rfl

/-- A decoded handle list is decoded element by element. -/
theorem decNs_decL {st : Store} :
    ∀ {hs : List Handle} {L : List Name}, st.decNs hs = some L →
      DecL st hs L
  | [], L, h => by
    rw [decNs_def] at h
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact DecL.nil
  | a :: hs, L, h => by
    rw [decNs_def] at h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨n, hn, L', hL', rfl⟩ := h
    exact DecL.cons hn (decNs_decL (by rw [decNs_def]; exact hL'))

/-- Under `WF`, two decoded handles are equal iff their names are. -/
theorem dec_eq_iff {st : Store} (hwf : st.WF) {a b : Handle} {n m : Name} (ha : st.decodeN a = some n)
    (hb : st.decodeN b = some m) : a = b ↔ n = m := by
  constructor
  · intro h; subst h; rw [ha] at hb; exact Option.some.inj hb
  · intro h; subst h; exact ConLecheX86.Link.decodeN_inj hwf ha hb

/-- The inner scan on handles follows `Level.subst.go` on the decoded names. -/
theorem substM_go {st : Store} (hwf : st.WF) :
    ∀ {rps rs : List Handle} {Rp' R' : List Name},
      DecL st rps Rp' →
      DecL st rs R' →
      ∀ {x : Handle} {n : Name}, st.decodeN x = some n →
        ∃ n', st.decodeN (substM rps rs x) = some n' ∧
          Level.subst.go Rp' (R'.map Level.param) n = Level.param n'
  | [], _, _, _, hp, _, x, n, hx => by
    cases hp
    exact ⟨n, by simpa [substM] using hx, go_nil_left _ _⟩
  | _ :: _, [], _, _, _, hr, x, n, hx => by
    cases hr
    refine ⟨n, ?_, ?_⟩
    · simpa [substM] using hx
    · rw [List.map_nil, go_nil_right]
  | k :: ks, v :: vs, _, _, hp, hr, x, n, hx => by
    cases hp with
    | cons hk hks =>
      cases hr with
      | cons hv hvs =>
        rename_i kn kns vn vns
        rw [List.map_cons, go_cons]
        by_cases hkx : k = x
        · have hkn : kn = n := (dec_eq_iff hwf hk hx).mp hkx
          refine ⟨vn, ?_, ?_⟩
          · simp only [substM, hkx, ↓reduceIte]; exact hv
          · simp only [hkn, ↓reduceIte]
        · have hkn : ¬ kn = n := fun h => hkx ((dec_eq_iff hwf hk hx).mpr h)
          obtain ⟨n', h1, h2⟩ := substM_go hwf hks hvs hx
          refine ⟨n', ?_, ?_⟩
          · simp only [substM, hkx, ↓reduceIte]; exact h1
          · simp only [hkn, ↓reduceIte]; exact h2

/-- `linkM` is the list equation `cs = cps.map (substM rps rs)`. -/
theorem linkM_iff_map {cs rs rps cps : List Nat} :
    linkM cs rs rps cps = true ↔ cs = cps.map (substM rps rs) := by
  rw [linkM_true]
  constructor
  · rintro ⟨hl, h⟩
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    have := h i h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
    rw [this, List.getElem_map]
  · intro h
    subst h
    refine ⟨by simp, fun i hi => ?_⟩
    have hi' : i < cps.length := by simpa using hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some, List.getElem_map]

/-- The element-wise comparison on handles is the one on decoded names. -/
theorem map_eq_iff {st : Store} (hwf : st.WF) {rps rs : List Handle} {Rp' R' : List Name}
    (hp : DecL st rps Rp')
    (hr : DecL st rs R') :
    ∀ {cs cps : List Handle} {C' Cp' : List Name},
      DecL st cs C' →
      DecL st cps Cp' →
      (cs = cps.map (substM rps rs) ↔
        C'.map Level.param = Cp'.map fun p => Level.subst Rp' (R'.map Level.param) (.param p))
  | [], [], _, _, hc, hcp => by cases hc; cases hcp; simp
  | [], _ :: _, _, _, hc, hcp => by cases hc; cases hcp; simp
  | _ :: _, [], _, _, hc, hcp => by cases hc; cases hcp; simp
  | c :: cs, p :: ps, _, _, hc, hcp => by
    cases hc with
    | cons hc1 hcs =>
      cases hcp with
      | cons hp1 hps =>
        rename_i cn cns pn pns
        obtain ⟨n', hn', hgo⟩ := substM_go hwf hp hr hp1
        rw [List.map_cons, List.map_cons, List.map_cons, List.cons.injEq, List.cons.injEq, subst_param, hgo,
          map_eq_iff hwf hp hr hcs hps, (dec_eq_iff hwf hc1 hn')]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by rw [h1], h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨Level.param.inj h1, h2⟩

/-- **The link of `pin_link_ok`**: when the four handle lists decode (M1's `decodeN`, in a store with `WF`) to the
name lists `R' Rp' C' Cp'`, the machine function is con-leche's `pinLinkOk R' Rp' C' Cp'`. -/
theorem linkM_eq_pinLinkOk {st : Store} (hwf : st.WF) {cs rs rps cps : List Handle}
    {R' Rp' C' Cp' : List Name} (hR : st.decNs rs = some R') (hRp : st.decNs rps = some Rp')
    (hC : st.decNs cs = some C') (hCp : st.decNs cps = some Cp') :
    linkM cs rs rps cps = pinLinkOk R' Rp' C' Cp' := by
  rw [pinLinkOk_def, Bool.eq_iff_iff, linkM_iff_map, beq_iff_eq]
  exact map_eq_iff hwf (decNs_decL hRp) (decNs_decL hR) (decNs_decL hC) (decNs_decL hCp)

end Link

end ConLecheX86.Prove.F9.PinLinkOk
