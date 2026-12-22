import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.F7.SlcBytes
import ConLecheX86.Prove.F7.SlcPaths
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F7.SlcModel
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Slc
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Slc

set_option maxRecDepth 8192

/-! ## The code -/

/-- `str_lit_to_ctor:` (7 instructions). -/
def b0 : Program := ⸨prog|
str_lit_to_ctor:
  pushq %rbx
  pushq %r12
  pushq %r13
  movl %edi, %edi
  movq 8(%r15,%rdi,4), %r12
  leaq 16(%r15,%rdi,4), %rbx
  movl 8536(%r14), %r13d⸩

/-- `str_lit_to_ctor__loop:` (50 instructions). -/
def b1 : Program := ⸨prog|
str_lit_to_ctor__loop:
  testq %r12, %r12
  je str_lit_to_ctor__done
  movzbl -1(%rbx,%r12), %eax
  cmpl $128, %eax
  jb str_lit_to_ctor__one
  movl %eax, %edx
  andl $192, %edx
  cmpl $128, %edx
  jne cl_exhausted
  andl $63, %eax
  cmpq $2, %r12
  jb cl_exhausted
  movzbl -2(%rbx,%r12), %ecx
  movl %ecx, %edx
  andl $224, %edx
  cmpl $192, %edx
  je str_lit_to_ctor__lead2
  movl %ecx, %edx
  andl $192, %edx
  cmpl $128, %edx
  jne cl_exhausted
  andl $63, %ecx
  shll $6, %ecx
  orl %ecx, %eax
  cmpq $3, %r12
  jb cl_exhausted
  movzbl -3(%rbx,%r12), %ecx
  movl %ecx, %edx
  andl $240, %edx
  cmpl $224, %edx
  je str_lit_to_ctor__lead3
  movl %ecx, %edx
  andl $192, %edx
  cmpl $128, %edx
  jne cl_exhausted
  andl $63, %ecx
  shll $12, %ecx
  orl %ecx, %eax
  cmpq $4, %r12
  jb cl_exhausted
  movzbl -4(%rbx,%r12), %ecx
  movl %ecx, %edx
  andl $248, %edx
  cmpl $240, %edx
  jne cl_exhausted
  andl $7, %ecx
  shll $18, %ecx
  orl %ecx, %eax
  subq $4, %r12
  jmp str_lit_to_ctor__mk⸩

/-- `str_lit_to_ctor__lead3:` (5 instructions). -/
def b2 : Program := ⸨prog|
str_lit_to_ctor__lead3:
  andl $15, %ecx
  shll $12, %ecx
  orl %ecx, %eax
  subq $3, %r12
  jmp str_lit_to_ctor__mk⸩

/-- `str_lit_to_ctor__lead2:` (5 instructions). -/
def b3 : Program := ⸨prog|
str_lit_to_ctor__lead2:
  andl $31, %ecx
  shll $6, %ecx
  orl %ecx, %eax
  subq $2, %r12
  jmp str_lit_to_ctor__mk⸩

/-- `str_lit_to_ctor__one:` (1 instructions). -/
def b4 : Program := ⸨prog|
str_lit_to_ctor__one:
  subq $1, %r12⸩

/-- `str_lit_to_ctor__mk:` (13 instructions). -/
def b5 : Program := ⸨prog|
str_lit_to_ctor__mk:
  movl %eax, %edi
  callq st_mk_natlit
  movl 8532(%r14), %edi
  movl %eax, %esi
  callq st_mk_app
  movl 8540(%r14), %edi
  movl %eax, %esi
  callq st_mk_app
  movl %eax, %edi
  movl %r13d, %esi
  callq st_mk_app
  movl %eax, %r13d
  jmp str_lit_to_ctor__loop⸩

/-- `str_lit_to_ctor__done:` (7 instructions). -/
def b6 : Program := ⸨prog|
str_lit_to_ctor__done:
  movl 8524(%r14), %edi
  movl %r13d, %esi
  callq st_mk_app
  popq %r13
  popq %r12
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6

theorem code_eq_text : ConLecheX86.Text.F2.fn.str_lit_to_ctor = code := by rfl

/-! ## The contract -/

/-- The ghost values of a call: the store and its images (second form), `S_LIT_RES`, bi_init's H area, the STR
handle and its string. -/
structure Args where
  st : Store
  img : StoreImg2
  g : GenImg
  lr : BitVec 64
  hs : List (BitVec 32)
  sh : Nat
  x : String

/-- The four constants bi_init left in its H area (R0: BI_CHAR_OFNAT 8532 = slot 85, BI_LIST_CONS_CHAR 8540
= 87, BI_LIST_NIL_CHAR 8536 = 86, BI_STRING_OFLIST 8524 = 83). -/
abbrev Args.ofNat (a : Args) : Handle := (a.hs.getD 85 0#32).toNat
abbrev Args.consCh (a : Args) : Handle := (a.hs.getD 87 0#32).toNat
abbrev Args.nilE (a : Args) : Handle := (a.hs.getD 86 0#32).toNat
abbrev Args.ofList (a : Args) : Handle := (a.hs.getD 83 0#32).toNat

/-- bi_init's H area: 4096 u32 handles at `S + 8192`. -/
def BihCells (S : BitVec 64) (hs : List (BitVec 32)) : SepProp := X86WP.Heap.pointsToWords32 (S + 8192#64) hs

/-- What the four slots decode to (bi_init's `Rel`/`Dec` facts at the four slots). -/
def SlotsOK (st : Store) (a : Args) : Prop :=
  st.decodeE a.ofNat = some (.const charOfNatName []) ∧
  st.decodeE a.consCh = some (.app (.const listConsName [.zero]) (.const charName [])) ∧
  st.decodeE a.nilE = some (.app (.const listNilName [.zero]) (.const charName [])) ∧
  st.decodeE a.ofList = some (.const stringOfListName [])

/-- The memory the function works on: the store (second form), T_GEN, `S_LIT_RES`, the H area. -/
def Cells (B S : BitVec 64) (a : Args) (img : StoreImg2) (g : GenImg) : SepProp :=
  ((StoreCells2 B S img ∗ GenCells S g) ∗ LitCell S a.lr) ∗ BihCells S a.hs

variable [XHost]

def strLitC : Contract Args where
  pre x t := Cells t.regs.r15.toBitVec t.regs.r14.toBitVec x x.img x.g
  args x t := GenImgsOK2 x.st x.img x.g ∧ LitResOK x.st x.lr ∧ x.hs.length = 4096 ∧ SlotsOK x.st x ∧
    x.st.decodeS x.sh = some x.x ∧ t.regs.rdi.toBitVec.toNat % 2 ^ 32 = x.sh
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g ∧
    RdOK (t.regs.r14.toBitVec + 8192#64) 16384
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ g' : GenImg,
    ⌜strLitS x.ofNat x.consCh x.nilE x.ofList x.x x.st = some (s.regs.rax.toBitVec.toNat, st') ∧
      GenImgsOK2 st' img' g' ∧ LitResOK st' x.lr ∧ Grow2 x.img img' ∧
      ConLecheX86.F2.Compose.Bridge.FreshFrom x.st st' img' ∧ g'.base = x.g.base ∧ g'.lg = x.g.lg⌝ ∗
    Cells t.regs.r15.toBitVec t.regs.r14.toBitVec x img' g'
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s

/-! ## Reads: memory facts stated by the proof (a load whose base register is not a list's base) -/

/-- A 32-bit load of slot `j` of a list of u32 cells. -/
theorem rd_slot {P F : SepProp} {a : BitVec 64} {vs : List (BitVec 32)} (j : Nat)
    (h : P ⊢ (X86WP.Heap.pointsToWords32 a vs) ∗ F) (hj : j < vs.length) {ea : BitVec 64}
    (hea : ea = a + BitVec.ofNat 64 (4 * j)) :
    MemRd (Satisfies P) ea .W32 (vs.getD j 0#32) := by
  subst hea
  rw [WordList.words32_cell a vs _ hj, sepConj_assoc] at h
  exact MemRd.of_pts32 h

/-- A byte load at byte `n` of a list of 32-bit units (byte `n % 4` of unit `n / 4`). -/
theorem rd_byteU {P F : SepProp} {B : BitVec 64} {us : List (BitVec 32)} (n : Nat)
    (h : P ⊢ (X86WP.Heap.pointsToWords32 B us) ∗ F) (hn : n / 4 < us.length) {ea : BitVec 64}
    (hea : ea = B + BitVec.ofNat 64 n) :
    MemRd (Satisfies P) ea .W8 ((us.getD (n / 4) 0#32 >>> (8 * (n % 4))).setWidth 8) := by
  have := MemRd.of_words32_unitU (j := n / 4) (o := n % 4) (w := .W8) h (by simp [Width.bytes]; omega) hn
  have e : B + BitVec.ofNat 64 (4 * (n / 4)) + BitVec.ofNat 64 (n % 4) = B + BitVec.ofNat 64 n := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  rw [e] at this
  rw [hea]; exact this

/-- A readable span inside a readable span at an offset. -/
theorem rdok_at {base ea : BitVec 64} {N : Nat} (h : RdOK base N) (o n : Nat)
    (hea : ea = base + BitVec.ofNat 64 o) (hon : o + n ≤ N) (hN : N < 2 ^ 64) : RdOK ea n :=
  h.within (by
    rw [hea, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)

/-- **Byte `b` of the 64-bit word at unit `J` is byte `b % 4` of unit `J + b / 4`** (`b < 8`; little-endian, the
low unit first: `u64At`). -/
theorem unit_byte (us : List (BitVec 32)) (J : Nat) {b : Nat} (hb : b < 8) :
    ((us.getD (J + b / 4) 0#32 >>> (8 * (b % 4))).setWidth 8).toNat =
      ((u64At us J >>> (8 * b)).setWidth 8).toNat := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
    toNat_u64AtU, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have h0 := (us.getD J 0).isLt
  have h1 := (us.getD (J + 1) 0).isLt
  have e0 : (us.getD J 0#32).toNat = (us.getD J 0).toNat := rfl
  have e1 : (us.getD (J + 1) 0#32).toNat = (us.getD (J + 1) 0).toNat := rfl
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reducePow, Nat.add_zero] at h0 h1 ⊢ <;> omega

/-! ## The STR node's units -/

theorem node_of_decodeS {st : Store} {h : Nat} {x : String} (hd : st.decodeS h = some x) :
    st.node? h = some (.s x) := by
  unfold Store.decodeS Store.viewS? at hd
  split at hd
  · rename_i y hy; cases hd; exact hy
  · cases hd

/-- The STR node `h` of `x`, second form: the 64-bit word at units `h + 2`, `h + 3` is the byte length, the word at
units `h + 4 + 2 i`, `h + 5 + 2 i` holds bytes `8 i ..`, all below the top; the length is below `2^32`. -/
theorem str_words {st : Store} {img : StoreImg2} {g : GenImg} (hok : GenImgsOK2 st img g) {h : Nat}
    {x : String} (hd : st.decodeS h = some x) :
    u64At img.us (h + 2) = BitVec.ofNat 64 x.utf8ByteSize ∧
    (∀ i, i < (x.utf8ByteSize + 7) / 8 → u64At img.us (h + 4 + 2 * i) = (chunk8 (utf8Bytes x)).getD i 0#64) ∧
    h + 4 + 2 * ((x.utf8ByteSize + 7) / 8) ≤ img.top ∧ img.top ≤ img.us.length ∧ x.utf8ByteSize < 2 ^ 32 := by
  obtain ⟨hsk, -, hpl⟩ := hok
  have hn := node_of_decodeS hd
  have hk := hpl.key2 h (.s x) hn rfl
  have hlen : (genKeyWords (.s x)).length = 1 + (x.utf8ByteSize + 7) / 8 := by
    simp only [genKeyWords, List.length_cons, chunk8_length, gen_utf8Bytes_length]; omega
  obtain ⟨ent, he, hen⟩ : ∃ ent, st.nodes[h]? = some ent ∧ ent.node = .s x := by
    unfold Store.node? at hn
    cases h' : st.nodes[h]? with
    | none => rw [h'] at hn; cases hn
    | some ent => rw [h'] at hn; simp only [Option.map_some, Option.some.injEq] at hn; exact ⟨ent, rfl, hn⟩
  have hsp := (hsk.wf2.span h ent he).2
  rw [hen, show (Node.s x).units = 2 * (Node.s x).words from rfl] at hsp
  simp only [Node.words, Handle] at hsp
  have hfit := hsk.wf2.fits h ent he
  rw [hen] at hfit
  simp only [Node.fits, decide_eq_true_eq] at hfit
  refine ⟨?_, ?_, by rw [hsk.top]; omega, ?_, hfit⟩
  · have := hk 0 (by rw [hlen]; omega)
    simpa [genOff, genKeyWords] using this
  · intro i hi
    have := hk (i + 1) (by rw [hlen]; omega)
    simp only [genOff, genKeyWords, List.getD_cons_succ] at this
    rw [show h + 4 + 2 * i = h + 2 * (0 + 1 + (i + 1)) by omega, this]
  · rw [hsk.top, hsk.arena.len]; exact hsk.wf2.top_le

/-! ## The cut table -/

inductive Cut
  | entry
  | loop (pre suf : List Char) (e : Nat) (st : Store) (img : StoreImg2) (g : GenImg)
  | mk (pre suf : List Char) (c : Char) (e : Nat) (st : Store) (img : StoreImg2) (g : GenImg)

/-- The model and image facts at the loop head after the characters `suf` (the list `e`, the store `st`). -/
structure Inv (x : Args) (pre suf : List Char) (e : Nat) (st : Store) (img : StoreImg2) (g : GenImg) :
    Prop where
  split : pre ++ suf = x.x.toList
  fold : foldS x.ofNat x.consCh suf x.nilE x.st = some (e, st)
  ok : GenImgsOK2 st img g
  lit : LitResOK st x.lr
  grow : Grow2 x.img img
  fresh : ConLecheX86.F2.Compose.Bridge.FreshFrom x.st st img
  gb : g.base = x.g.base
  glg : g.lg = x.g.lg
  ext : Store.Ext x.st st
  edec : (st.decodeE e).isSome = true

/-- The registers at the loop head and the make block (besides the loop's `r12` and `rax`). -/
def Regs (x : Args) (t : MachineData) (e : Nat) (s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.rbp = t.regs.rbp ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  s.regs.rbx.toBitVec = t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * x.sh + 16) ∧
  s.regs.r13.toBitVec = BitVec.ofNat 64 e

/-- The memory at the loop head and the make block, at the cut's own `rsp`: the return cell, the three
pushed words, the callee's return slot, the cells, the caller's frame. -/
def LMem (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (img : StoreImg2) (g : GenImg)
    (s : MachineData) : SepProp :=
  ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r13.toBitVec) ∗
    memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
    (Cells t.regs.r15.toBitVec t.regs.r14.toBitVec x img g ∗ R)

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "str_lit_to_ctor"
    | .loop .. => "str_lit_to_ctor__loop"
    | .mk .. => "str_lit_to_ctor__mk"
  pre
    | .entry => fun s => s = t
    | .loop pre suf e st img g => fun s =>
        Regs x t e s ∧ s.regs.r12.toBitVec = BitVec.ofNat 64 (enc pre).length ∧ Inv x pre suf e st img g
    | .mk pre suf c e st img g => fun s =>
        Regs x t e s ∧ s.regs.r12.toBitVec = BitVec.ofNat 64 (enc pre).length ∧
        s.regs.rax.toBitVec = BitVec.ofNat 64 c.toNat ∧ Inv x (pre ++ [c]) suf e st img g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 32) 32 ∗
        (Cells t.regs.r15.toBitVec t.regs.r14.toBitVec x x.img x.g ∗ R))
    | .loop _ _ _ _ img g => fun s => SepProp.Satisfies (LMem x R ra t img g s)
    | .mk _ _ _ _ _ img g => fun s => SepProp.Satisfies (LMem x R ra t img g s)
  meas
    | .entry => fun _ => 2 * (enc x.x.toList).length + 2
    | .loop pre .. => fun _ => 2 * (enc pre).length + 1
    | .mk pre .. => fun _ => 2 * (enc pre).length + 2

/-! ## The entry -/

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackOK 32 t) (hdf : t.df = false)
    (hargs : strLitC.args x t.noMem) (hacc : strLitC.acc x t.noMem) :
    (cuts x R ra t).Region (strLitC.Outcome 32 x R ra t) .entry := by
  xenter hk
  subst hpre
  obtain ⟨hsr, hsw⟩ := hstk
  obtain ⟨hok, hlit, hlen, hslots, hds, hdi⟩ := hargs
  obtain ⟨hsa, hga, hba⟩ := hacc
  obtain ⟨hw1, hwb, hspan, htop, hN⟩ := str_words hok hds
  have hix : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.sh := by
    simp only [BitVec.toNat_setWidth]
    have := s.regs.rdi.toBitVec.isLt
    have hdi' : s.regs.rdi.toBitVec.toNat % 2 ^ 32 = x.sh := hdi
    omega
  have hsh4 : x.sh + 4 ≤ x.img.us.length := by
    have h1 := hspan; have h2 := htop
    omega
  have hsh3 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 8 / 4 + 1 <
      x.img.us.length := by
    rw [hix]; omega
  have hws : x.img.us.length ≤ 2 ^ 32 := by
    rw [hok.1.arena.len]; exact hok.1.wf2.cap_le
  have hB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := RdOK.of_wr hsa.2.1
  have hra2 : RdOK (s.regs.r14.toBitVec + 8536#64) 4 :=
    rdok_at hba 344 4 (by rw [BitVec.add_assoc]; rfl) (by omega) (by omega)
  have hNe : (enc x.x.toList).length = x.x.utf8ByteSize := by
    show (x.x.toList.flatMap String.utf8EncodeChar).length = _
    rw [← utf8Bytes_eq, gen_utf8Bytes_length]
  simp only [Cells, StoreCells2, BihCells] at hmem ⊢
  xrun hk
  xcut (.loop x.x.toList [] x.nilE x.st x.img x.g)
  · refine ⟨⟨by bv_omega, by bv_omega, rfl, rfl, rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_⟩, ?_,
      ⟨List.append_nil _, rfl, hok, hlit, Grow2.refl _, ConLecheX86.F2.Compose.Bridge.FreshFrom.refl _ _, rfl, rfl,
        Store.Ext.refl _, ?_⟩⟩
    · show s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) * 4#64 + 16#64 = _
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, hix, BitVec.toNat_ofNat]
      omega
    · show BitVec.setWidth 64 (x.hs.getD 86 0#32) = _
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    · show u64At x.img.us ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 8 / 4) = _
      rw [hix, hw1, hNe]
    · simp only [Option.isSome_iff_exists]; exact ⟨_, hslots.2.2.1⟩
  · simp only [LMem, Cells, StoreCells2, BihCells]
    xnormt
    xsep hm
  · omega

/-! ## Store facts the calls need -/

/-- `intern2` keeps the two literal flags (`natRes`, `strRes`). -/
theorem intern2_flags {st st' : Store} {v : Node} {h : Handle} (hi : st.intern2 v = some (h, st')) :
    st'.natRes = st.natRes ∧ st'.strRes = st.strRes := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩ <;> exact ⟨rfl, rfl⟩

/-- `internC2` keeps the two literal flags. -/
theorem internC2_flags {st st' : Store} {v : Node} {h : Handle} (hi : st.internC2 v = some (h, st')) :
    st'.natRes = st.natRes ∧ st'.strRes = st.strRes := by
  rcases ConLecheX86.Model.Store.internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨-, -, -, -, rfl⟩ <;>
    exact ⟨rfl, rfl⟩

theorem lit_mkApp {st st' : Store} {f a h : Handle} {lr : BitVec 64} (hl : LitResOK st lr)
    (hi : st.mkApp2 f a = some (h, st')) : LitResOK st' lr := by
  obtain ⟨h1, h2⟩ := intern2_flags (v := .e (.app f a)) hi
  unfold LitResOK; rw [h1, h2]; exact hl

theorem lit_mkNatLit {st st' : Store} {n h : Nat} {lr : BitVec 64} (hl : LitResOK st lr)
    (hi : st.mkNatLitC2 n = some (h, st')) : LitResOK st' lr := by
  obtain ⟨h1, h2⟩ := internC2_flags (v := .e (.natLit n)) hi
  unfold LitResOK; rw [h1, h2]; exact hl

theorem slc_span2 {st : Store} (hwf : st.WF2) {g : Handle} {w : Node} (hw : st.node? g = some w) :
    2 ≤ (g : Nat) ∧ (g : Nat) + w.units ≤ st.top := by
  unfold Store.node? at hw
  obtain ⟨ent, hent, rfl⟩ := Option.map_eq_some_iff.mp hw
  exact hwf.span g ent hent

theorem slc_intern2_node? {st st' : Store} {v : Node} {h : Handle} (hi : st.intern2 v = some (h, st')) :
    st' = st ∨ (h = placeU st.top v ∧ st'.top = placeU st.top v + v.units ∧
      placeU st.top v + v.units ≤ st.cap ∧ st.index[v]? = none ∧
      ∀ g, st'.node? g = if g = placeU st.top v then some v else st.node? g) := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨-, rfl⟩ | ⟨hidx, -, hroom, rfl, rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨rfl, rfl, hroom, hidx, fun g => ?_⟩
    rw [ConLecheX86.Link.addNode2_node?]
    by_cases hg : g = placeU st.top v
    · subst hg; simp
    · rw [if_neg (Ne.symm hg), if_neg hg]

theorem slc_intern2_live {st st' : Store} {v : Node} {h : Handle} (hi : st.intern2 v = some (h, st'))
    {g : Handle} {w : Node} (hw : st'.node? g = some w) :
    (g = placeU st.top v ∧ w = v) ∨ st.node? g = some w := by
  rcases slc_intern2_node? hi with rfl | ⟨-, -, -, -, hn⟩
  · exact Or.inr hw
  · rw [hn] at hw
    split at hw
    · exact Or.inl ⟨‹_›, (Option.some.inj hw).symm⟩
    · exact Or.inr hw

theorem slc_intern2_old {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF)
    (hi : st.intern2 v = some (h, st')) {g : Handle} {w : Node} (hw : st.node? g = some w) :
    st'.node? g = some w := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact hw
  · exact (ConLecheX86.Link.addNode2_ext hwf v).node? hw

theorem slc_genOK_intern2 {st st' : Store} {t : GenImg} {v : Node} {h : Handle}
    (hg : GenOK st t) (hwf : st.WF) (hv : inGen v = false) (hi : st.intern2 v = some (h, st')) :
    GenOK st' t := by
  refine ⟨hg.lg_pos, hg.lg_le, hg.len, hg.count, hg.limit, hg.limit_lt, ?_, ?_, hg.lg_ge3, hg.al8, hg.nowrap⟩
  · intro i hi' hs
    obtain ⟨w, hw, hin, hsw⟩ := hg.sound i hi' hs
    exact ⟨w, slc_intern2_old hwf hi hw, hin, hsw⟩
  · intro g w hw hin
    rcases slc_intern2_live hi hw with ⟨-, rfl⟩ | hw0
    · rw [hv] at hin; cases hin
    · exact hg.complete g w hw0 hin

theorem slc_units_of_inGen {w : Node} (hin : inGen w = true) : w.units = 2 * w.words := by
  have hs : w.small = false := by
    rcases w with ((_|_|_|_|_|_|_|_|_|_|_)|_|_|_|_) <;> simp_all [inGen, genFixed, genVar, Node.small]
  simp only [Node.units, hs, Bool.false_eq_true, ite_false]

theorem slc_payload_intern2 {st st' : Store} {img img' : StoreImg2} {v : Node} {h : Handle}
    (hp : PayloadOK2 st img.us) (hok : StoreImgOK2 st img) (hv : inGen v = false)
    (hi : st.intern2 v = some (h, st')) (hgr : Grow2 img img') : PayloadOK2 st' img'.us := by
  have hwf := hok.wf2
  have htop := hok.top
  have hold : ∀ j, j < st.top → img'.us.getD j 0 = img.us.getD j 0 :=
    fun j hj => hgr.old j (by omega)
  have hold64 : ∀ j, j + 2 ≤ st.top → u64At img'.us j = u64At img.us j :=
    fun j hj => u64At_congr (fun m hm => hold m (by omega))
  have hfx : genFixed v = false := by
    cases h1 : genFixed v
    · rfl
    · simp [inGen, h1] at hv
  have hvr : genVar v = false := by
    cases h1 : genVar v
    · rfl
    · simp [inGen, h1] at hv
  have hin_fix : ∀ {w : Node}, genFixed w = true → inGen w = true := fun {w} hf => by
    simp [inGen, hf]
  have hin_var : ∀ {w : Node}, genVar w = true → inGen w = true := fun {w} hf => by
    simp [inGen, hf]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g w hw hf
    rcases slc_intern2_live hi hw with ⟨-, rfl⟩ | hw0
    · rw [hfx] at hf; cases hf
    · obtain ⟨h1, h3⟩ := hp.fixW2 g w hw0 hf
      have hs := slc_span2 hwf hw0
      have hu := slc_units_of_inGen (hin_fix hf)
      have h2 := gen_two_le_words w
      refine ⟨by rw [hold64 _ (by simp only [Handle] at *; omega)]; exact h1, fun hk => ?_⟩
      have h4 := gen_key3_words hk
      rw [hold64 _ (by simp only [Handle] at *; omega)]
      exact h3 hk
  · intro g w hw hvw
    rcases slc_intern2_live hi hw with ⟨-, rfl⟩ | hw0
    · rw [hvr] at hvw; cases hvw
    · have hk := hp.key2 g w hw0 hvw
      have hs := slc_span2 hwf hw0
      have hu := slc_units_of_inGen (hin_var hvw)
      have hc := gen_chunk_span hvw
      intro j hj
      rw [hold64 _ (by simp only [Handle] at *; omega)]
      exact hk j hj
  · intro g n hw hbig
    rcases slc_intern2_live hi hw with ⟨-, hvn⟩ | hw0
    · subst hvn
      rw [gen_inGen_of_natLit] at hv
      cases hv
    · obtain ⟨h1, h3⟩ := hp.bigLink2 g n hw0 hbig
      have hs := slc_span2 hwf hw0
      have hu := slc_units_of_inGen (gen_inGen_of_natLit n)
      have hw5 : (Node.e (.natLit n)).words = 5 + limbs n := by
        simp only [Node.words]
        have : ¬ n < 2 ^ 64 := by omega
        simp [this]
      rw [hu, hw5] at hs
      rw [hold64 _ (by simp only [Handle] at *; omega), hold64 _ (by simp only [Handle] at *; omega)]
      exact ⟨h1, h3⟩
  · intro g w hw
    rcases slc_intern2_live hi hw with ⟨-, rfl⟩ | hw0
    · rcases w with ((_|_|_|_|_|_|_|_|n|_|_)|_|_|_|_) <;> simp only [NatBitOK]
      rw [gen_inGen_of_natLit] at hv
      cases hv
    · have hs := slc_span2 hwf hw0
      have h2 := Node.units_pos w
      unfold hdrAt
      rw [hold _ (by simp only [Handle] at *; omega)]
      exact hp.natBit2 g w hw0

/-- One `st_mk_app` keeps T_GEN's images (an application node is not a T_GEN node). -/
theorem gen_mkApp {st st' : Store} {img img' : StoreImg2} {g : GenImg} {f a h : Nat}
    (hok : GenImgsOK2 st img g) (hi : st.mkApp2 f a = some (h, st')) (hok' : StoreImgOK2 st' img')
    (hgr : Grow2 img img') : GenImgsOK2 st' img' g := by
  obtain ⟨h1, h2, h3⟩ := hok
  exact ⟨hok', slc_genOK_intern2 (v := .e (.app f a)) h2 h1.wf rfl hi,
    slc_payload_intern2 (v := .e (.app f a)) h3 h1 rfl hi hgr⟩

theorem fresh_mkApp {st0 st st' : Store} {img img' : StoreImg2} {f a h : Nat}
    (hf : ConLecheX86.F2.Compose.Bridge.FreshFrom st0 st img) (hok : StoreImgOK2 st img)
    (hi : st.mkApp2 f a = some (h, st')) (hgr : Grow2 img img') :
    ConLecheX86.F2.Compose.Bridge.FreshFrom st0 st' img' := by
  have hi' : st.internC2 (.e (.app f a)) = some (h, st') := by
    rw [ConLecheX86.Model.Store.internC2_fixed (v := .e (.app f a)) rfl]; exact hi
  exact ConLecheX86.F2.Compose.Bridge.FreshFrom.intern hf hok hi' hgr (fun w hw => by
    simp [ConLecheX86.F2.Prove.F7.cacheWords2, Node.small] at hw)

/-- One `st_mk_natlit` keeps `FreshFrom` (its post's `Fresh02` at the words `[2]`). -/
theorem fresh_mkNatLit {st0 st st' : Store} {img img' : StoreImg2} {n h : Nat}
    (hf : ConLecheX86.F2.Compose.Bridge.FreshFrom st0 st img) (hok : StoreImgOK2 st img)
    (hi : st.mkNatLitC2 n = some (h, st')) (hgr : Grow2 img img') (hfr : ∀ w ∈ [2], Fresh02 img img' h w) :
    ConLecheX86.F2.Compose.Bridge.FreshFrom st0 st' img' :=
  ConLecheX86.F2.Compose.Bridge.FreshFrom.intern (v := .e (.natLit n)) hf hok hi hgr (fun w hw => hfr w (by
    simpa [ConLecheX86.F2.Prove.F7.cacheWords2, ConLecheX86.Prove.F7.cacheWords, Node.small] using hw))

/-- The memory after a call whose post opens two ghost values under a pure fact (F1's `sat_open2`). -/
theorem sat_open2 {α β : Type} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp} {m : DataMem}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F)) : ∃ a b, φ a b ∧ m ⊨ A ∗ B ∗ (C a b ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, hh.1, h, hh.2, hk⟩

theorem wpS_open2 {α β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp}
    (h : ∀ a b, φ a b → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F))) :=
  fun m hm => let ⟨a, b, hφ, hm'⟩ := sat_open2 hm; h a b hφ m hm'

/-- The callee's stack at a call from the loop: the return cell below `rsp`, reservation 0. -/
theorem stk_call {t s : MachineData} (hstk : StackOK 32 t)
    (hsp : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64) : StackAt 0 (s.regs.get64 .rsp - 8) := by
  have e : s.regs.get64 .rsp - 8 - BitVec.ofNat 64 0 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 := by
    show s.regs.rsp.toBitVec - 8 - BitVec.ofNat 64 0 = _
    rw [hsp]; bv_omega
  refine ⟨?_, ?_⟩ <;> rw [e]
  · exact hstk.rd (by decide) (by decide) (by decide)
  · exact hstk.wr (by decide) (by decide) (by decide)

/-! ## The return -/

theorem any_absorb {A R : SepProp} {m : DataMem} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

/-- The 32 bytes below the entry `rsp`: the three pushed words and the call slot. -/
theorem frame32 (r : BitVec 64) :
    memRegion (r - BitVec.ofNat 64 32) 32 =
      memRegion (r - BitVec.ofNat 64 8) 8 ∗ (memRegion (r - BitVec.ofNat 64 8 - BitVec.ofNat 64 8) 8 ∗
        (memRegion (r - BitVec.ofNat 64 8 - BitVec.ofNat 64 8 - BitVec.ofNat 64 8) 8 ∗
         memRegion (r - BitVec.ofNat 64 8 - BitVec.ofNat 64 8 - BitVec.ofNat 64 8 - BitVec.ofNat 64 8) 8)) := by
  rw [region_top_split (n := 8) (by omega) (by omega), show 32 - 8 = 24 by omega,
    region_top_split (r := r - BitVec.ofNat 64 8) (n := 8) (by omega) (by omega), show 24 - 8 = 16 by omega,
    region_top_split (r := r - BitVec.ofNat 64 8 - BitVec.ofNat 64 8) (n := 8) (by omega) (by omega),
    show 16 - 8 = 8 by omega]

/-- A return of `str_lit_to_ctor`: the contract's outcome from the new images and the frame. -/
theorem slc_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {st' : Store} {img' : StoreImg2}
    {g' : GenImg}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : strLitS x.ofNat x.consCh x.nilE x.ofList x.x x.st = some (st.regs.rax.toBitVec.toNat, st') ∧
      GenImgsOK2 st' img' g' ∧ LitResOK st' x.lr ∧ Grow2 x.img img' ∧
      ConLecheX86.F2.Compose.Bridge.FreshFrom x.st st' img' ∧ g'.base = x.g.base ∧ g'.lg = x.g.lg)
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 32) 32 ∗
      (Cells t.regs.r15.toBitVec t.regs.r14.toBitVec x img' g' ∗ R)) :
    strLitC.Outcome 32 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left ?_))) hm
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right g'
    (SepProp.pure_intro hres)))

/-! ## The exits of the loop head -/

theorem lmem_any {x : Args} {R : SepProp} {ra : Int64} {t : MachineData} {img : StoreImg2} {g : GenImg}
    {s : MachineData} {m : DataMem} (hm : m ⊨ LMem x R ra t img g s) : m ⊨ anyHeap ∗ R := by
  simp only [LMem, ← sepConj_assoc] at hm
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

/-- A jump to `cl_exhausted`: the give-up end, the caller's frame kept. -/
theorem exit_exh {x : Args} {R : SepProp} {ra : Int64} {t : MachineData} {n : Nat} {s : MachineData}
    {P : SepProp} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false)
    (hkept : Kept t s) (hP : ∀ m, m ⊨ P → m ⊨ anyHeap ∗ R) :
    ExitS (fun a s' => Runs a s' ((cuts x R ra t).Tgt (strLitC.Outcome 32 x R ra t) n))
      (Kraken.Labels.label! "cl_exhausted") s (Satisfies P) :=
  exit_end fun m hm => Or.inr ⟨⟨Or.inr (Or.inr rfl), h14, h15, hdf, hkept⟩, hP m hm⟩

/-- A jump to the make block with the code point `val` of `k` bytes that `decBack` reads. -/
theorem exit_mk {x : Args} {R : SepProp} {ra : Int64} {t : MachineData} {pre suf : List Char} {e : Nat}
    {st : Store} {img : StoreImg2} {g : GenImg} {s s' : MachineData} {k : Nat} {val : BitVec 64}
    (hregs : Regs x t e s') (h12 : s.regs.r12.toBitVec = BitVec.ofNat 64 (enc pre).length)
    (inv : Inv x pre suf e st img g)
    (hdec : decBack (fun j => ((enc pre).getD j 0).toNat) (enc pre).length = some (val.toNat, k))
    (hax : s'.regs.rax.toBitVec = val) (h12' : s'.regs.r12.toBitVec = s.regs.r12.toBitVec - BitVec.ofNat 64 k)
    (hsp : s'.regs.rsp = s.regs.rsp) (hpb : (enc pre).length < 2 ^ 64) :
    ExitS (fun a s'' => Runs a s'' ((cuts x R ra t).Tgt (strLitC.Outcome 32 x R ra t) (2 * (enc pre).length + 1)))
      (Kraken.Labels.label! "str_lit_to_ctor__mk") s' (Satisfies (LMem x R ra t img g s)) := by
  have hp0 : (enc pre).length ≠ 0 := by
    intro h0; rw [h0] at hdec; simp [decBack] at hdec
  obtain ⟨pre', c, rfl⟩ : ∃ pre' c, pre = pre' ++ [c] := by
    rcases List.eq_nil_or_concat pre with h | ⟨L, b, h⟩
    · subst h; simp at hp0
    · exact ⟨L, b, by rw [h, List.concat_eq_append]⟩
  have hc := decBack_enc pre' c (fun j => ((enc (pre' ++ [c])).getD j 0).toNat) (fun j hj => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some])
  rw [hdec] at hc
  simp only [Option.some.injEq, Prod.mk.injEq] at hc
  obtain ⟨hv, hk⟩ := hc
  have hlen := length_enc_snoc pre' c
  have hpos := Char.utf8Size_pos c
  refine exit_cut (C := cuts x R ra t) (Cut.mk pre' suf c e st img g) rfl fun m hm => ⟨⟨hregs, ?_, ?_, inv⟩, ?_, ?_⟩
  · show s'.regs.r12.toBitVec = _
    rw [h12', h12, hk, hlen]
    apply BitVec.eq_of_toNat_eq
    have : (enc pre').length + c.utf8Size < 2 ^ 64 := by omega
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · show s'.regs.rax.toBitVec = _
    rw [hax]; apply BitVec.eq_of_toNat_eq
    have hc32 : c.toNat < 2 ^ 32 := c.val.toBitVec.isLt
    rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · show m ⊨ LMem x R ra t img g { s' with dmem := m }
    simp only [LMem] at hm ⊢
    rw [hsp]; exact hm
  · show 2 * (enc pre').length + 2 < 2 * (enc (pre' ++ [c])).length + 1
    omega

/-! ## The loop head -/

/-- The byte loads of the loop head, at `rbx + r12 - k`: byte `4 sh + 16 + p - k` of the arena. -/
theorem byte_addr {B : BitVec 64} {sh p k : Nat} (hk : k ≤ 16) (hsh : 4 * sh + 16 + p < 2 ^ 64) :
    B + BitVec.ofNat 64 (4 * sh + 16) + BitVec.ofNat 64 p - BitVec.ofNat 64 k =
      B + BitVec.ofNat 64 (4 * sh + 16 + p - k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : strLitC.args x t.noMem) (hacc : strLitC.acc x t.noMem) (hstk : StackOK 32 t)
    (hnat : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    (happ : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (pre suf : List Char) (e : Nat) (st : Store) (img : StoreImg2) (g : GenImg) :
    (cuts x R ra t).Region (strLitC.Outcome 32 x R ra t) (.loop pre suf e st img g) := by
  xenter hk
  obtain ⟨⟨hsp, hal, hbp, h14, h15, hdf, hkept, hbx, h13⟩, h12, inv⟩ := hpre
  obtain ⟨hok0, hlit0, hlen, hslots, hds, hdi⟩ := hargs
  obtain ⟨hsa, hga, hba⟩ := hacc
  obtain ⟨hw1, hwb, hspan, htop, hN⟩ := str_words hok0 hds
  have hlenw : img.us.length = x.img.us.length := inv.grow.len
  have hp : (enc pre).length ≤ x.x.utf8ByteSize := by
    have : (enc x.x.toList).length = x.x.utf8ByteSize := by
      show (x.x.toList.flatMap String.utf8EncodeChar).length = _
      rw [← utf8Bytes_eq, gen_utf8Bytes_length]
    rw [← this, ← inv.split]
    simp only [enc, List.flatMap_append, List.length_append]
    omega
  have hws : x.img.us.length ≤ 2 ^ 32 := by
    rw [hok0.1.arena.len]; exact hok0.1.wf2.cap_le
  have hsh2 : x.sh + 4 + 2 * ((x.x.utf8ByteSize + 7) / 8) ≤ x.img.us.length := Nat.le_trans hspan htop
  have hbs : ∀ j (hj : j < (enc pre).length), ∃ hj' : j < (utf8Bytes x.x).length,
      (utf8Bytes x.x)[j]'hj' = (enc pre)[j]'hj := by
    intro j hj
    have e1 : utf8Bytes x.x = enc pre ++ enc suf := by
      rw [utf8Bytes_eq, ← inv.split]; simp only [enc, List.flatMap_append]
    have hj' : j < (utf8Bytes x.x).length := by rw [e1, List.length_append]; omega
    refine ⟨hj', ?_⟩
    simp only [e1]
    rw [List.getElem_append_left hj]
  have hbyte : ∀ j, j ≤ 4 → 1 ≤ j → ∃ v : BitVec 8,
      (j ≤ (enc pre).length → v.toNat = ((enc pre).getD ((enc pre).length - j) 0).toNat) ∧
      MemRd (Satisfies (LMem x R ra t img g s))
        (s.regs.rbx.toBitVec + s.regs.r12.toBitVec - BitVec.ofNat 64 j) .W8 v := by
    intro j hj4 hj1
    refine ⟨_, ?_, rd_byteU (B := t.regs.r15.toBitVec) (4 * x.sh + 16 + (enc pre).length - j)
      (by simp only [LMem, Cells, StoreCells2]; xent)
      (by rw [hlenw]; omega) (by rw [hbx, h12]; exact byte_addr (k := j) (p := (enc pre).length) (by omega) (by omega))⟩
    intro hjp
    have hn4 : (4 * x.sh + 16 + (enc pre).length - j) / 4 =
        (x.sh + 4 + 2 * (((enc pre).length - j) / 8)) + (((enc pre).length - j) % 8) / 4 := by omega
    have hn4' : (4 * x.sh + 16 + (enc pre).length - j) % 4 = (((enc pre).length - j) % 8) % 4 := by omega
    have hlt : (enc pre).length - j < (enc pre).length := by omega
    obtain ⟨hj', hbj⟩ := hbs _ hlt
    have hi8 : ((enc pre).length - j) / 8 < (x.x.utf8ByteSize + 7) / 8 := by omega
    rw [hn4, hn4', show img.us.getD (x.sh + 4 + 2 * (((enc pre).length - j) / 8) +
          ((enc pre).length - j) % 8 / 4) 0#32 =
        x.img.us.getD (x.sh + 4 + 2 * (((enc pre).length - j) / 8) + ((enc pre).length - j) % 8 / 4) 0#32
        from inv.grow.old _ (by omega),
      unit_byte _ _ (Nat.mod_lt _ (by omega)), hwb _ hi8, chunk8_byte _ _ hj', hbj,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  obtain ⟨v1, hv1, hr1⟩ := hbyte 1 (by omega) (by omega)
  obtain ⟨v2, hv2, hr2⟩ := hbyte 2 (by omega) (by omega)
  obtain ⟨v3, hv3, hr3⟩ := hbyte 3 (by omega) (by omega)
  obtain ⟨v4, hv4, hr4⟩ := hbyte 4 (by omega) (by omega)
  have hrok : ∀ j, j ≤ 4 → 1 ≤ j → RdOK (s.regs.rbx.toBitVec + s.regs.r12.toBitVec - BitVec.ofNat 64 j) 1 := by
    intro j hj4 hj1
    refine rdok_at (RdOK.of_wr hsa.2.1) (4 * x.sh + 16 + (enc pre).length - j) 1 ?_ ?_ (by omega)
    · rw [hbx, h12]; exact byte_addr (k := j) (p := (enc pre).length) (by omega) (by omega)
    · omega
  have ha1 := hrok 1 (by omega) (by omega)
  have ha2 := hrok 2 (by omega) (by omega)
  have ha3 := hrok 3 (by omega) (by omega)
  have ha4 := hrok 4 (by omega) (by omega)
  have hpb : (enc pre).length < 2 ^ 64 := by omega
  have hR : Regs x t e s := ⟨hsp, hal, hbp, h14, h15, hdf, hkept, hbx, h13⟩
  xrun hk
  all_goals first
    | exact exit_exh h14 h15 hdf hkept (fun _ hm => lmem_any hm)
    | exact exit_mk hR h12 inv (path_one (b := fun j => ((enc pre).getD j 0).toNat) hpb hv1
        (by rw [← h12]; assumption) ‹_›) rfl rfl rfl hpb
    | exact exit_mk hR h12 inv (path_two (b := fun j => ((enc pre).getD j 0).toNat) hpb hv1 hv2
        (by rw [← h12]; assumption) ‹_› ‹_› (by rw [← h12]; assumption) ‹_›) rfl rfl rfl hpb
    | exact exit_mk hR h12 inv (path_three (b := fun j => ((enc pre).getD j 0).toNat) hpb hv1 hv2 hv3
        (by rw [← h12]; assumption) ‹_› ‹_› (by rw [← h12]; assumption) ‹_› ‹_›
        (by rw [← h12]; assumption) ‹_›) rfl rfl rfl hpb
    | exact exit_mk hR h12 inv (path_four (b := fun j => ((enc pre).getD j 0).toNat) hpb hv1 hv2 hv3 hv4
        (by rw [← h12]; assumption) ‹_› ‹_› (by rw [← h12]; assumption) ‹_› ‹_›
        (by rw [← h12]; assumption) ‹_› ‹_› (by rw [← h12]; assumption) ‹_›) rfl rfl rfl hpb
    | skip
  have hr83 : MemRd (Satisfies (LMem x R ra t img g s)) (s.regs.r14.toBitVec + 8524#64) .W32
      (x.hs.getD 83 0#32) :=
    rd_slot 83 (by simp only [LMem, Cells, BihCells]; xent) (by omega) (by rw [h14]; bv_omega)
  have ha83 : RdOK (s.regs.r14.toBitVec + 8524#64) 4 :=
    rdok_at hba 332 4 (by rw [h14, BitVec.add_assoc]; rfl) (by omega) (by omega)
  xrun hk
  rename_i hz
  have hp0 : (enc pre).length = 0 := by
    rw [h12] at hz
    have := congrArg BitVec.toNat hz
    simp only [BitVec.toNat_ofNat] at this
    omega
  have hpre0 : pre = [] := by
    rcases List.eq_nil_or_concat pre with h | ⟨L, b, h⟩
    · exact h
    · rw [h, List.concat_eq_append, length_enc_snoc] at hp0
      have := Char.utf8Size_pos b
      omega
  have hsuf : suf = x.x.toList := by simpa [hpre0] using inv.split
  have he32 : e < 2 ^ 32 := (kid_facts2 inv.ok.1 inv.edec).2.2
  have hrd : ∀ j, j ≤ 3 → RdOK (s.regs.rsp.toBitVec + BitVec.ofNat 64 (8 * j)) 8 := by
    intro j hj
    have := hstk.rd (j := 24 - 8 * j) (n := 8) (by decide) (by omega) (by omega)
    have e : t.regs.rsp.toBitVec - BitVec.ofNat 64 (24 - 8 * j) =
        s.regs.rsp.toBitVec + BitVec.ofNat 64 (8 * j) := by
      rw [hsp]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rwa [e] at this
  have hrd0 : RdOK s.regs.rsp.toBitVec 8 := by simpa using hrd 0 (by omega)
  have hrd1 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := hrd 1 (by omega)
  have hrd2 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := hrd 2 (by omega)
  have hrd3 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := hrd 3 (by omega)
  refine X86WP.wpS_callHe (x := (⟨st, img, x.ofList, e⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args))
    (F := ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r13.toBitVec) ∗
      (((GenCells t.regs.r14.toBitVec g ∗ LitCell t.regs.r14.toBitVec x.lr) ∗ BihCells t.regs.r14.toBitVec x.hs) ∗ R))
    (by xtgt) happ ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64, memRegion_zero, emp_sepConj, LMem, Cells]
    have e1 : s.regs.rsp.toBitVec - 8 = s.regs.rsp.toBitVec - 8#64 := rfl
    rw [h14, h15, e1]
    exact X86WP.Heap.Entails.of_eq (by ac_rfl)
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨inv.ok.1, by rw [ConLecheX86.Link.decodeE_ext inv.ext hslots.2.2.2]; rfl, inv.edec, ?_, ?_⟩
    · show (BitVec.setWidth 64 (x.hs.getD 83 0#32)).toNat = (x.hs.getD 83 0#32).toNat
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (x.hs.getD 83 0#32).isLt; omega)]
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec)).toNat = e
      rw [h13]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  case hacc =>
    show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img
    rw [h14, h15]; exact hsa.of_grow inv.grow
  case hstk => exact stk_call hstk hsp
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
    exact Runs.done (Or.inl (Or.inr ⟨⟨Or.inr (Or.inr ha'), h14'.trans h14, h15'.trans h15, hdf',
      hk'.1.trans hkept.1, hk'.2.1.trans hkept.2.1, hk'.2.2.1.trans hkept.2.2.1, hk'.2.2.2.trans hkept.2.2.2⟩,
      any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))⟩))
  case hret =>
    intro s' _
    refine wpS_open2 (fun st' img' hφ => ?_)
    obtain ⟨hmk, hok', hgr⟩ := hφ
    simp only [afterCall] at hmk
    xrun hk
    refine exit_end fun m hm => slc_ret (st' := st') (img' := img') (g' := g) ?_ rfl
      ⟨rfl, hbp, rfl, rfl, h14, h15⟩ hkept ⟨?_, gen_mkApp inv.ok hmk hok' hgr,
        lit_mkApp inv.lit hmk, Grow2.trans inv.grow hgr,
        fresh_mkApp inv.fresh inv.ok.1 hmk hgr, inv.gb, inv.glg⟩ ?_
    · show s.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec + 8
      rw [hsp]; bv_omega
    · have hf := inv.fold
      rw [hsuf] at hf
      simp only [strLitS, hf]
      exact hmk
    · show m ⊨ _
      rw [h14, h15] at hm
      have c := fun a v => pointsTo64_memRegion a v
      have hm1 := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (c _ _)))) hm
      have hm2 := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_left (c _ _))))) hm1
      have hm3 := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono_left (c _ _)))))) hm2
      have hm4 := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (c _ _))))))) hm3
      rw [frame32, hsp]
      simp only [Cells]
      xnormt
      xsep hm4

/-! ## The make block -/

theorem sat_open3L {α β γ : Type} {A B L F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : DataMem} (hm : m ⊨ A ∗ B ∗ (((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ L) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ B ∗ ((C a b c ∗ L) ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, sepConj_pure_left_comm,
    pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

theorem wpS_open3L {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B L F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ B ∗ ((C a b c ∗ L) ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ (((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ L) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3L hm; h a b c hφ m hm'

/-- The frame of a store call inside the make block: T_GEN, `S_LIT_RES`, the saved words, the H area, `R`. -/
def MkFrame (x : Args) (R : SepProp) (ra : Int64) (t s : MachineData) (g : GenImg) : SepProp :=
  (GenCells s.regs.r14.toBitVec g ∗ LitCell s.regs.r14.toBitVec x.lr) ∗
    (((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r13.toBitVec) ∗
      (X86WP.Heap.pointsToWords32 (s.regs.r14.toBitVec + 8192#64) x.hs ∗ R))

theorem mkframe_any {x : Args} {R : SepProp} {ra : Int64} {t s : MachineData} {g : GenImg} {m : DataMem}
    (hm : m ⊨ anyHeap ∗ MkFrame x R ra t s g) : m ⊨ anyHeap ∗ R := by
  simp only [MkFrame] at hm
  exact any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm)))))

set_option maxHeartbeats 4000000 in
theorem r_mk {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : strLitC.args x t.noMem) (hacc : strLitC.acc x t.noMem) (hstk : StackOK 32 t)
    (hnat : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    (happ : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (pre suf : List Char) (c : Char) (e : Nat) (st : Store) (img : StoreImg2) (g : GenImg) :
    (cuts x R ra t).Region (strLitC.Outcome 32 x R ra t) (.mk pre suf c e st img g) := by
  xenter hk
  obtain ⟨⟨hsp, hal, hbp, h14, h15, hdf, hkept, hbx, h13⟩, h12, hax, inv⟩ := hpre
  obtain ⟨hok0, hlit0, hlen, hslots, hds, hdi⟩ := hargs
  obtain ⟨hsa, hga, hba⟩ := hacc
  have hc32 : c.toNat < 2 ^ 32 := c.val.toBitVec.isLt
  have he32 : e < 2 ^ 32 := (kid_facts2 inv.ok.1 inv.edec).2.2
  have hga' : GenAcc g := by
    show WrOK g.base (8 * 2 ^ g.lg); rw [inv.gb, inv.glg]; exact hga
  have hsa' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img := by
    rw [h14, h15]; exact hsa.of_grow inv.grow
  have hra85 : RdOK (s.regs.r14.toBitVec + 8532#64) 4 :=
    rdok_at hba 340 4 (by rw [h14, BitVec.add_assoc]; rfl) (by omega) (by omega)
  have hra87 : RdOK (s.regs.r14.toBitVec + 8540#64) 4 :=
    rdok_at hba 348 4 (by rw [h14, BitVec.add_assoc]; rfl) (by omega) (by omega)
  xrun hk
  refine X86WP.wpS_callHe (x := (⟨st, img, g, c.toNat, x.lr⟩ : ConLecheX86.F2.Prove.Store.MkNatLit.Args))
    (F := ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ t.regs.r13.toBitVec) ∗
      (X86WP.Heap.pointsToWords32 (s.regs.r14.toBitVec + 8192#64) x.hs ∗ R))
    (by xtgt) hnat ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64, memRegion_zero, emp_sepConj, LMem, Cells, BihCells]
    have e1 : s.regs.rsp.toBitVec - 8 = s.regs.rsp.toBitVec - 8#64 := rfl
    rw [← h14, ← h15, e1]
    exact X86WP.Heap.Entails.of_eq (by ac_rfl)
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    refine ⟨inv.ok, inv.lit, ?_⟩
    show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat = c.toNat
    rw [hax]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  case hacc => exact ⟨hsa', hga'⟩
  case hstk => exact stk_call hstk hsp
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨⟨hg', h14', h15', hdf', hk'⟩, -, -⟩ := hends
    exact Runs.done (Or.inl (Or.inr ⟨⟨hg', h14'.trans h14, h15'.trans h15, hdf',
      hk'.1.trans hkept.1, hk'.2.1.trans hkept.2.1, hk'.2.2.1.trans hkept.2.2.1, hk'.2.2.2.trans hkept.2.2.2⟩,
      any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))⟩))
  case hret =>
    intro s1 _
    refine wpS_open3L (fun st1 img1 g1 hφ => ?_)
    obtain ⟨hmk1, hok1, hgen1, hpay1, hgr1, hg1b, hg1l, hfr1, -⟩ := hφ
    simp only [afterCall] at hmk1
    obtain ⟨hwf1, hX1, hdec1⟩ := ConLecheX86.Link.mkNatLitC2_spec inv.ok.1.wf hmk1
    have hl32 := (kid_facts2 hok1 (by rw [hdec1]; rfl)).2.2
    have hgok1 : GenImgsOK2 st1 img1 g1 := ⟨hok1, hgen1, hpay1⟩
    obtain ⟨eo, heo⟩ : ∃ eo, st1.decodeE x.ofNat = some eo :=
      ⟨_, ConLecheX86.Link.decodeE_ext (inv.ext.trans hX1) hslots.1⟩
    xrun hk
    refine X86WP.wpS_callHe
      (x := (⟨st1, img1, x.ofNat, s1.regs.rax.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args))
      (F := MkFrame x R ra t s g1) (by xtgt) happ ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
    case hd => omega
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64, memRegion_zero, emp_sepConj, MkFrame]
      have e1 : s.regs.rsp.toBitVec - 8 = s.regs.rsp.toBitVec - 8#64 := rfl
      rw [e1]
      exact X86WP.Heap.Entails.of_eq (by ac_rfl)
    case hal => exact hal
    case hdf => rfl
    case hargs =>
      refine ⟨hok1, by rw [heo]; rfl, by rw [hdec1]; rfl, ?_, ?_⟩
      · show (BitVec.setWidth 64 (x.hs.getD 85 0#32)).toNat = (x.hs.getD 85 0#32).toNat
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (x.hs.getD 85 0#32).isLt; omega)]
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = s1.regs.rax.toBitVec.toNat
        simp only [BitVec.toNat_setWidth]; omega
    case hacc =>
      show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1
      exact hsa'.of_grow hgr1
    case hstk => exact stk_call hstk hsp
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
      exact Runs.done (Or.inl (Or.inr ⟨⟨Or.inr (Or.inr ha'), h14'.trans h14, h15'.trans h15, hdf',
        hk'.1.trans hkept.1, hk'.2.1.trans hkept.2.1, hk'.2.2.1.trans hkept.2.2.1, hk'.2.2.2.trans hkept.2.2.2⟩,
        mkframe_any hm'⟩))
    case hret =>
    intro s2 _
    refine wpS_open2 (fun st2 img2 hφ => ?_)
    obtain ⟨hmk2, hok2, hgr2⟩ := hφ
    simp only [afterCall] at hmk2
    obtain ⟨hwf2, hX2, hdec2⟩ := ConLecheX86.Link.mkApp2_spec hwf1 heo hdec1 hmk2
    have hx32 := (kid_facts2 hok2 (by rw [hdec2]; rfl)).2.2
    have hgok2 := gen_mkApp hgok1 hmk2 hok2 hgr2
    obtain ⟨ec, hec⟩ : ∃ ec, st2.decodeE x.consCh = some ec :=
      ⟨_, ConLecheX86.Link.decodeE_ext ((inv.ext.trans hX1).trans hX2) hslots.2.1⟩
    simp only [MkFrame]
    xrun hk
    refine X86WP.wpS_callHe
      (x := (⟨st2, img2, x.consCh, s2.regs.rax.toBitVec.toNat⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args))
      (F := MkFrame x R ra t s g1) (by xtgt) happ ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
    case hd => omega
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64, memRegion_zero, emp_sepConj, MkFrame]
      have e1 : s.regs.rsp.toBitVec - 8 = s.regs.rsp.toBitVec - 8#64 := rfl
      rw [e1]
      exact X86WP.Heap.Entails.of_eq (by ac_rfl)
    case hal => exact hal
    case hdf => rfl
    case hargs =>
      refine ⟨hok2, by rw [hec]; rfl, by rw [hdec2]; rfl, ?_, ?_⟩
      · show (BitVec.setWidth 64 (x.hs.getD 87 0#32)).toNat = (x.hs.getD 87 0#32).toNat
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (x.hs.getD 87 0#32).isLt; omega)]
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = s2.regs.rax.toBitVec.toNat
        simp only [BitVec.toNat_setWidth]; omega
    case hacc =>
      show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img2
      exact hsa'.of_grow (Grow2.trans hgr1 hgr2)
    case hstk => exact stk_call hstk hsp
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
      exact Runs.done (Or.inl (Or.inr ⟨⟨Or.inr (Or.inr ha'), h14'.trans h14, h15'.trans h15, hdf',
        hk'.1.trans hkept.1, hk'.2.1.trans hkept.2.1, hk'.2.2.1.trans hkept.2.2.1, hk'.2.2.2.trans hkept.2.2.2⟩,
        mkframe_any hm'⟩))
    case hret =>
    intro s3 _
    refine wpS_open2 (fun st3 img3 hφ => ?_)
    obtain ⟨hmk3, hok3, hgr3⟩ := hφ
    simp only [afterCall] at hmk3
    obtain ⟨hwf3, hX3, hdec3⟩ := ConLecheX86.Link.mkApp2_spec hwf2 hec hdec2 hmk3
    have ha32 := (kid_facts2 hok3 (by rw [hdec3]; rfl)).2.2
    have hgok3 := gen_mkApp hgok2 hmk3 hok3 hgr3
    obtain ⟨ee, hee⟩ := Option.isSome_iff_exists.1
      (ConLecheX86.Link.isSome_decodeE_ext ((hX1.trans hX2).trans hX3) inv.edec)
    simp only [MkFrame]
    xrun hk
    refine X86WP.wpS_callHe (x := (⟨st3, img3, s3.regs.rax.toBitVec.toNat, e⟩ : ConLecheX86.F2.Prove.Store.MkApp.Args))
      (F := MkFrame x R ra t s g1) (by xtgt) happ ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
    case hd => omega
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppC2, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64, memRegion_zero, emp_sepConj, MkFrame]
      have e1 : s.regs.rsp.toBitVec - 8 = s.regs.rsp.toBitVec - 8#64 := rfl
      rw [e1]
      exact X86WP.Heap.Entails.of_eq (by ac_rfl)
    case hal => exact hal
    case hdf => rfl
    case hargs =>
      refine ⟨hok3, by rw [hdec3]; rfl, by rw [hee]; rfl, ?_, ?_⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat = s3.regs.rax.toBitVec.toNat
        simp only [BitVec.toNat_setWidth]; omega
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec)).toNat = e
        rw [h13]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    case hacc =>
      show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img3
      exact hsa'.of_grow (Grow2.trans (Grow2.trans hgr1 hgr2) hgr3)
    case hstk => exact stk_call hstk hsp
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
      exact Runs.done (Or.inl (Or.inr ⟨⟨Or.inr (Or.inr ha'), h14'.trans h14, h15'.trans h15, hdf',
        hk'.1.trans hkept.1, hk'.2.1.trans hkept.2.1, hk'.2.2.1.trans hkept.2.2.1, hk'.2.2.2.trans hkept.2.2.2⟩,
        mkframe_any hm'⟩))
    case hret =>
    intro s4 _
    refine wpS_open2 (fun st4 img4 hφ => ?_)
    obtain ⟨hmk4, hok4, hgr4⟩ := hφ
    simp only [afterCall] at hmk4
    obtain ⟨hwf4, hX4, hdec4⟩ := ConLecheX86.Link.mkApp2_spec hwf3 hdec3 hee hmk4
    have hr32 := (kid_facts2 hok4 (by rw [hdec4]; rfl)).2.2
    have hgok4 := gen_mkApp hgok3 hmk4 hok4 hgr4
    simp only [MkFrame]
    xrun hk
    refine exit_cut (C := cuts x R ra t) (Cut.loop pre (c :: suf) s4.regs.rax.toBitVec.toNat st4 img4 g1) rfl
      fun m hm => ⟨⟨⟨hsp, hal, hbp, h14, h15, rfl, hkept, hbx, ?_⟩, h12, ?_⟩, ?_, ?_⟩
    · show BitVec.setWidth 64 (BitVec.setWidth 32 s4.regs.rax.toBitVec) = BitVec.ofNat 64 s4.regs.rax.toBitVec.toNat
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    · refine ⟨?_, ?_, hgok4, ?_, ?_, ?_, hg1b.trans inv.gb, hg1l.trans inv.glg,
        (((inv.ext.trans hX1).trans hX2).trans hX3).trans hX4, by rw [hdec4]; rfl⟩
      · rw [← inv.split]; simp
      · rw [foldS_cons, inv.fold]
        simp only [stepS, hmk1, hmk2, hmk3, hmk4]
      · exact lit_mkApp (lit_mkApp (lit_mkApp (lit_mkNatLit inv.lit hmk1) hmk2) hmk3) hmk4
      · exact Grow2.trans (Grow2.trans (Grow2.trans (Grow2.trans inv.grow hgr1) hgr2) hgr3) hgr4
      · exact fresh_mkApp (fresh_mkApp (fresh_mkApp (fresh_mkNatLit inv.fresh inv.ok.1 hmk1 hgr1 hfr1)
          hok1 hmk2 hgr2) hok2 hmk3 hgr3) hok3 hmk4 hgr4
    · show m ⊨ LMem x R ra t img4 g1 _
      simp only [LMem, Cells, BihCells]
      rw [← h14, ← h15]
      exact Satisfies.mono (X86WP.Heap.Entails.of_eq (by ac_rfl)) hm
    · show 2 * (enc pre).length + 1 < 2 * (enc pre).length + 2
      omega

/-! ## The whole function -/

theorem strLit_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.str_lit_to_ctor k)
    (hnat : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    (happ : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app")) :
    strLitC.Meets 32 (Kraken.Labels.label! "str_lit_to_ctor") := by
  rw [code_eq_text] at hk
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun
    | .entry => r_entry hk x R ra t hal hstk hdf hargs hacc
    | .loop pre suf e st img g => r_loop hk x R ra t hargs hacc hstk hnat happ pre suf e st img g
    | .mk pre suf c e st img g => r_mk hk x R ra t hargs hacc hstk hnat happ pre suf c e st img g)
    .entry rfl rfl hmem

end ConLecheX86.F2.Prove.F7.Slc
