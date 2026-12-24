import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import X86WP.Heap.FldSimp
import ConLecheX86.F2.Prove.Env.FactsBits
import ConLecheX86.Prove.Env.FactsTopBV
import ConLecheX86.Prove.Env.FactsOk
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.GivenWords

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt RdOK WrOK)
open ConLecheX86.Model ConLecheX86.Model.Kept ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.F2.Prove.Env.FactsOk

open ConLecheX86.Prove.Env.FactsOk
open ConLecheX86.F2.Prove.Env (EnvRep nw)

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

def b0 : Program := ⸨prog|
env_facts_ok:
  movl 8204(%r14), %ecx
  cmpl $0, 16(%r15,%rcx,4)
  setne %al
  movl 8208(%r14), %ecx
  cmpl $0, 16(%r15,%rcx,4)
  setne %dl
  cmpb %dl, %al
  jne env_facts_ok__fail
  movl 8212(%r14), %ecx
  cmpl $0, 16(%r15,%rcx,4)
  setne %dl
  cmpb %dl, %al
  jne env_facts_ok__fail
  movl 8320(%r14), %ecx
  cmpl $0, 16(%r15,%rcx,4)
  jne env_facts_ok__bool
  movl 8324(%r14), %ecx
  cmpl $0, 16(%r15,%rcx,4)
  je env_facts_ok__slice⸩

def b1 : Program := ⸨prog|
env_facts_ok__bool:
  movl 8364(%r14), %ecx
  cmpl $0, 16(%r15,%rcx,4)
  je env_facts_ok__fail
  movl 8368(%r14), %ecx
  cmpl $0, 16(%r15,%rcx,4)
  je env_facts_ok__fail⸩

def b2 : Program := ⸨prog|
env_facts_ok__slice:
  movq 1256(%r14), %r8
  movq 1248(%r14), %r9
  cmpq %r8, %rdi
  je env_facts_ok__ok⸩

def b3 : Program := ⸨prog|
env_facts_ok__walk:
  movq 0(%rdi), %rax
  movzbl %al, %ecx
  cmpl $6, %ecx
  je env_facts_ok__rec
  cmpl $4, %ecx
  je env_facts_ok__ind⸩

def b4 : Program := ⸨prog|
env_facts_ok__next:
  shrq $32, %rax
  leaq (%rdi,%rax,8), %rdi
  cmpq %r8, %rdi
  jne env_facts_ok__walk⸩

def b5 : Program := ⸨prog|
env_facts_ok__ok:
  movl $1, %eax
  retq⸩

def b6 : Program := ⸨prog|
env_facts_ok__fail:
  xorl %eax, %eax
  retq⸩

def b7 : Program := ⸨prog|
env_facts_ok__rec:
  movl 32(%rdi), %ecx
  testl %ecx, %ecx
  je env_facts_ok__next
  movl 36(%rdi), %edx
  leaq (%r9,%rdx,8), %rdx⸩

def b8 : Program := ⸨prog|
env_facts_ok__rule:
  movl 0(%rdx), %esi
  movl 16(%r15,%rsi,4), %esi
  testl %esi, %esi
  je env_facts_ok__fail
  cmpb $5, 0(%r9,%rsi,8)
  jne env_facts_ok__fail
  addq $16, %rdx
  subq $1, %rcx
  jne env_facts_ok__rule
  jmp env_facts_ok__next⸩

def b9 : Program := ⸨prog|
env_facts_ok__ind:
  movl 40(%rdi), %edx
  testl %edx, %edx
  je env_facts_ok__next
  movl 0(%r9,%rdx,8), %esi
  cmpl $0, 16(%r15,%rsi,4)
  je env_facts_ok__fail
  jmp env_facts_ok__next⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9

/-! ## The contract -/

structure Args where
  S : BitVec 64
  B : BitVec 64
  st : Store
  E0 : EnvT
  E : EnvT
  wk : Wk
  img : StoreImg2
  e : EnvImg
  hs : List (BitVec 32)

/-- **What the call is handed** (besides the registers): the store's and ENV's images stand for `st` and `E`
(an empty overlay); `E` extends `E0` (its first `|E0.consts|` CRECs carry `E0`'s tables); the table decodes (so
every rule's and every table's constructor is a name node); the well-known names in the H slots. -/
structure Static (x : Args) : Prop where
  img : StoreImgOK2 x.st x.img
  rep : EnvRep x.st (EnvV.ofT x.E x.wk) x.img x.e
  le : x.E0.consts.size ≤ x.E.consts.size
  tabs0 : x.E0.tables.toList =
    (List.range x.E0.consts.size).filterMap (tableOfK (EnvV.ofT x.E x.wk) x.e.ews x.e.off)
  dec : (x.E.decode x.st).isSome
  wk : WkOK x.st x.wk
  slots : WkSlots x.hs x.wk
  hlen : 45 ≤ x.hs.length

/-- The memory of a call: the store's cells, ENV's cells and the H area, all read only. -/
def Mem (x : Args) : SepProp :=
  StoreCells2 x.B x.S x.img ∗ EnvCells x.S x.e ∗ X86WP.Heap.pointsToWords32 (x.S + 8192#64) x.hs

/-- The cells the text reads: the arena, `S_ENV_BASE`, `S_ENV_TOP`, ENV, the H area. -/
def Core (x : Args) : SepProp :=
  (X86WP.Heap.pointsToWords32 x.B x.img.us) ∗ ((x.S + 1248#64) ↦₆₄ x.e.eb) ∗
    ((x.S + 1256#64) ↦₆₄ (x.e.eb + BitVec.ofNat 64 (8 * x.e.et))) ∗ (x.e.eb ↦₆₄* x.e.ews) ∗
    X86WP.Heap.pointsToWords32 (x.S + 8192#64) x.hs

/-- The cells it does not read (framed through every region as one atom). -/
def Rest (x : Args) : SepProp :=
  ((x.S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((x.S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((x.S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 x.S x.img.tapp ∗
    HotCellsLam2 x.S x.img.tlam ∗
    HotCellsPi2 x.S x.img.tpi ∗
    ((x.S + 1264#64) ↦₆₄ (x.e.eb + BitVec.ofNat 64 (8 * x.e.ews.length))) ∗
    ((x.S + 536#64) ↦₆₄ BitVec.ofNat 64 x.e.n) ∗ ((x.S + 544#64) ↦₆₄ (x.e.rb + BitVec.ofNat 64 (8 * x.e.rt))) ∗
    ((x.S + 1392#64) ↦₆₄ x.e.rb) ∗ ((x.S + 1400#64) ↦₆₄ x.e.ob) ∗ ((x.S + 1448#64) ↦₆₄ x.e.mb) ∗
    (x.e.ob ↦₆₄* x.e.ows) ∗ (x.e.mb ↦₆₄* x.e.mws) ∗ (x.e.rb ↦₆₄* x.e.rws)

set_option maxRecDepth 4096 in
theorem mem_eq (x : Args) : Mem x = (Core x ∗ Rest x) := by
  simp only [Mem, Core, Rest, StoreCells2, EnvCells]
  ac_rfl

variable [XHost]

/-- **The contract of `env_facts_ok`**: `r14 = S`, `r15 = B`, `rdi` = the start of the first new CREC (the saved
`S_ENV_TOP`); returns `rax = (factsOkH st E0 E wk).toNat`; memory unchanged. -/
def factsOkC : Contract Args where
  pre x _ := Mem x
  args x t := t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧
    t.regs.rdi.toBitVec = x.e.eb + BitVec.ofNat 64 (8 * startOf x.e x.E0.consts.size) ∧ Static x
  post x _ _ := Mem x
  res x _ s := s.regs.rax.toBitVec.toNat = (factsOkH x.st x.E0 x.E x.wk).toNat
  acc x _ := StoreAcc2 x.B x.S x.img ∧ EnvAcc x.e ∧ RdOK (x.S + 8192#64) (4 * x.hs.length)

/-! ## The text's tests, read -/

/-- The test of H slot `i`: the name word of the name in slot `i` is nonzero. -/
def dk (x : Args) (i : Nat) : Bool := nw x.img.us (x.hs.getD i 0#32).toNat != 0

theorem nw_eq (us : List (BitVec 32)) (n : Nat) : nw us n = (us.getD (n + 4) 0#32).toNat := by
  show (u64At us (n + 4)).toNat / 2 ^ 0 % 2 ^ 32 = _
  rw [Nat.pow_zero, Nat.div_one, u64At_low]; rfl

/-- A 32-bit unit's zero test as the test of its number. -/
theorem u32_bne (v : BitVec 32) : (!(v == 0#32)) = (v.toNat != 0) := by
  by_cases h : v = 0#32
  · subst h; rfl
  · have h1 : (v == 0#32) = false := by simpa using h
    have h' : v.toNat ≠ 0 := fun h0 => h (BitVec.eq_of_toNat_eq (by simpa using h0))
    rw [h1]; simp [h']

/-- The name word is zero when the unit the text reads (`16(%r15,%r,4)`) is zero. -/
theorem nw_zero {us : List (BitVec 32)} {n m : Nat} (hm : m = n) (h : us.getD (m + 4) 0#32 = 0#32) :
    nw us n = 0 := by
  rw [nw_eq, ← hm, h]; rfl

/-- The name word is not zero when the unit the text reads is not zero. -/
theorem nw_ne {us : List (BitVec 32)} {n m : Nat} (hm : m = n) (h : (us.getD (m + 4) 0#32 == 0#32) = false) :
    nw us n ≠ 0 := by
  rw [nw_eq, ← hm]
  intro h0
  have : us.getD (m + 4) 0#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
  rw [this] at h; simp at h

theorem raw_b (x : Args) (i : Nat) :
    (!(x.img.us.getD ((BitVec.setWidth 64 (x.hs.getD i 0#32)).toNat + 4) 0#32 == 0#32)) = dk x i := by
  rw [u32_bne, toNat_sw64, dk, nw_eq]

theorem raw_z {x : Args} {i : Nat}
    (h : x.img.us.getD ((BitVec.setWidth 64 (x.hs.getD i 0#32)).toNat + 4) 0#32 = 0#32) : dk x i = false := by
  rw [← raw_b, h]; rfl

theorem raw_nz {x : Args} {i : Nat}
    (h : (x.img.us.getD ((BitVec.setWidth 64 (x.hs.getD i 0#32)).toNat + 4) 0#32 == 0#32) = false) :
    dk x i = true := by
  rw [← raw_b, h]; rfl

theorem raw_eq {x : Args} {i j : Nat}
    (h : BitVec.ofNat 8 (!(x.img.us.getD ((BitVec.setWidth 64 (x.hs.getD i 0#32)).toNat + 4) 0#32 == 0#32)).toNat =
      BitVec.ofNat 8 (!(x.img.us.getD ((BitVec.setWidth 64 (x.hs.getD j 0#32)).toNat + 4) 0#32 == 0#32)).toNat) :
    dk x i = dk x j := by
  rw [ofNat8_eq, raw_b, raw_b] at h; exact h

theorem raw_bne {x : Args} {i j : Nat}
    (h : (BitVec.ofNat 8 (!(x.img.us.getD ((BitVec.setWidth 64 (x.hs.getD i 0#32)).toNat + 4) 0#32 ==
        0#32)).toNat ==
      BitVec.ofNat 8 (!(x.img.us.getD ((BitVec.setWidth 64 (x.hs.getD j 0#32)).toNat + 4) 0#32 ==
        0#32)).toNat) = false) :
    (dk x i == dk x j) = false := by
  rw [ofNat8_beq, raw_b, raw_b] at h; exact h

/-- **D2's check at the entry, in the text's order** (`factsOkH_eq` with the H slots and the name words). -/
theorem facts_entry {x : Args} (hst : Static x) :
    factsOkH x.st x.E0 x.E x.wk = ((dk x 3 == dk x 4) && (dk x 3 == dk x 5) &&
      (!(dk x 32 || dk x 33) || (dk x 43 && dk x 44)) && restOk x.st x.E x.wk x.e x.E0.consts.size) := by
  have hd : ∀ k : WkN, x.E.declared x.st (x.wk.get k) = dk x k.idx := by
    intro k
    rw [declared_eq hst.rep (wk_isN hst.wk k), dk, ← hst.slots k]; rfl
  rw [factsOkH_eq x.st x.E0 x.E x.wk x.e hst.le hst.rep.tables hst.tabs0, natTrioH_eq, boolH,
    hd .natName, hd .natZeroName, hd .natSuccName, hd .natBeqName, hd .natBleName, hd .boolTrueName,
    hd .boolFalseName]
  rfl

/-- The name word of a well-known name lies in the arena (`cmpl $0, 16(%r15,%rcx,4)`'s access). -/
theorem hn_of {x : Args} (hst : Static x) (k : WkN) :
    (BitVec.setWidth 64 (x.hs.getD k.idx 0#32)).toNat + 4 < x.img.us.length := by
  rw [toNat_sw64]
  have h1 := hst.slots k
  obtain ⟨v, hv⟩ := wk_isN hst.wk k
  have h2 := name_word_lt' hst.img hv
  unfold hsl at h1; omega

/-! ## The walk's positions -/

theorem next_at {x : Args} (hst : Static x) {i : Nat} (hi : i < x.E.consts.size) {a b : BitVec 64}
    (ha : a.toNat = b.toNat + 8 * startOf x.e i) (hb : b = x.e.eb) :
    a + (x.e.ews.getD ((a - b).toNat / 8) 0#64 >>> 32) * 8#64
      = x.e.eb + BitVec.ofNat 64 (8 * startOf x.e (i + 1)) := by
  subst hb
  have hix : (a - x.e.eb).toNat / 8 = startOf x.e i := by rw [idx_sub ha]; omega
  have hs1 := startOf_succ hst.rep hi
  have hs2 := startOf_le hst.rep (show i + 1 ≤ x.E.consts.size by omega)
  have hel := hst.rep.et_le
  have hgp := hst.rep.eb_geom.1
  have hgl := hst.rep.eb_geom.2
  have hle : x.e.eb.toNat + 8 * x.e.ews.length ≤ 2 ^ 64 := by omega
  have hc : (x.e.ews.getD (startOf x.e i) 0#64 >>> 32).toNat = crecSize x.e.ews (startOf x.e i) := shr32 _
  have hcl : crecSize x.e.ews (startOf x.e i) < 2 ^ 32 := by rw [← hc, shr32]; exact ConLecheX86.Prove.Env.FactsOk.fld_lt _ 32 32
  have hs : 8 * startOf x.e (i + 1) < 2 ^ 64 := by omega
  rw [hix]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt (show (8 : Nat) < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show (x.e.ews.getD (startOf x.e i) 0#64 >>> 32).toNat * 8 < 2 ^ 64 by omega)]
  congr 1
  omega

/-- **Two ENV positions are the same 64-bit word exactly when they are the same index.** What the walk's end
test needs once the positions are BitVec terms: the code compares the next position with `S_ENV_TOP` as words,
and `8 * s`, `8 * t` are below `C_ENV`, so no two positions of the area collide. -/
theorem env_pos_inj {x : Args} (hst : Static x) {s t : Nat} (hs : s ≤ x.e.et) (ht : t ≤ x.e.et) :
    x.e.eb + BitVec.ofNat 64 (8 * s) = x.e.eb + BitVec.ofNat 64 (8 * t) ↔ s = t := by
  have hel := hst.rep.et_le
  have hgp := hst.rep.eb_geom.1
  have hgl := hst.rep.eb_geom.2
  constructor
  · intro h
    have h1 : (BitVec.ofNat 64 (8 * s) : BitVec 64) = BitVec.ofNat 64 (8 * t) := by
      have := congrArg (fun z => z - x.e.eb) h
      simpa using this
    have h2 := congrArg BitVec.toNat h1
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 * s < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 8 * t < 2 ^ 64 by omega)] at h2
    omega
  · intro h; rw [h]

/-- The Nat form of an ENV position, back from the BitVec form, for a position that is a CREC and not the end.
This is where the walk recovers what `next_at` used to give it outright. -/
theorem pos_toNat {x : Args} (hst : Static x) {i : Nat} (hi : i < x.E.consts.size) :
    (x.e.eb + BitVec.ofNat 64 (8 * startOf x.e i)).toNat = x.e.eb.toNat + 8 * startOf x.e i := by
  have ho := startOf_lt hst.rep hi
  have hel := hst.rep.et_le
  have hgl := hst.rep.eb_geom.2
  exact add_c (a := x.e.eb) (c := 8 * startOf x.e i) (by omega)

theorem walk_next {x : Args} (hst : Static x) {i : Nat}
    (h : startOf x.e (i + 1) ≠ x.e.et) : i + 1 < x.E.consts.size := by
  rcases Nat.lt_or_ge (i + 1) x.E.consts.size with h1 | h1
  · exact h1
  · exfalso; apply h
    have : startOf x.e (i + 1) = startOf x.e x.E.consts.size := by
      have hl : x.e.off.length = x.E.consts.size := hst.rep.off_len
      unfold startOf
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    rw [this, startOf_size hst.rep]

theorem walk_last {x : Args} (hst : Static x) {i : Nat} (hi : i < x.E.consts.size)
    (h : startOf x.e (i + 1) = x.e.et) : i + 1 = x.E.consts.size := by
  rcases Nat.lt_or_ge (i + 1) x.E.consts.size with h1 | h1
  · have := startOf_lt hst.rep h1; omega
  · omega

/-! ## The memory at the cuts -/

/-- `Core` with the registers that hold its bases (`r15`, `r14`, `r9`). -/
def CoreAt (x : Args) (b s p : BitVec 64) : SepProp :=
  (X86WP.Heap.pointsToWords32 b x.img.us) ∗ ((s + 1248#64) ↦₆₄ p) ∗ ((s + 1256#64) ↦₆₄ (p + BitVec.ofNat 64 (8 * x.e.et))) ∗
    (p ↦₆₄* x.e.ews) ∗ X86WP.Heap.pointsToWords32 (s + 8192#64) x.hs

theorem cut_mem {x : Args} {R : SepProp} {ra : Int64} {m : DataMem} {r b s p : BitVec 64}
    (hb : b = x.B) (hs : s = x.S) (hp : p = x.e.eb)
    (h : m ⊨ (r ↦₆₄ ra.toBitVec) ∗ ((CoreAt x b s p ∗ Rest x) ∗ R)) :
    m ⊨ (r ↦₆₄ ra.toBitVec) ∗ ((Core x ∗ Rest x) ∗ R) := by
  subst hb hs hp
  exact h

/-! ## The cut table -/

/-- What holds at every cut besides the cut's own facts. -/
abbrev Base (x : Args) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧ Static x ∧ factsOkC.acc x s ∧
    RdOK s.regs.rsp.toBitVec 8

/-- The walk's registers at constant `i`: `rdi` its CREC, `r8` = `S_ENV_TOP`, `r9` = `S_ENV_BASE`.

`r8` is stated as a 64-bit WORD, not as a number: `S_ENV_TOP` is the one-past-the-last position of the ENV
area, which may be the very top of the address space, where the number `eb.toNat + 8 * et` is `2 ^ 64` and the
register holds `0`. `rdi` keeps its Nat form: at a walk cut `i` is a CREC, so
`startOf e i + 6 ≤ et` and that position is strictly inside the area. -/
abbrev WalkRegs (x : Args) (i : Nat) (s : MachineData) : Prop :=
  x.E0.consts.size ≤ i ∧ i < x.E.consts.size ∧
    s.regs.rdi.toBitVec.toNat = x.e.eb.toNat + 8 * startOf x.e i ∧
    s.regs.r8.toBitVec = x.e.eb + BitVec.ofNat 64 (8 * x.e.et) ∧ s.regs.r9.toBitVec = x.e.eb

/-- The word offset of recursor CREC `i`'s rules (c4's high half). -/
def rulesAt (x : Args) (i : Nat) : Nat := fld (x.e.ews.getD (startOf x.e i + 4) 0) 32 32

/-- `rdi` at the entry: the saved `S_ENV_TOP`. -/
abbrev Rdi0 (x : Args) (s : MachineData) : Prop :=
  s.regs.rdi.toBitVec = x.e.eb + BitVec.ofNat 64 (8 * startOf x.e x.E0.consts.size)

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "env_facts_ok" | .bool => "env_facts_ok__bool" | .slice => "env_facts_ok__slice"
    | .walk _ => "env_facts_ok__walk" | .rule _ _ => "env_facts_ok__rule"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        factsOkC.args x s ∧ factsOkC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .bool => fun s => Base x t s ∧ Rdi0 x s ∧
        factsOkH x.st x.E0 x.E x.wk = (dk x 43 && dk x 44 && restOk x.st x.E x.wk x.e x.E0.consts.size)
    | .slice => fun s => Base x t s ∧ Rdi0 x s ∧
        factsOkH x.st x.E0 x.E x.wk = restOk x.st x.E x.wk x.e x.E0.consts.size
    | .walk i => fun s => Base x t s ∧ WalkRegs x i s ∧
        factsOkH x.st x.E0 x.E x.wk = restOk x.st x.E x.wk x.e i
    | .rule i j => fun s => Base x t s ∧ WalkRegs x i s ∧
        ∃ v mI rP isK rules, x.E.consts[i]? = some (.recInfo v mI rP isK rules) ∧ j < rules.length ∧
          kindOf x.e.ews (startOf x.e i) = 6 ∧
          s.regs.rcx.toBitVec.toNat = rules.length - j ∧
          s.regs.rdx.toBitVec.toNat = x.e.eb.toNat + 8 * (rulesAt x i + 2 * j) ∧
          s.regs.rax.toBitVec = x.e.ews.getD (startOf x.e i) 0 ∧
          factsOkH x.st x.E0 x.E x.wk = (rulesOk x.st x.E rules j && restOk x.st x.E x.wk x.e (i + 1))
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((Core x ∗ Rest x) ∗ R))
  meas
    | .entry => fun _ => (x.E.consts.size + 1) * 2 ^ 33 + 3
    | .bool => fun _ => (x.E.consts.size + 1) * 2 ^ 33 + 2
    | .slice => fun _ => (x.E.consts.size + 1) * 2 ^ 33 + 1
    | .walk i => fun _ => (x.E.consts.size - i) * 2 ^ 33 + 2 ^ 32
    | .rule i j => fun _ => (x.E.consts.size - i) * 2 ^ 33 + (2 ^ 32 - 1 - j)

/-- A return of `env_facts_ok`: what the contract's outcome asks, from the result and the memory. -/
theorem fo_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec.toNat = (factsOkH x.st x.E0 x.E x.wk).toNat)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((Core x ∗ Rest x) ∗ R)) :
    factsOkC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  simp only [factsOkC, BitVec.sub_zero, mem_eq, memRegion_zero, SepProp.emp_sepConj]
  exact SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) (by
      simpa only [memRegion_zero, SepProp.emp_sepConj] using hm)

/-- The word `c(%r14)` as the entry `i` of the handle table. -/
theorem hs_rd {P F : SepProp} {S : BitVec 64} {hs : List (BitVec 32)} (c i : Nat)
    (h : P ⊢ (X86WP.Heap.pointsToWords32 (S + 8192#64) hs) ∗ F) (hi : i < hs.length) (hc : c = 8192 + 4 * i) (hc2 : c < 2 ^ 32) :
    MemRd (Satisfies P) (S + BitVec.ofNat 64 c) .W32 (hs.getD i 0#32) := by
  have := X86WP.Heap.MemRd.of_words32_in (ea := S + BitVec.ofNat 64 c) (off := 4 * i) h
    (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by omega) (by omega)
  rwa [show 4 * i / 4 = i by omega] at this

/-- The access check of `hs_rd`. -/
theorem hs_acc {S : BitVec 64} {n : Nat} (c i : Nat) (h : RdOK (S + 8192#64) (4 * n)) (hi : i < n) (hc : c = 8192 + 4 * i) (hc2 : c < 2 ^ 32) :
    RdOK (S + BitVec.ofNat 64 c) 4 :=
  RdOK.within h (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

/-- The block of an IND record stands behind the nine others. -/
theorem at_b9 {k : Nat} (hk : XInfixAt code k) :
    XInfixAt b9 (k + (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8).length) := by
  unfold code at hk
  exact X86WP.Loop.infix_right_at hk rfl

/-- The access check of `cmpl $0, 16(%r15,%r,4)` for a name id `v` of 32 bits. -/
theorem us_acc {B : BitVec 64} {v : BitVec 32} {L : Nat} (h : RdOK B (4 * L)) (hv : (BitVec.setWidth 64 v).toNat + 4 < L) :
    RdOK (B + BitVec.setWidth 64 v * 4#64 + 16#64) 4 := by
  have := v.isLt
  rw [BitVec.toNat_setWidth] at hv
  exact RdOK.within h (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_setWidth]; omega)

/-- The access check of a load of `n` bytes at `(%r9,%r,8)`, for an index `v` of 32 bits. -/
theorem ws_acc {A : BitVec 64} {v : BitVec 32} {L n : Nat} (hn : n ≤ 8) (h : RdOK A (8 * L)) (hv : (BitVec.setWidth 64 v).toNat < L) :
    RdOK (A + BitVec.setWidth 64 v * 8#64) n := by
  have := v.isLt
  rw [BitVec.toNat_setWidth] at hv
  exact RdOK.within h (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_setWidth]; omega)

/-- The place of `(%r9,%r,8)` in the list at `r9`. -/
theorem ws_off {A : BitVec 64} {v : BitVec 32} : (A + BitVec.setWidth 64 v * 8#64 - A).toNat = 8 * (BitVec.setWidth 64 v).toNat := by
  have := v.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_setWidth]; omega

/-! ## The regions -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (factsOkC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨h14, h15, hdi, hst⟩, ⟨hsA, heA, hhA⟩, hrS⟩ := hpre
  have hrB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := h15 ▸ hsA.2.1
  have hrH : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x.hs.length) := h14 ▸ hhA
  simp only [Core]
  rw [← h14, ← h15]
  have hn3 : (BitVec.setWidth 64 (x.hs.getD 3 0#32)).toNat + 4 < x.img.us.length := hn_of hst .natName
  have hn4 : (BitVec.setWidth 64 (x.hs.getD 4 0#32)).toNat + 4 < x.img.us.length := hn_of hst .natZeroName
  have hn5 : (BitVec.setWidth 64 (x.hs.getD 5 0#32)).toNat + 4 < x.img.us.length := hn_of hst .natSuccName
  have hn32 : (BitVec.setWidth 64 (x.hs.getD 32 0#32)).toNat + 4 < x.img.us.length := hn_of hst .natBeqName
  have hn33 : (BitVec.setWidth 64 (x.hs.getD 33 0#32)).toNat + 4 < x.img.us.length := hn_of hst .natBleName
  have hlen := hst.hlen
  xstep 1
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 8204 3 (by xent) (Nat.lt_of_lt_of_le (by decide) hlen) rfl (by decide))
    (hs_acc 8204 3 hrH (Nat.lt_of_lt_of_le (by decide) hlen) rfl (by decide)))) WrM.reg32 ?_
  xnorm
  have c3 := us_acc hrB hn3
  refine ConLecheX86.F2.Store.Given.wpS_rd (ConLecheX86.F2.Store.Given.rd_unit 16 4 (by xent) rfl hn3) (fun g3 => ?_)
  xstep 2
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 8208 4 (by xent) (Nat.lt_of_lt_of_le (by decide) hlen) rfl (by decide))
    (hs_acc 8208 4 hrH (Nat.lt_of_lt_of_le (by decide) hlen) rfl (by decide)))) WrM.reg32 ?_
  xnorm
  have c4 := us_acc hrB hn4
  refine ConLecheX86.F2.Store.Given.wpS_rd (ConLecheX86.F2.Store.Given.rd_unit 16 4 (by xent) rfl hn4) (fun g4 => ?_)
  xstep 4
  rotate_left
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 8212 5 (by xent) (Nat.lt_of_lt_of_le (by decide) hlen) rfl (by decide))
    (hs_acc 8212 5 hrH (Nat.lt_of_lt_of_le (by decide) hlen) rfl (by decide)))) WrM.reg32 ?_
  xnorm
  have c5 := us_acc hrB hn5
  refine ConLecheX86.F2.Store.Given.wpS_rd (ConLecheX86.F2.Store.Given.rd_unit 16 4 (by xent) rfl hn5) (fun g5 => ?_)
  xstep 4
  rotate_left
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 8320 32 (by xent) (Nat.lt_of_lt_of_le (by decide) hlen) rfl (by decide))
    (hs_acc 8320 32 hrH (Nat.lt_of_lt_of_le (by decide) hlen) rfl (by decide)))) WrM.reg32 ?_
  xnorm
  have c32 := us_acc hrB hn32
  refine ConLecheX86.F2.Store.Given.wpS_rd (ConLecheX86.F2.Store.Given.rd_unit 16 4 (by xent) rfl hn32) (fun g32 => ?_)
  xstep 2
  rotate_left
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 8324 33 (by xent) (Nat.lt_of_lt_of_le (by decide) hlen) rfl (by decide))
    (hs_acc 8324 33 hrH (Nat.lt_of_lt_of_le (by decide) hlen) rfl (by decide)))) WrM.reg32 ?_
  xnorm
  have c33 := us_acc hrB hn33
  refine ConLecheX86.F2.Store.Given.wpS_rd (ConLecheX86.F2.Store.Given.rd_unit 16 4 (by xent) rfl hn33) (fun g33 => ?_)
  xstep 2
  rotate_right
  all_goals have hrS1 := hrS
  all_goals xrun hk
  ·
    rename_i h1 h2 h3
    xcut .bool
    · exact ⟨⟨hsp, hsaved, hdf, hkept, h14, h15, hst, ⟨hsA, heA, hhA⟩, hrS⟩, hdi,
        (facts_entry hst).trans (entry_bool (raw_eq h1) (raw_eq h2) (Or.inl (raw_nz h3)))⟩
    · exact cut_mem h15 h14 rfl hm
    · omega
  ·
    rename_i h1 h2 h3 h4
    xcut .slice
    · exact ⟨⟨hsp, hsaved, hdf, hkept, h14, h15, hst, ⟨hsA, heA, hhA⟩, hrS⟩, hdi,
        (facts_entry hst).trans (entry_slice (raw_eq h1) (raw_eq h2) (raw_z h3) (raw_z h4))⟩
    · exact cut_mem h15 h14 rfl hm
    · omega
  ·
    rename_i h1 h2 h3 h4
    xcut .bool
    · exact ⟨⟨hsp, hsaved, hdf, hkept, h14, h15, hst, ⟨hsA, heA, hhA⟩, hrS⟩, hdi,
        (facts_entry hst).trans (entry_bool (raw_eq h1) (raw_eq h2) (Or.inr (raw_nz h4)))⟩
    · exact cut_mem h15 h14 rfl hm
    · omega
  ·
    rename_i h1 _
    xend
    refine fo_ret ?_ hdf hsaved hkept ?_ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
    · show (0#64 : BitVec 64).toNat = _
      rw [facts_entry hst, entry_fail1 (raw_bne h1)]
      all_goals rfl
    · rw [h14, h15, hsp] at hm; exact hm
  ·
    rename_i _ h2 _
    xend
    refine fo_ret ?_ hdf hsaved hkept ?_ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
    · show (0#64 : BitVec 64).toNat = _
      rw [facts_entry hst, entry_fail2 (raw_bne h2)]
      all_goals rfl
    · rw [h14, h15, hsp] at hm; exact hm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_bool {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (factsOkC.Outcome 0 x R ra t) .bool := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, h14, h15, hst, ⟨hsA, heA, hhA⟩, hrS⟩, hdi, heq⟩ := hpre
  have hrB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := h15 ▸ hsA.2.1
  have hrH : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x.hs.length) := h14 ▸ hhA
  simp only [Core]
  rw [← h14, ← h15]
  have hn43 : (BitVec.setWidth 64 (x.hs.getD 43 0#32)).toNat + 4 < x.img.us.length := hn_of hst .boolTrueName
  have hn44 : (BitVec.setWidth 64 (x.hs.getD 44 0#32)).toNat + 4 < x.img.us.length := hn_of hst .boolFalseName
  have hlen := hst.hlen
  xstep 1
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 8364 43 (by xent) (Nat.lt_of_lt_of_le (by decide) hlen) rfl (by decide))
    (hs_acc 8364 43 hrH (Nat.lt_of_lt_of_le (by decide) hlen) rfl (by decide)))) WrM.reg32 ?_
  xnorm
  have c43 := us_acc hrB hn43
  refine ConLecheX86.F2.Store.Given.wpS_rd (ConLecheX86.F2.Store.Given.rd_unit 16 4 (by xent) rfl hn43) (fun g43 => ?_)
  xstep 2
  rotate_left
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
    (hs_rd (hs := x.hs) (S := s.regs.r14.toBitVec) 8368 44 (by xent) (Nat.lt_of_lt_of_le (by decide) hlen) rfl (by decide))
    (hs_acc 8368 44 hrH (Nat.lt_of_lt_of_le (by decide) hlen) rfl (by decide)))) WrM.reg32 ?_
  xnorm
  have c44 := us_acc hrB hn44
  refine ConLecheX86.F2.Store.Given.wpS_rd (ConLecheX86.F2.Store.Given.rd_unit 16 4 (by xent) rfl hn44) (fun g44 => ?_)
  xstep 2
  rotate_left
  all_goals have hrS1 := hrS
  all_goals xrun hk
  ·
    rename_i h1 h2
    xcut .slice
    · refine ⟨⟨hsp, hsaved, hdf, hkept, h14, h15, hst, ⟨hsA, heA, hhA⟩, hrS⟩, hdi, ?_⟩
      rw [heq, raw_nz h1, raw_nz h2]
      all_goals rfl
    · exact cut_mem h15 h14 rfl hm
    · omega
  ·
    rename_i h1 _
    xend
    refine fo_ret ?_ hdf hsaved hkept ?_ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
    · show (0#64 : BitVec 64).toNat = _
      rw [heq, raw_z h1]
      all_goals rfl
    · rw [h14, h15, hsp] at hm; exact hm
  ·
    rename_i h1 h2 _
    xend
    refine fo_ret ?_ hdf hsaved hkept ?_ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
    · show (0#64 : BitVec 64).toNat = _
      rw [heq, raw_nz h1, raw_z h2]
      all_goals rfl
    · rw [h14, h15, hsp] at hm; exact hm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_slice {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (factsOkC.Outcome 0 x R ra t) .slice := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, h14, h15, hst, ⟨hsA, heA, hhA⟩, hrS⟩, hdi, heq⟩ := hpre
  have hrS0 : RdOK s.regs.r14.toBitVec 4096 := h14 ▸ RdOK.of_wr hsA.1
  simp only [Core]
  rw [← h14, ← h15]
  have hg : 0 < x.e.eb.toNat ∧ x.e.eb.toNat + 8 * x.e.ews.length ≤ 2 ^ 64 :=
    ⟨hst.rep.eb_geom.1, by have := hst.rep.eb_geom.2; omega⟩
  have hle := hst.rep.et_le
  have hi0 := hst.le
  have hs0 := startOf_le hst.rep hi0
  have hrS1 := hrS
  have e1256 : RdOK (s.regs.r14.toBitVec + BitVec.ofNat 64 1256) 8 := ConLecheX86.F2.Store.Given.wd_acc hrS0 (ConLecheX86.F2.Store.Given.wd_c_off (by decide)) (by decide)
  have e1248 : RdOK (s.regs.r14.toBitVec + BitVec.ofNat 64 1248) 8 := ConLecheX86.F2.Store.Given.wd_acc hrS0 (ConLecheX86.F2.Store.Given.wd_c_off (by decide)) (by decide)
  xrun hk
  ·
    rename_i hne
    have hne' : startOf x.e x.E0.consts.size ≠ x.e.et := ne_of_beq_addr hdi rfl hne
    have hlt : x.E0.consts.size < x.E.consts.size := by
      rcases Nat.lt_or_ge x.E0.consts.size x.E.consts.size with h | h
      · exact h
      · exfalso; apply hne'
        have : x.E0.consts.size = x.E.consts.size := by omega
        rw [this, startOf_size hst.rep]
    have hdiN : s.regs.rdi.toBitVec.toNat = x.e.eb.toNat + 8 * startOf x.e x.E0.consts.size := by
      have := startOf_lt hst.rep hlt
      rw [hdi]; exact addr_toNat hg.2 (by omega)
    xcut .walk x.E0.consts.size
    · exact ⟨⟨hsp, hsaved, hdf, hkept, h14, h15, hst, ⟨hsA, heA, hhA⟩, hrS⟩,
        ⟨Nat.le_refl _, hlt, hdiN, rfl, rfl⟩, heq⟩
    · exact cut_mem h15 h14 rfl hm
    · omega
  ·
    rename_i heqt
    have hh : startOf x.e x.E0.consts.size = x.e.et :=
      addr_inj hg.1 hg.2 (by omega) hle (hdi.symm.trans heqt)
    have hn : x.E0.consts.size = x.E.consts.size := by
      rcases Nat.lt_or_ge x.E0.consts.size x.E.consts.size with h | h
      · have := startOf_lt hst.rep h; omega
      · omega
    xend
    refine fo_ret ?_ hdf hsaved hkept ?_ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
    · show (1#64 : BitVec 64).toNat = _
      rw [heq, hn, restOk_end]
      all_goals rfl
    · rw [h14, h15, hsp] at hm; exact hm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_walk {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (i : Nat) :
    (cuts x R ra t).Region (factsOkC.Outcome 0 x R ra t) (.walk i) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, h14, h15, hst, ⟨hsA, heA, hhA⟩, hrS⟩, ⟨hi0, hi, hdi, hr8, hr9⟩, heq⟩ := hpre
  have hrB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := h15 ▸ hsA.2.1
  have hrE : RdOK s.regs.r9.toBitVec (8 * x.e.ews.length) := RdOK.of_wr (hr9 ▸ heA.1)
  simp only [Core]
  rw [← h14, ← h15, ← hr9]
  have hdi9 : s.regs.rdi.toBitVec.toNat = s.regs.r9.toBitVec.toNat + 8 * startOf x.e i := by rw [hr9]; exact hdi
  have hr89 : s.regs.r8.toBitVec = s.regs.r9.toBitVec + BitVec.ofNat 64 (8 * x.e.et) := by rw [hr9]; exact hr8
  have hcr := crec_at hst.rep hi
  have ho := startOf_lt hst.rep hi
  have hle := hst.rep.et_le
  have hg := hst.rep.eb_geom
  have hix0 : (s.regs.rdi.toBitVec - s.regs.r9.toBitVec).toNat / 8 = startOf x.e i := by
    rw [idx_sub hdi9]; omega
  have ix32 : (s.regs.rdi.toBitVec + 32#64 - s.regs.r9.toBitVec).toNat / 8 = startOf x.e i + 4 := by
    rw [idx_add_sub (c := 32) hdi9 (by omega)]; omega
  have ix40 : (s.regs.rdi.toBitVec + 40#64 - s.regs.r9.toBitVec).toNat / 8 = startOf x.e i + 5 := by
    rw [idx_add_sub (c := 40) hdi9 (by omega)]; omega
  have hnx := next_at hst hi hdi9 hr9
  have hckind : kindOf x.e.ews (startOf x.e i) = ckind x.E.consts[i] := kindOf_crec hcr.2
  have o0 : (s.regs.rdi.toBitVec - s.regs.r9.toBitVec).toNat = 8 * startOf x.e i := idx_sub hdi9
  have o32 : (s.regs.rdi.toBitVec + 32#64 - s.regs.r9.toBitVec).toNat = 8 * (startOf x.e i + 4) := by
    rw [idx_add_sub (c := 32) hdi9 (by omega)]; omega
  have o36 : (s.regs.rdi.toBitVec + 36#64 - s.regs.r9.toBitVec).toNat = 8 * (startOf x.e i + 4) + 4 := by
    rw [idx_add_sub (c := 36) hdi9 (by omega)]; omega
  have o40 : (s.regs.rdi.toBitVec + 40#64 - s.regs.r9.toBitVec).toNat = 8 * (startOf x.e i + 5) := by
    rw [idx_add_sub (c := 40) hdi9 (by omega)]; omega
  have b0 : RdOK s.regs.rdi.toBitVec 8 := RdOK.within hrE (by rw [o0]; omega)
  have b32 : RdOK (s.regs.rdi.toBitVec + 32#64) 4 := RdOK.within hrE (by rw [o32]; omega)
  have b36 : RdOK (s.regs.rdi.toBitVec + 36#64) 4 := RdOK.within hrE (by rw [o36]; omega)
  have b40 : RdOK (s.regs.rdi.toBitVec + 40#64) 4 := RdOK.within hrE (by rw [o40]; omega)
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_rd (X86WP.Heap.MemRd.of_words64_in_low (w := .W32) (a := s.regs.r9.toBitVec) (ws := x.e.ews)
    (by xent) rfl (by rw [o40]; omega) (by rw [o40]; omega)) (fun g40 => ?_)
  refine ConLecheX86.F2.Store.Given.wpS_rd (X86WP.Heap.MemRd.of_words64_in_at (w := .W32) (a := s.regs.r9.toBitVec) (ws := x.e.ews)
    (by xent) rfl (by rw [o36]; show (8 * _ + 4) % 8 + 4 ≤ 8; omega) (by rw [o36]; omega)) (fun g36 => ?_)
  refine ConLecheX86.F2.Store.Given.wpS_rd (X86WP.Heap.MemRd.of_words64_in_low (w := .W32) (a := s.regs.r9.toBitVec) (ws := x.e.ews)
    (by xent) rfl (by rw [o32]; omega) (by rw [o32]; omega)) (fun g32 => ?_)
  refine ConLecheX86.F2.Store.Given.wpS_rd (X86WP.Heap.MemRd.of_words64_in (a := s.regs.r9.toBitVec) (ws := x.e.ews)
    (by xent) rfl (by rw [o0]; omega) (by rw [o0]; omega)) (fun g0 => ?_)
  have hrS1 := hrS
  xstep 5
  focus xrun hk
  rotate_left 3
  xstep 2
  focus
    refine X86WP.Loop.exit_goto_at (at_b9 hk) (X86WP.Loop.label_head (at_b9 hk) rfl) rfl ?_
    xstep 4
    rotate_left 1
  rotate_left 1
  focus xrun hk
  rotate_left 2
  focus xrun hk
  rotate_left 2
  ·
    rename_i hk6 _ hcnt
    have hk6' : kindOf x.e.ews (startOf x.e i) = 6 :=
      (byte_eq_iff (x.e.ews.getD (startOf x.e i) 0#64) 6 (by decide)).1 (by rw [hix0] at hk6; exact hk6)
    obtain ⟨v, mI, rP, isK, rules, hceq, hlen, hall⟩ := rec_at hst.rep hst.dec hi hk6'
    have hlen' : fld (x.e.ews.getD (startOf x.e i + 4) 0#64) 0 32 = rules.length := hlen
    have hpos : 0 < rules.length := by
      have := lo32_ne_zero _ hcnt; rw [ix32] at this; omega
    obtain ⟨hb0, -, -⟩ := hall 0 hpos
    have hb0' : rulesAt x i + 2 * 0 + 2 ≤ x.e.et := hb0
    have h36 : (s.regs.rdi.toBitVec + 36#64 - s.regs.r9.toBitVec).toNat = 8 * (startOf x.e i + 4) + 4 := by
      rw [idx_add_sub (c := 36) hdi9 (by omega)]; omega
    have hv : _ = rulesAt x i := hi32_at x.e.ews h36
    xcut .rule i 0
    · refine ⟨⟨hsp, hsaved, hdf, hkept, h14, h15, hst, ⟨hsA, heA, hhA⟩, hrS⟩, ⟨hi0, hi, hdi, hr8, hr9⟩,
        v, mI, rP, isK, rules, by rw [Array.getElem?_eq_getElem hi, hceq], hpos, hk6', ?_, ?_, ?_, ?_⟩
      · rw [lo32_64, ix32]
        omega
      · rw [add_mul8 (a := s.regs.r9.toBitVec), hv, hr9]
        all_goals first | omega | (rw [hv, hr9]; omega)
      · rw [hix0]
        all_goals rfl
      · simp only [heq, restOk_step _ _ _ _ hi, hceq, recRulesH_rec, tabOk_of_ne hst.rep hi (by omega),
          Bool.and_true]
    · exact cut_mem h15 h14 hr9 hm
    · omega
  ·
    rename_i hk6 _ hz _ _ hne
    have hk6' : kindOf x.e.ews (startOf x.e i) = 6 :=
      (byte_eq_iff (x.e.ews.getD (startOf x.e i) 0#64) 6 (by decide)).1 (by rw [hix0] at hk6; exact hk6)
    obtain ⟨v, mI, rP, isK, rules, hceq, hlen, -⟩ := rec_at hst.rep hst.dec hi hk6'
    have hlen' : fld (x.e.ews.getD (startOf x.e i + 4) 0#64) 0 32 = rules.length := hlen
    have hlen0 : rules.length = 0 := by
      have := lo32_eq_zero _ hz; rw [ix32] at this; omega
    have hr0 : rulesOk x.st x.E rules 0 = true := by
      have := rulesOk_end x.st x.E rules; rwa [hlen0] at this
    have hpart : factsOkH x.st x.E0 x.E x.wk = restOk x.st x.E x.wk x.e (i + 1) := by
      simp only [heq, restOk_step _ _ _ _ hi, hceq, recRulesH_rec, tabOk_of_ne hst.rep hi (by omega), hr0,
        Bool.true_and]
    have hne2 : startOf x.e (i + 1) ≠ x.e.et := fun hEq => addr_ne_of_beq hne (by rw [hnx, hr8, hEq])
    have hi1 := walk_next hst hne2
    have hnxN := (congrArg BitVec.toNat hnx).trans (pos_toNat hst hi1)
    xcut .walk (i + 1)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, h14, h15, hst, ⟨hsA, heA, hhA⟩, hrS⟩, ⟨by omega, hi1, hnxN, hr8, hr9⟩,
        hpart⟩
    · exact cut_mem h15 h14 hr9 hm
    · omega
  ·
    rename_i hk6 _ hz _ _ heqr
    have hk6' : kindOf x.e.ews (startOf x.e i) = 6 :=
      (byte_eq_iff (x.e.ews.getD (startOf x.e i) 0#64) 6 (by decide)).1 (by rw [hix0] at hk6; exact hk6)
    obtain ⟨v, mI, rP, isK, rules, hceq, hlen, -⟩ := rec_at hst.rep hst.dec hi hk6'
    have hlen' : fld (x.e.ews.getD (startOf x.e i + 4) 0#64) 0 32 = rules.length := hlen
    have hlen0 : rules.length = 0 := by
      have := lo32_eq_zero _ hz; rw [ix32] at this; omega
    have hr0 : rulesOk x.st x.E rules 0 = true := by
      have := rulesOk_end x.st x.E rules; rwa [hlen0] at this
    have hpart : factsOkH x.st x.E0 x.E x.wk = restOk x.st x.E x.wk x.e (i + 1) := by
      simp only [heq, restOk_step _ _ _ _ hi, hceq, recRulesH_rec, tabOk_of_ne hst.rep hi (by omega), hr0,
        Bool.true_and]
    have he2 : startOf x.e (i + 1) = x.e.et :=
      (env_pos_inj hst (startOf_le hst.rep (by omega)) (Nat.le_refl _)).1 (by rw [← hnx, ← hr8]; exact heqr)
    have hl := walk_last hst hi he2
    xend
    refine fo_ret ?_ hdf hsaved hkept ?_ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
    · show (1#64 : BitVec 64).toNat = _
      rw [hpart, hl, restOk_end]
      all_goals rfl
    · rw [h14, h15, hsp, hr9] at hm; exact hm
  ·
    rename_i hn6 hk4 _ h5nz
    have hk4' : kindOf x.e.ews (startOf x.e i) = 4 :=
      (byte_eq_iff (x.e.ews.getD (startOf x.e i) 0#64) 4 (by decide)).1 (by rw [hix0] at hk4; exact hk4)
    have h5' : c5Of x.e.ews (startOf x.e i) ≠ 0 := by
      have := lo32_ne_zero _ h5nz; rw [ix40] at this; exact this
    obtain ⟨h5lt, ⟨cv, hcv⟩, htab⟩ := tabOk_of_tab hst.rep hst.dec hi hk4' h5'
    have h5lt' : fld (x.e.ews.getD (startOf x.e i + 5) 0#64) 0 32 < x.e.et := h5lt
    have hcl := name_word_lt' hst.img hcv
    have hrdx : (BitVec.setWidth 64 (BitVec.setWidth 32
        (x.e.ews.getD ((s.regs.rdi.toBitVec + 40#64 - s.regs.r9.toBitVec).toNat / 8) 0#64))).toNat =
          fld (x.e.ews.getD (startOf x.e i + 5) 0#64) 0 32 := by
      rw [lo32_64, ix40]
    have hrdxl : (BitVec.setWidth 64 (BitVec.setWidth 32
        (x.e.ews.getD ((s.regs.rdi.toBitVec + 40#64 - s.regs.r9.toBitVec).toNat / 8) 0#64))).toNat <
          x.e.ews.length := by
      rw [hrdx]; omega
    have hrsi : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.e.ews.getD (BitVec.setWidth 64 (BitVec.setWidth 32
        (x.e.ews.getD ((s.regs.rdi.toBitVec + 40#64 - s.regs.r9.toBitVec).toNat / 8) 0#64))).toNat 0#64))).toNat +
          4 < x.img.us.length := by
      rw [lo32_64, hrdx]; exact Nat.lt_of_succ_lt hcl
    rw [ix40]
    have hA : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.e.ews.getD (startOf x.e i + 5) 0#64))).toNat <
        x.e.ews.length := by
      rw [lo32_64]; omega
    have hB1 : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.e.ews.getD (BitVec.setWidth 64 (BitVec.setWidth 32
        (x.e.ews.getD (startOf x.e i + 5) 0#64))).toNat 0#64 >>> 0))).toNat + 4 < x.img.us.length := by
      rw [lo32_64_shr0, lo32_64]; exact Nat.lt_of_succ_lt hcl
    have hB2 : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.e.ews.getD (BitVec.setWidth 64 (BitVec.setWidth 32
        (x.e.ews.getD (startOf x.e i + 5) 0#64))).toNat 0#64))).toNat + 4 < x.img.us.length := by
      rw [lo32_64, lo32_64]; exact Nat.lt_of_succ_lt hcl
    have hk6n : kindOf x.e.ews (startOf x.e i) ≠ 6 :=
      byte_beq_false (x.e.ews.getD (startOf x.e i) 0#64) 6 (by decide) (by rw [hix0] at hn6; exact hn6)
    have hRSI4 : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.e.ews.getD (BitVec.setWidth 64 (BitVec.setWidth 32
        (x.e.ews.getD (startOf x.e i + 5) 0#64))).toNat 0#64))).toNat =
          fld (x.e.ews.getD (c5Of x.e.ews (startOf x.e i)) 0) 0 32 := by
      rw [lo32_64, lo32_64]; rfl
    have bA := ws_acc (n := 4) (by decide) hrE hA
    have bB := us_acc hrB hB2
    xnorm
    refine ConLecheX86.F2.Store.Given.wpS_rd (ConLecheX86.F2.Store.Given.rd_unit 16 4 (by xent) rfl hB2) (fun gB => ?_)
    refine ConLecheX86.F2.Store.Given.wpS_rd (ConLecheX86.F2.Store.Given.wd_lo (a := s.regs.r9.toBitVec) (ws := x.e.ews) (by xent) ws_off hA) (fun gA => ?_)
    have hrS2 := hrS
    xrun hk
    ·
      rename_i hz _
      have nw0 : nw x.img.us (fld (x.e.ews.getD (c5Of x.e.ews (startOf x.e i)) 0) 0 32) = 0 := by
        exact nw_zero hRSI4 hz
      have hpart0 : factsOkH x.st x.E0 x.E x.wk = false := by
        simp only [heq, restOk_step _ _ _ _ hi, htab, nw0, bne_self_eq_false, Bool.and_false, Bool.false_and]
      xend
      refine fo_ret ?_ hdf hsaved hkept ?_ ?_
      · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
      · show (0#64 : BitVec 64).toNat = _
        rw [hpart0]
        all_goals rfl
      · rw [h14, h15, hsp, hr9] at hm; exact hm
    ·
      rename_i hnz _ _ hne
      have hnw : nw x.img.us (fld (x.e.ews.getD (c5Of x.e.ews (startOf x.e i)) 0) 0 32) ≠ 0 := by
        exact nw_ne hRSI4 hnz
      have htab' : tabOk x.st x.E x.wk x.e i = true := by rw [htab]; simpa using hnw
      have hpart : factsOkH x.st x.E0 x.E x.wk = restOk x.st x.E x.wk x.e (i + 1) := by
        simp only [heq, restOk_step _ _ _ _ hi, recRulesH_of_ne x.st x.E (c := x.E.consts[i]) (by omega),
          htab', Bool.true_and]
      have hne2 : startOf x.e (i + 1) ≠ x.e.et := fun hEq => addr_ne_of_beq hne (by rw [hnx, hr8, hEq])
      have hi1 := walk_next hst hne2
      have hnxN := (congrArg BitVec.toNat hnx).trans (pos_toNat hst hi1)
      xcut .walk (i + 1)
      · exact ⟨⟨hsp, hsaved, hdf, hkept, h14, h15, hst, ⟨hsA, heA, hhA⟩, hrS⟩, ⟨by omega, hi1, hnxN, hr8, hr9⟩,
          hpart⟩
      · exact cut_mem h15 h14 hr9 hm
      · omega
    ·
      rename_i hnz _ _ heqr
      have hnw : nw x.img.us (fld (x.e.ews.getD (c5Of x.e.ews (startOf x.e i)) 0) 0 32) ≠ 0 := by
        exact nw_ne hRSI4 hnz
      have htab' : tabOk x.st x.E x.wk x.e i = true := by rw [htab]; simpa using hnw
      have hpart : factsOkH x.st x.E0 x.E x.wk = restOk x.st x.E x.wk x.e (i + 1) := by
        simp only [heq, restOk_step _ _ _ _ hi, recRulesH_of_ne x.st x.E (c := x.E.consts[i]) (by omega),
          htab', Bool.true_and]
      have he2 : startOf x.e (i + 1) = x.e.et :=
        (env_pos_inj hst (startOf_le hst.rep (by omega)) (Nat.le_refl _)).1 (by rw [← hnx, ← hr8]; exact heqr)
      have hl := walk_last hst hi he2
      xend
      refine fo_ret ?_ hdf hsaved hkept ?_ ?_
      · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
      · show (1#64 : BitVec 64).toNat = _
        rw [hpart, hl, restOk_end]
        all_goals rfl
      · rw [h14, h15, hsp, hr9] at hm; exact hm
  ·
    rename_i hn6 hk4 _ h5z _ _ hne
    have hk : kindOf x.e.ews (startOf x.e i) ≠ 6 :=
      byte_beq_false (x.e.ews.getD (startOf x.e i) 0#64) 6 (by decide) (by rw [hix0] at hn6; exact hn6)
    have h5 : c5Of x.e.ews (startOf x.e i) = 0 := by
      have := lo32_eq_zero _ h5z; rw [ix40] at this; exact this
    have hpart : factsOkH x.st x.E0 x.E x.wk = restOk x.st x.E x.wk x.e (i + 1) := by
      simp only [heq, restOk_step _ _ _ _ hi, recRulesH_of_ne x.st x.E (c := x.E.consts[i]) (by omega),
        tabOk_of_c5 hst.rep hi h5, Bool.true_and]
    have hne2 : startOf x.e (i + 1) ≠ x.e.et := fun hEq => addr_ne_of_beq hne (by rw [hnx, hr8, hEq])
    have hi1 := walk_next hst hne2
    have hnxN := (congrArg BitVec.toNat hnx).trans (pos_toNat hst hi1)
    xcut .walk (i + 1)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, h14, h15, hst, ⟨hsA, heA, hhA⟩, hrS⟩, ⟨by omega, hi1, hnxN, hr8, hr9⟩,
        hpart⟩
    · exact cut_mem h15 h14 hr9 hm
    · omega
  ·
    rename_i hn6 hk4 _ h5z _ _ heqr
    have hk : kindOf x.e.ews (startOf x.e i) ≠ 6 :=
      byte_beq_false (x.e.ews.getD (startOf x.e i) 0#64) 6 (by decide) (by rw [hix0] at hn6; exact hn6)
    have h5 : c5Of x.e.ews (startOf x.e i) = 0 := by
      have := lo32_eq_zero _ h5z; rw [ix40] at this; exact this
    have hpart : factsOkH x.st x.E0 x.E x.wk = restOk x.st x.E x.wk x.e (i + 1) := by
      simp only [heq, restOk_step _ _ _ _ hi, recRulesH_of_ne x.st x.E (c := x.E.consts[i]) (by omega),
        tabOk_of_c5 hst.rep hi h5, Bool.true_and]
    have he2 : startOf x.e (i + 1) = x.e.et :=
      (env_pos_inj hst (startOf_le hst.rep (by omega)) (Nat.le_refl _)).1 (by rw [← hnx, ← hr8]; exact heqr)
    have hl := walk_last hst hi he2
    xend
    refine fo_ret ?_ hdf hsaved hkept ?_ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
    · show (1#64 : BitVec 64).toNat = _
      rw [hpart, hl, restOk_end]
      all_goals rfl
    · rw [h14, h15, hsp, hr9] at hm; exact hm
  ·
    rename_i hn6 hn4 _ _ hne
    have hk : kindOf x.e.ews (startOf x.e i) ≠ 6 :=
      byte_beq_false (x.e.ews.getD (startOf x.e i) 0#64) 6 (by decide) (by rw [hix0] at hn6; exact hn6)
    have hk4 : kindOf x.e.ews (startOf x.e i) ≠ 4 :=
      byte_beq_false (x.e.ews.getD (startOf x.e i) 0#64) 4 (by decide) (by rw [hix0] at hn4; exact hn4)
    have hpart : factsOkH x.st x.E0 x.E x.wk = restOk x.st x.E x.wk x.e (i + 1) := by
      simp only [heq, restOk_step _ _ _ _ hi, recRulesH_of_ne x.st x.E (c := x.E.consts[i]) (by omega),
        tabOk_of_ne hst.rep hi hk4, Bool.true_and]
    have hne2 : startOf x.e (i + 1) ≠ x.e.et := fun hEq => addr_ne_of_beq hne (by rw [hnx, hr8, hEq])
    have hi1 := walk_next hst hne2
    have hnxN := (congrArg BitVec.toNat hnx).trans (pos_toNat hst hi1)
    xcut .walk (i + 1)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, h14, h15, hst, ⟨hsA, heA, hhA⟩, hrS⟩, ⟨by omega, hi1, hnxN, hr8, hr9⟩,
        hpart⟩
    · exact cut_mem h15 h14 hr9 hm
    · omega
  ·
    rename_i hn6 hn4 _ _ heqr
    have hk : kindOf x.e.ews (startOf x.e i) ≠ 6 :=
      byte_beq_false (x.e.ews.getD (startOf x.e i) 0#64) 6 (by decide) (by rw [hix0] at hn6; exact hn6)
    have hk4 : kindOf x.e.ews (startOf x.e i) ≠ 4 :=
      byte_beq_false (x.e.ews.getD (startOf x.e i) 0#64) 4 (by decide) (by rw [hix0] at hn4; exact hn4)
    have hpart : factsOkH x.st x.E0 x.E x.wk = restOk x.st x.E x.wk x.e (i + 1) := by
      simp only [heq, restOk_step _ _ _ _ hi, recRulesH_of_ne x.st x.E (c := x.E.consts[i]) (by omega),
        tabOk_of_ne hst.rep hi hk4, Bool.true_and]
    have he2 : startOf x.e (i + 1) = x.e.et :=
      (env_pos_inj hst (startOf_le hst.rep (by omega)) (Nat.le_refl _)).1 (by rw [← hnx, ← hr8]; exact heqr)
    have hl := walk_last hst hi he2
    xend
    refine fo_ret ?_ hdf hsaved hkept ?_ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
    · show (1#64 : BitVec 64).toNat = _
      rw [hpart, hl, restOk_end]
      all_goals rfl
    · rw [h14, h15, hsp, hr9] at hm; exact hm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_rule {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData)
    (i j : Nat) :
    (cuts x R ra t).Region (factsOkC.Outcome 0 x R ra t) (.rule i j) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, h14, h15, hst, ⟨hsA, heA, hhA⟩, hrS⟩, ⟨hi0, hi, hdi, hr8, hr9⟩,
    ⟨v, mI, rP, isK, rules, hci, hj, hk6, hcx, hdx, hax, heq⟩⟩ := hpre
  have hrB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := h15 ▸ hsA.2.1
  have hrE : RdOK s.regs.r9.toBitVec (8 * x.e.ews.length) := RdOK.of_wr (hr9 ▸ heA.1)
  simp only [Core]
  rw [← h14, ← h15, ← hr9]
  have hdx9 : s.regs.rdx.toBitVec.toNat = s.regs.r9.toBitVec.toNat + 8 * (rulesAt x i + 2 * j) := by
    rw [hr9]; exact hdx
  have hle := hst.rep.et_le
  have hg : 0 < x.e.eb.toNat ∧ x.e.eb.toNat + 8 * x.e.ews.length ≤ 2 ^ 64 :=
    ⟨hst.rep.eb_geom.1, by have := hst.rep.eb_geom.2; omega⟩
  obtain ⟨v', mI', rP', isK', rules', hceq, hlen, hall⟩ := rec_at hst.rep hst.dec hi hk6
  have hrr : rules' = rules := by
    rw [Array.getElem?_eq_getElem hi, hceq] at hci
    simp only [Option.some.injEq, CInfoH.recInfo.injEq] at hci
    exact hci.2.2.2.2
  subst hrr
  obtain ⟨hb, hctor, ⟨cv, hcv⟩⟩ := hall j hj
  have hb' : rulesAt x i + 2 * j + 2 ≤ x.e.et := hb
  have hcl := name_word_lt' hst.img hcv
  have ixr : (s.regs.rdx.toBitVec - s.regs.r9.toBitVec).toNat / 8 = rulesAt x i + 2 * j := by
    rw [idx_sub hdx9]; omega
  have b0 : RdOK s.regs.rdx.toBitVec 4 := RdOK.within hrE (by rw [idx_sub hdx9]; omega)
  xstep 2
  rw [ixr]
  have hRSI : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.e.ews.getD (rulesAt x i + 2 * j) 0#64))).toNat =
      rules'[j].ctor := (lo32_64 _).trans hctor
  have hct : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.e.ews.getD (rulesAt x i + 2 * j) 0#64))).toNat + 4 <
      x.img.us.length := by
    rw [hRSI]; exact Nat.lt_of_succ_lt hcl
  have hnwv : nw x.img.us rules'[j].ctor < x.e.ews.length := by
    by_cases h0 : nw x.img.us rules'[j].ctor = 0
    · have := hst.rep.et_pos; omega
    · have := nw_lt hst.rep ⟨cv, hcv⟩ h0; omega
  have hNW : (BitVec.setWidth 64 (x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32
      (x.e.ews.getD (rulesAt x i + 2 * j) 0#64))).toNat + 4) 0#32)).toNat = nw x.img.us rules'[j].ctor := by
    rw [toNat_sw64, hRSI, ← nw_eq]
  have hnw1 : (BitVec.setWidth 64 (x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32
      (x.e.ews.getD (rulesAt x i + 2 * j) 0#64))).toNat + 4) 0#32)).toNat < x.e.ews.length := by
    rw [hNW]; exact hnwv
  have hlen32 : rules'.length < 2 ^ 32 := by rw [← hlen]; exact ConLecheX86.Prove.Env.FactsOk.fld_lt _ 0 32
  have hdxN : j + 1 < rules'.length →
      (s.regs.rdx.toBitVec + 16#64).toNat = x.e.eb.toNat + 8 * (rulesAt x i + 2 * (j + 1)) := by
    intro hj1
    obtain ⟨hb1, -, -⟩ := hall (j + 1) hj1
    have hb1' : rulesAt x i + 2 * (j + 1) + 2 ≤ x.e.et := hb1
    rw [add_c (a := s.regs.rdx.toBitVec) (c := 16) (by omega)]; omega
  have bA := us_acc hrB hct
  have bB := ws_acc (n := 1) (by decide) hrE hnw1
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_rd (ConLecheX86.F2.Store.Given.wd_b (a := s.regs.r9.toBitVec) (ws := x.e.ews) (by xent) ws_off hnw1) (fun gB => ?_)
  refine ConLecheX86.F2.Store.Given.wpS_rd (ConLecheX86.F2.Store.Given.rd_unit 16 4 (by xent) rfl hct) (fun gA => ?_)
  have hrS1 := hrS
  xrun hk
  ·
    rename_i _ hnz hk5 hc1
    have hnw0 : nw x.img.us rules'[j].ctor ≠ 0 := by
      exact nw_ne hRSI hnz
    have hkd : kindOf x.e.ews (nw x.img.us rules'[j].ctor) = 5 := by
      have := byte8_eq (by decide) hk5; rw [hNW] at this; exact this
    have hisC : isCtorH x.st x.E rules'[j].ctor = true := by
      rw [isCtorH_eq hst.rep ⟨cv, hcv⟩ hnw0, hkd]; rfl
    have hc1' := toNat_ne_of_beq hc1
    rw [BitVec.toNat_ofNat] at hc1'
    have hj1 : j + 1 < rules'.length := by omega
    xcut .rule i (j + 1)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, h14, h15, hst, ⟨hsA, heA, hhA⟩, hrS⟩, ⟨hi0, hi, hdi, hr8, hr9⟩,
        v, mI, rP, isK, rules', hci, hj1, hk6, ?_, hdxN hj1, hax, ?_⟩
      · rw [sub_one_toNat (by omega)]; omega
      · simp only [heq, rulesOk_step _ _ _ hj, hisC, Bool.true_and]
    · exact cut_mem h15 h14 hr9 hm
    · omega
  ·
    rename_i _ hz _
    have hnw0 : nw x.img.us rules'[j].ctor = 0 := by
      exact nw_zero hRSI hz
    have hpart0 : factsOkH x.st x.E0 x.E x.wk = false := by
      simp only [heq, rulesOk_step _ _ _ hj, isCtorH_of_zero hst.rep ⟨cv, hcv⟩ hnw0, Bool.false_and]
    xend
    refine fo_ret ?_ hdf hsaved hkept ?_ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
    · show (0#64 : BitVec 64).toNat = _
      rw [hpart0]
      all_goals rfl
    · rw [h14, h15, hsp, hr9] at hm; exact hm
  ·
    rename_i _ hnz hk5n _
    have hnw0 : nw x.img.us rules'[j].ctor ≠ 0 := by
      exact nw_ne hRSI hnz
    have hkd : kindOf x.e.ews (nw x.img.us rules'[j].ctor) ≠ 5 := by
      have := byte8_ne (by decide) hk5n; rw [hNW] at this; exact this
    have hisC : isCtorH x.st x.E rules'[j].ctor = false := by
      rw [isCtorH_eq hst.rep ⟨cv, hcv⟩ hnw0]; simpa using hkd
    have hpart0 : factsOkH x.st x.E0 x.E x.wk = false := by
      simp only [heq, rulesOk_step _ _ _ hj, hisC, Bool.false_and]
    xend
    refine fo_ret ?_ hdf hsaved hkept ?_ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
    · show (0#64 : BitVec 64).toNat = _
      rw [hpart0]
      all_goals rfl
    · rw [h14, h15, hsp, hr9] at hm; exact hm
  ·
    rename_i _ hnz hk5 hc1 _ _ hne
    have hnw0 : nw x.img.us rules'[j].ctor ≠ 0 := by
      exact nw_ne hRSI hnz
    have hkd : kindOf x.e.ews (nw x.img.us rules'[j].ctor) = 5 := by
      have := byte8_eq (by decide) hk5; rw [hNW] at this; exact this
    have hisC : isCtorH x.st x.E rules'[j].ctor = true := by
      rw [isCtorH_eq hst.rep ⟨cv, hcv⟩ hnw0, hkd]; rfl
    have hc1' := congrArg BitVec.toNat hc1
    rw [BitVec.toNat_ofNat] at hc1'
    have hj1 : j + 1 = rules'.length := by omega
    have hr1 : rulesOk x.st x.E rules' (j + 1) = true := by rw [hj1]; exact rulesOk_end _ _ _
    have hpart : factsOkH x.st x.E0 x.E x.wk = restOk x.st x.E x.wk x.e (i + 1) := by
      simp only [heq, rulesOk_step _ _ _ hj, hisC, hr1, Bool.true_and]
    have hnx' : s.regs.rdi.toBitVec + (s.regs.rax.toBitVec >>> 32) * 8#64 =
        x.e.eb + BitVec.ofNat 64 (8 * startOf x.e (i + 1)) := by
      rw [hax, ← startOf_succ hst.rep hi]; exact next_bv hdi (shr32 _)
    have hne' : startOf x.e (i + 1) ≠ x.e.et := ne_of_beq_addr hnx' hr8 hne
    have hi1 := walk_next hst (i := i) hne'
    have hnxN : (s.regs.rdi.toBitVec + (s.regs.rax.toBitVec >>> 32) * 8#64).toNat =
        x.e.eb.toNat + 8 * startOf x.e (i + 1) := by
      have := startOf_lt hst.rep hi1
      rw [hnx']; exact addr_toNat hg.2 (by omega)
    xcut .walk (i + 1)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, h14, h15, hst, ⟨hsA, heA, hhA⟩, hrS⟩, ⟨by omega, hi1, hnxN, hr8, hr9⟩,
        hpart⟩
    · exact cut_mem h15 h14 hr9 hm
    · omega
  ·
    rename_i _ hnz hk5 hc1 _ _ heqr
    have hnw0 : nw x.img.us rules'[j].ctor ≠ 0 := by
      exact nw_ne hRSI hnz
    have hkd : kindOf x.e.ews (nw x.img.us rules'[j].ctor) = 5 := by
      have := byte8_eq (by decide) hk5; rw [hNW] at this; exact this
    have hisC : isCtorH x.st x.E rules'[j].ctor = true := by
      rw [isCtorH_eq hst.rep ⟨cv, hcv⟩ hnw0, hkd]; rfl
    have hc1' := congrArg BitVec.toNat hc1
    rw [BitVec.toNat_ofNat] at hc1'
    have hj1 : j + 1 = rules'.length := by omega
    have hr1 : rulesOk x.st x.E rules' (j + 1) = true := by rw [hj1]; exact rulesOk_end _ _ _
    have hpart : factsOkH x.st x.E0 x.E x.wk = restOk x.st x.E x.wk x.e (i + 1) := by
      simp only [heq, rulesOk_step _ _ _ hj, hisC, hr1, Bool.true_and]
    have hnx' : s.regs.rdi.toBitVec + (s.regs.rax.toBitVec >>> 32) * 8#64 =
        x.e.eb + BitVec.ofNat 64 (8 * startOf x.e (i + 1)) := by
      rw [hax, ← startOf_succ hst.rep hi]; exact next_bv hdi (shr32 _)
    have he : startOf x.e (i + 1) = x.e.et :=
      addr_inj hg.1 hg.2 (Nat.le_trans (startOf_le hst.rep (show i + 1 ≤ x.E.consts.size by omega)) hle) hle
        (hnx'.symm.trans (heqr.trans hr8))
    have hl := walk_last hst hi he
    xend
    refine fo_ret ?_ hdf hsaved hkept ?_ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
    · show (1#64 : BitVec 64).toNat = _
      rw [hpart, hl, restOk_end]
      all_goals rfl
    · rw [h14, h15, hsp, hr9] at hm; exact hm

/-! ## The contract -/

/-- **`env_facts_ok` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem env_facts_ok_meets_code {k : Nat} (hk : XInfixAt code k) :
    factsOkC.Meets 0 (Kraken.Labels.label! "env_facts_ok") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  simp only [factsOkC, mem_eq] at hmem
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .bool => r_bool hk x R ra t | .slice => r_slice hk x R ra t
         | .walk i => r_walk hk x R ra t i | .rule i j => r_rule hk x R ra t i j)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

end ConLecheX86.F2.Prove.Env.FactsOk
