import ConLecheX86.Prove.F1.ObjFrame
import ConLecheX86.Prove.F1.ObjListLemmas
import ConLecheX86.Prove.F1.SkipWs
import ConLecheX86.Prove.F1.PiDesc
import ConLecheX86.Prove.F1.KeyLemmas
import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche ConLeche.Frontend

namespace ConLecheX86.Prove.F1.ObjList

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Obj ConLecheX86.Prove.F1.Desc
open ConLeche.Json (parseValue)
open X86WP.Heap.SepProp

def b0 : Program := ⸨prog|
pi_objlist:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, %rbx
  movq %rsi, %rbp
  movl %edx, %r12d
  movl %edx, %edi
  callq pi_desc
  movq 16(%rax), %rax
  shlq $3, %rax
  movq %rax, (%rsp)
  cmpl $4, %r12d
  je pi_objlist__rulearea
  movq 784(%r14), %rax
  jmp pi_objlist__start⸩

def b1 : Program := ⸨prog|
pi_objlist__rulearea:
  movq 808(%r14), %rax⸩

def b2 : Program := ⸨prog|
pi_objlist__start:
  movq %rax, (%rbp)
  xorl %r13d, %r13d
  cmpb $91, (%rbx)
  jne cl_reject
  leaq 1(%rbx), %rdi
  callq ps_skip_ws
  movq %rdx, %rbx
  cmpb $93, (%rbx)
  je pi_objlist__close⸩

def b3 : Program := ⸨prog|
pi_objlist__elem:
  movq (%rsp), %rcx
  cmpl $4, %r12d
  je pi_objlist__rulealloc
  movq 784(%r14), %rdx
  movq 792(%r14), %rax
  subq %rdx, %rax
  cmpq %rcx, %rax
  jb cl_exhausted
  addq %rdx, %rcx
  movq %rcx, 784(%r14)
  jmp pi_objlist__read⸩

def b4 : Program := ⸨prog|
pi_objlist__rulealloc:
  movq 808(%r14), %rdx
  movq 816(%r14), %rax
  subq %rdx, %rax
  cmpq %rcx, %rax
  jb cl_exhausted
  addq %rdx, %rcx
  movq %rcx, 808(%r14)⸩

def b5 : Program := ⸨prog|
pi_objlist__read:
  movq %rbx, %rdi
  movl %r12d, %esi
  callq pi_obj
  addq $1, %r13
  movq %rdx, %rdi
  callq ps_skip_ws
  movq %rdx, %rbx
  cmpb $44, (%rbx)
  jne pi_objlist__end
  leaq 1(%rbx), %rdi
  callq ps_skip_ws
  movq %rdx, %rbx
  subq $1, 64(%r14)
  jb cl_exhausted
  jmp pi_objlist__elem⸩

def b6 : Program := ⸨prog|
pi_objlist__end:
  cmpb $93, (%rbx)
  jne cl_reject⸩

def b7 : Program := ⸨prog|
pi_objlist__close:
  movq %r13, 8(%rbp)
  leaq 1(%rbx), %rdx
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7

/-! ## The cuts -/

/-- The head word: the address of the kind's area's top at the entry. -/
def hdr (x : LArgs) : BitVec 64 := (areaOf x.k x.c).b + BitVec.ofNat 64 (8 * (areaOf x.k x.c).n)

structure Blk (x : LArgs) (vs : List Json) (os : List ObjRec) (cc : Cells) : Prop where
  dec : vs.mapM (decodeK x.k) = .ok os
  keep : x.c.Keep cc (fun j => j = x.od ∨ j = x.od + 1) (fun _ => False)
  head : cc.IA.W.getD x.od 0#64 = hdr x
  top : (areaOf x.k cc).n = (areaOf x.k x.c).n + blockWords x.k * os.length
  blocks : ∀ i (hi : i < os.length),
    BlockAt x.k cc.LA cc.IA cc.RA ((areaOf x.k x.c).n + blockWords x.k * i) os[i]
  ok : cc.OK
  ia4 : x.k = 4 → cc.IA.n = x.c.IA.n
  fresh : ListFresh x.k cc.IA.W cc.LA.b cc.RA.b (areaOf x.k x.c).n os.length (tops x.c) (tops cc)

/-- The cells after the area of kind `k` grew by one block. -/
def bump (k : Nat) (c : Cells) : Cells :=
  if k = 4 then { c with RA := { c.RA with n := c.RA.n + blockWords k } }
  else { c with IA := { c.IA with n := c.IA.n + blockWords k } }

variable [XHost]

/-- The memory inside the function's frame: the return cell, the four saved registers, the slot with the block's
size in bytes, a callee's return cell and `pi_obj`'s grant, the line, the descriptors and the cells `cc`. -/
def FMem (r : Nat) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (q : BitVec 64) (cc : Cells) : SepProp :=
  ((q + 40#64) ↦₆₄ ra.toBitVec) ∗ ((q + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((q + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((q + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((q + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (q ↦₆₄ BitVec.ofNat 64 (8 * blockWords x.k)) ∗
    memRegion (q - 8#64) 8 ∗ memRegion (q - 8#64 - BitVec.ofNat 64 (dObj r)) (dObj r) ∗
    (((x.p ↦ᵣ x.L) ∗ Desc.DescImg ∗ ObjCells x.S cc) ∗ R)

/-! ## Machine-side helpers -/

/-- A word load at word `j` of a read-only word list, stated at the goal. -/
theorem wpS_rdw {prog : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {W : List (BitVec 64)} (j : Nat) {addr : BitVec 64}
    (h : ∃ F, P ⊢ (a ↦₆₄ᵣ* W) ∗ F) (hj : j < W.length) (haddr : addr = a + BitVec.ofNat 64 (8 * j))
    (k : X86WP.MemRd (SepProp.Satisfies P) addr .W64 (W.getD j 0#64) →
      X86WP.wpS prog Q E s (SepProp.Satisfies P)) :
    X86WP.wpS prog Q E s (SepProp.Satisfies P) :=
  let ⟨_, hF⟩ := h; k (rdRO j hF hj haddr)

/-- A byte read of a read-only byte list, stated at the goal. -/
theorem wpS_rd {prog : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {a : BitVec 64} {L : List (BitVec 8)} (off : Nat) {addr : BitVec 64}
    (h : P ⊢ (a ↦ᵣ L) ∗ F) (hoff : off < L.length) (haddr : addr = a + BitVec.ofNat 64 off)
    (k : X86WP.MemRd (SepProp.Satisfies P) addr .W8 (L.getD off 0#8) →
      X86WP.wpS prog Q E s (SepProp.Satisfies P)) :
    X86WP.wpS prog Q E s (SepProp.Satisfies P) := by
  apply k
  have r := rd_at off .W8 h (by simp only [Width.bytes]; omega) haddr
  rwa [show Width.W8.bytes = 1 from rfl, ConLecheX86.Prove.F1.Key.load8 L off hoff] at r

/-- A readable span from the cursor on, from the contract's access fact. -/
theorem rd_from {p a : BitVec 64} {N j : Nat} (h : X86WP.RdOK p N) (ha : a = p + BitVec.ofNat 64 j)
    (hj : j ≤ N) (hj64 : j < 2 ^ 64) : X86WP.RdOK a (N - j) := by
  subst ha
  apply h.within
  rw [off_toNat hj64]; omega

omit [XHost] in
/-- The memory after a call whose post opens one ghost value under a pure fact. -/
theorem sat_open1 {α : Type} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) : ∃ a, φ a ∧ m ⊨ A ∗ B ∗ (C a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

/-- `sat_open1` under a WP judgement. -/
theorem wpS_open1 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp}
    (h : ∀ a, φ a → X86WP.wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ (C a ∗ F)))) :
    X86WP.wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F))) :=
  fun m hm => let ⟨a, hφ, hm'⟩ := sat_open1 hm; h a hφ m hm'

omit [XHost] in
theorem any_frame {Q R : SepProp} : (Q ∗ R) ⊢ anyHeap ∗ R :=
  SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

omit [XHost] in
/-- A RULE block does not read INDBUF. -/
theorem blockAt_ia4 {LA IA IA' RA : Area} {o : Nat} {r : ObjRec} (h : BlockAt 4 LA IA RA o r) :
    BlockAt 4 LA IA' RA o r := by
  cases r <;> simp_all [BlockAt_ty, BlockAt_ct, BlockAt_rc, BlockAt_ru, BlockAt_ind]

omit [XHost] in
/-- The cells after the count word `od + 1` of INDBUF is written. -/
def setCnt (cc : Cells) (od : Nat) (v : BitVec 64) : Cells :=
  { cc with IA := { cc.IA with W := cc.IA.W.set (od + 1) v } }

omit [XHost] in
theorem getD_set_ne' {W : List (BitVec 64)} {i j : Nat} {v d : BitVec 64} (h : j ≠ i) :
    (W.set i v).getD j d = W.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

omit [XHost] in
theorem getD_set_eq' {W : List (BitVec 64)} {i : Nat} {v d : BitVec 64} (h : i < W.length) :
    (W.set i v).getD i d = v := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

omit [XHost] in
/-- The count word written: the head word, the top, the blocks and the keeping stay. -/
theorem blk_close {x : LArgs} {vs : List Json} {os : List ObjRec} {cc : Cells} (hk4 : x.k ≤ 4)
    (hod : x.od + 2 ≤ x.c.IA.n) (h : Blk x vs os cc) (v : BitVec 64) :
    (setCnt cc x.od v).IA.W.getD x.od 0#64 = hdr x ∧
    (areaOf x.k (setCnt cc x.od v)).n = (areaOf x.k x.c).n + blockWords x.k * os.length ∧
    (∀ i (hi : i < os.length), BlockAt x.k (setCnt cc x.od v).LA (setCnt cc x.od v).IA (setCnt cc x.od v).RA
      ((areaOf x.k x.c).n + blockWords x.k * i) os[i]) ∧
    x.c.Keep (setCnt cc x.od v) (fun j => j = x.od ∨ j = x.od + 1) (fun _ => False) ∧
    (setCnt cc x.od v).OK ∧ (x.k = 4 → (setCnt cc x.od v).IA.n = x.c.IA.n) ∧
    ListFresh x.k (setCnt cc x.od v).IA.W (setCnt cc x.od v).LA.b (setCnt cc x.od v).RA.b (areaOf x.k x.c).n
      os.length (tops x.c) (tops (setCnt cc x.od v)) := by
  have h' := h
  obtain ⟨_, keep, head, top, blocks, ok, _, fresh⟩ := h'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [setCnt]; rw [getD_set_ne' (by omega)]; exact head
  · rw [← top]; simp only [areaOf_def, setCnt]; split <;> rfl
  · intro i hi
    have hb := blocks i hi
    by_cases h4 : x.k = 4
    · rw [h4] at hb ⊢; exact blockAt_ia4 hb
    · have hn0 : (areaOf x.k x.c).n = x.c.IA.n := by simp only [areaOf_def, h4, ↓reduceIte]
      obtain ⟨hLA, hIA, hRA⟩ := ok
      exact blockAt_own (by omega) hb hLA (Area.Keep.refl _ _) hRA.1 (Area.Keep.refl _ _)
        (fun h => absurd h h4) (fun j _ d => by simp only [setCnt]; rw [getD_set_ne' (by omega)])
  · obtain ⟨k0, kL, kI, kR⟩ := keep
    refine ⟨k0, kL, ⟨kI.1, by simp only [setCnt, List.length_set]; exact kI.2.1, kI.2.2.1, fun j hj hx => ?_⟩, kR⟩
    simp only [setCnt]
    rw [getD_set_ne' (fun e => hx (Or.inr e))]
    exact kI.2.2.2 j hj hx
  · obtain ⟨hLA, ⟨hIn, hI64⟩, hRA⟩ := ok
    exact ⟨hLA, ⟨by simp only [setCnt, List.length_set]; exact hIn, by simp only [setCnt, List.length_set]; exact hI64⟩, hRA⟩
  · exact h.ia4
  · by_cases h4 : x.k = 4
    · rw [h4]; exact listFresh_rule _ _ _ _ _ _ _
    · have hn0 : (areaOf x.k x.c).n = x.c.IA.n := by simp only [areaOf_def, h4, ↓reduceIte]
      refine ListFresh.congr (fun j _ => ?_) fresh
      simp only [setCnt]; rw [getD_set_ne' (by omega)]

/-! ## The close -/

/-! ## The entry -/

omit [XHost] in
/-- The cells after the head word `od` of INDBUF is written. -/
def setHd (cc : Cells) (od : Nat) (v : BitVec 64) : Cells :=
  { cc with IA := { cc.IA with W := cc.IA.W.set od v } }

omit [XHost] in
/-- The blocks at the loop's start: none, the head word written. -/
theorem blk_start {x : LArgs} (hok : x.c.OK) (hod : x.od + 2 ≤ x.c.IA.n) :
    Blk x [] [] (setHd x.c x.od (hdr x)) := by
  obtain ⟨hLA, ⟨hIn, hI64⟩, hRA⟩ := hok
  refine ⟨rfl, ⟨rfl, Area.Keep.refl _ _, ⟨rfl, by simp [setHd], Nat.le_refl _, fun j hj hx => ?_⟩,
    Area.Keep.refl _ _, Nat.le_refl _⟩, ?_, ?_, fun i hi => absurd hi (by simp), ⟨hLA, ⟨?_, ?_⟩, hRA⟩,
    fun _ => rfl,
    ListFresh.nil _ _ _ _ _ _ _⟩
  · simp only [setHd]; rw [getD_set_ne' (fun e => hx (Or.inl e))]
  · simp only [setHd]; exact getD_set_eq' (by omega)
  · simp only [areaOf_def, setHd]; split <;> simp
  · simp only [setHd, List.length_set]; exact hIn
  · simp only [setHd, List.length_set]; exact hI64

omit [XHost] in
theorem k_eq4 {w : BitVec 64} {k : Nat} (hd : w.toNat % 2 ^ 32 = k) (h : BitVec.setWidth 32 w = 4#32) :
    k = 4 := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  omega

omit [XHost] in
theorem k_ne4 {w : BitVec 64} {k : Nat} (hd : w.toNat % 2 ^ 32 = k) (h : (BitVec.setWidth 32 w == 4#32) = false) :
    ¬ k = 4 := by
  intro hk
  have : BitVec.setWidth 32 w = 4#32 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  simp [this] at h

omit [XHost] in
theorem r12_eq {w : BitVec 64} {k : Nat} (hd : w.toNat % 2 ^ 32 = k) :
    BitVec.setWidth 64 (BitVec.setWidth 32 w) = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- The slot: the block size in bytes. -/
theorem slot_eq (k : Nat) : BitVec.ofNat 64 (tabOf k).words <<< 3 = BitVec.ofNat 64 (8 * blockWords k) := by
  unfold blockWords; rw [tabOf_words]
  repeat (any_goals split)
  all_goals decide

/-! ## The start: the head word, the opening bracket, the first element or the empty array -/

/-! ## The element loop: the block's room in the kind's area -/

omit [XHost] in
theorem bw_le (k : Nat) : blockWords k ≤ 20 := by
  unfold blockWords; rw [tabOf_words]; repeat (any_goals split)
  all_goals omega

omit [XHost] in
/-- The room test passed: the block fits below the limit. -/
theorem room_ok {n len w : Nat} (hn : n ≤ len) (hl : 8 * len < 2 ^ 64) (hw : 8 * w < 2 ^ 64)
    (h : (BitVec.ofNat 64 (8 * len) - BitVec.ofNat 64 (8 * n)).ult (BitVec.ofNat 64 (8 * w)) = false) :
    n + w ≤ len := by
  simp only [BitVec.ult, BitVec.toNat_sub, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt] at h
  rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt (show 8 * n < 2 ^ 64 by omega), Nat.mod_eq_of_lt hw] at h
  omega

omit [XHost] in
/-- The new top: the old one plus the block. -/
theorem top_bump (b : BitVec 64) (n w : Nat) :
    b + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 (8 * w) = b + BitVec.ofNat 64 (8 * (n + w)) := by
  rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

/-! ## The read: the cells around `pi_obj` -/

omit [XHost] in
theorem bump_area (k : Nat) (c : Cells) :
    (areaOf k (bump k c)).b = (areaOf k c).b ∧ (areaOf k (bump k c)).W = (areaOf k c).W ∧
    (areaOf k (bump k c)).n = (areaOf k c).n + blockWords k := by
  by_cases h : k = 4 <;> simp only [areaOf_def, bump, h, ↓reduceIte, and_self]

omit [XHost] in
theorem bump_fields (k : Nat) (c : Cells) :
    (bump k c).slim = c.slim ∧ (bump k c).fuel = c.fuel ∧ (bump k c).LA = c.LA := by
  by_cases h : k = 4 <;> simp only [bump, h, ↓reduceIte, and_self]

omit [XHost] in
theorem bump_ia4 {k : Nat} (h : k = 4) (c : Cells) : (bump k c).IA = c.IA := by
  simp only [bump, h, ↓reduceIte]

omit [XHost] in
theorem bump_ok {k : Nat} {c : Cells} (h : c.OK) (hn : (areaOf k c).n + blockWords k ≤ (areaOf k c).W.length) :
    (bump k c).OK := by
  obtain ⟨hL, hI, hR⟩ := h
  by_cases h4 : k = 4
  · simp only [areaOf_def, h4, ↓reduceIte] at hn
    simp only [bump, h4, ↓reduceIte]
    exact ⟨hL, hI, ⟨by dsimp only; omega, hR.2⟩⟩
  · simp only [areaOf_def, h4, ↓reduceIte] at hn
    simp only [bump, h4, ↓reduceIte]
    exact ⟨hL, ⟨by dsimp only; omega, hI.2⟩, hR⟩

omit [XHost] in
theorem Area.Keep.trans' {A A' A'' : Area} {X Y : Nat → Prop} (h1 : A.Keep A' X) (h2 : A'.Keep A'' Y)
    (hY : ∀ j, j < A.n → ¬ X j → ¬ Y j) : A.Keep A'' X := by
  obtain ⟨b1, l1, n1, w1⟩ := h1
  obtain ⟨b2, l2, n2, w2⟩ := h2
  refine ⟨b2.trans b1, l2.trans l1, Nat.le_trans n1 n2, fun j hj hx => ?_⟩
  rw [w2 j (by omega) (hY j hj hx), w1 j hj hx]

omit [XHost] in
/-- After `pi_obj` wrote its block above the old tops, the cells below the old tops grew only. -/
theorem grows_of_bump {k : Nat} {cc c' : Cells} {X Y : Nat → Prop}
    (h : (bump k cc).Keep c' X Y) (hX : ∀ j, j < cc.IA.n → ¬ X j) (hY : ∀ j, j < cc.RA.n → ¬ Y j) :
    cc.Grows c' := by
  obtain ⟨-, hL, hI, hR, -⟩ := h
  by_cases h4 : k = 4
  · simp only [bump, h4, ↓reduceIte] at hL hI hR
    exact ⟨hL, hI.grows_of rfl rfl (Nat.le_refl _) hX, hR.grows_of rfl rfl (by dsimp only; omega) hY⟩
  · simp only [bump, h4, ↓reduceIte] at hL hI hR
    exact ⟨hL, hI.grows_of rfl rfl (by dsimp only; omega) hX, hR.grows_of rfl rfl (Nat.le_refl _) hY⟩

theorem objAcc_keep {S : BitVec 64} {c c' : Cells} {X Y : Nat → Prop} (h : ObjAcc S c) (hk : c.Keep c' X Y) :
    ObjAcc S c' := by
  obtain ⟨h56, h64, ⟨hLw, hL⟩, ⟨hIw, hI⟩, ⟨hRw, hR⟩, hD⟩ := h
  obtain ⟨-, ⟨bL, lL, -⟩, ⟨bI, lI, -⟩, ⟨bR, lR, -⟩, -⟩ := hk
  refine ⟨h56, h64, ⟨?_, hL⟩, ⟨?_, hI⟩, ⟨?_, hR⟩, hD⟩
  · rw [bL, lL]; exact hLw
  · rw [bI, lI]; exact hIw
  · rw [bR, lR]; exact hRw

omit [XHost] in
theorem bump_keep (k : Nat) (c : Cells) (X Y : Nat → Prop) : c.Keep (bump k c) X Y := by
  by_cases h : k = 4 <;> simp only [bump, h, ↓reduceIte]
  · exact ⟨rfl, Area.Keep.refl _ _, Area.Keep.refl _ _,
      ⟨rfl, rfl, by dsimp only; omega, fun _ _ _ => rfl⟩, Nat.le_refl _⟩
  · exact ⟨rfl, Area.Keep.refl _ _, ⟨rfl, rfl, by dsimp only; omega, fun _ _ _ => rfl⟩,
      Area.Keep.refl _ _, Nat.le_refl _⟩

omit [XHost] in
/-- The blocks after one more element: `pi_obj` read `v` into the block at the old top of `cc`'s area. -/
theorem blk_step {x : LArgs} {vs : List Json} {os : List ObjRec} {cc c' : Cells} {v : Json} {o : ObjRec}
    (hk4 : x.k ≤ 4) (hod : x.od + 2 ≤ x.c.IA.n) (h : Blk x vs os cc)
    (hdec : decodeK x.k v = .ok o)
    (hb : BlockAt x.k c'.LA c'.IA c'.RA (areaOf x.k cc).n o)
    (hkeep : (bump x.k cc).Keep c'
      (if x.k = 4 then fun _ => False else Span (areaOf x.k cc).n (blockWords x.k))
      (if x.k = 4 then Span (areaOf x.k cc).n (blockWords x.k) else fun _ => False))
    (hok : c'.OK) (htop : x.k ≠ 5 → (areaOf x.k c').n = (areaOf x.k (bump x.k cc)).n)
    (h4 : x.k = 4 → c'.IA.n = (bump x.k cc).IA.n)
    (hfr : Fresh x.k c'.IA.W c'.IA.b c'.LA.b c'.RA.b (areaOf x.k cc).n (tops (bump x.k cc)) (tops c')) :
    Blk x (vs ++ [v]) (os ++ [o]) c' := by
  have hX : ∀ j, j < cc.IA.n →
      ¬ (if x.k = 4 then (fun _ => False) else Span (areaOf x.k cc).n (blockWords x.k)) j := by
    intro j hj hs
    by_cases hk : x.k = 4
    · rw [if_pos hk] at hs; exact hs
    · rw [if_neg hk, areaOf_def, if_neg hk] at hs; exact absurd hs.1 (by omega)
  have hY : ∀ j, j < cc.RA.n →
      ¬ (if x.k = 4 then Span (areaOf x.k cc).n (blockWords x.k) else (fun _ => False)) j := by
    intro j hj hs
    by_cases hk : x.k = 4
    · rw [if_pos hk, areaOf_def, if_pos hk] at hs; exact absurd hs.1 (by omega)
    · rw [if_neg hk] at hs; exact hs
  have hg := grows_of_bump hkeep hX hY
  obtain ⟨hdec0, hkeep0, hhead, htop0, hblocks, hok0, hia, hfresh0⟩ := h
  have hIle : x.c.IA.n ≤ cc.IA.n := hkeep0.2.2.1.2.2.1
  have hfuel : c'.fuel.toNat ≤ x.c.fuel.toNat := by
    have h1 := Cells.Keep.fuel_le hkeep
    rw [(bump_fields x.k cc).2.1] at h1
    exact Nat.le_trans h1 (Cells.Keep.fuel_le hkeep0)
  refine ⟨mapM_snoc hdec0 hdec, ⟨hkeep.1.trans ((bump_fields _ _).1.trans hkeep0.1),
    Area.Keep.trans' hkeep0.2.1 hg.1 (fun _ _ _ h => h), Area.Keep.trans' hkeep0.2.2.1 hg.2.1 (fun _ _ _ h => h),
    Area.Keep.trans' hkeep0.2.2.2.1 hg.2.2 (fun _ _ _ h => h), hfuel⟩, ?_, ?_, ?_, hok, ?_, ?_⟩
  · rw [hg.2.1.2.2.2 x.od (by omega) (fun h => h)]; exact hhead
  · rw [htop (by omega), (bump_area _ _).2.2, htop0, List.length_append, List.length_singleton, Nat.mul_succ]
    omega
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hio : i < os.length
    · rw [List.getElem_append_left hio]
      have hm := Nat.mul_le_mul_left (blockWords x.k) (show i + 1 ≤ os.length by omega)
      rw [Nat.mul_succ] at hm
      exact blockAt_grows hok0 (hblocks i hio) (by rw [htop0]; omega) hg
    · have hi' : i = os.length := by omega
      subst hi'
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
      rw [← htop0]; exact hb
  · intro hk
    rw [h4 hk, bump_ia4 hk]; exact hia hk
  · rw [List.length_append, List.length_singleton]
    by_cases h4k : x.k = 4
    · rw [h4k]; exact listFresh_rule _ _ _ _ _ _ _
    have hfb : FreshBlk x.k c'.IA.W c'.LA.b c'.RA.b (areaOf x.k cc).n (tops (bump x.k cc)) (tops c') := by
      rw [fresh_blk (by omega)] at hfr; exact hfr
    have hLb : c'.LA.b = cc.LA.b := by rw [hkeep.2.1.1, (bump_fields _ _).2.2]
    have hRb : c'.RA.b = cc.RA.b := by rw [hkeep.2.2.2.1.1]; simp only [bump, h4k, ↓reduceIte]
    have hbl : (bump x.k cc).LA.n = cc.LA.n := by rw [(bump_fields _ _).2.2]
    have hbr : (bump x.k cc).RA.n = cc.RA.n := by simp only [bump, h4k, ↓reduceIte]
    have hnc : (areaOf x.k cc).n = cc.IA.n := by simp only [areaOf_def, h4k, ↓reduceIte]
    have hn0 : (areaOf x.k x.c).n = x.c.IA.n := by simp only [areaOf_def, h4k, ↓reduceIte]
    rw [hLb, hRb] at hfb ⊢
    have e : (areaOf x.k x.c).n + blockWords x.k * os.length = (areaOf x.k cc).n := htop0.symm
    refine ListFresh.snoc hfresh0 (fun j hj => hg.2.1.2.2.2 _ (by omega) (fun h => h)) ?_
      hkeep0.2.1.2.2.1 hg.1.2.2.1 hkeep0.2.2.2.1.2.2.1 hg.2.2.2.2.1
    rw [e]
    exact hfb.mono (by rw [tops_l, tops_l, hbl]; exact Nat.le_refl _) (Nat.le_refl _)
      (by rw [tops_r, tops_r, hbr]; exact Nat.le_refl _) (Nat.le_refl _)

/-! ## The read: `pi_obj`, the whitespace, a comma or the closing bracket -/

omit [XHost] in
theorem any_absorbL {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← SepProp.sepConj_assoc] at hm; exact SepProp.Satisfies.mono any_frame hm

omit [XHost] in
theorem addr3 (p : BitVec 64) (a b d : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b + BitVec.ofNat 64 d = p + BitVec.ofNat 64 (a + b + d) := by
  simp only [BitVec.ofNat_add, BitVec.add_assoc]

omit [XHost] in
theorem addr5 (p : BitVec 64) (a b d e : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b + BitVec.ofNat 64 d + 1#64 + BitVec.ofNat 64 e =
      p + BitVec.ofNat 64 (a + b + d + 1 + e) := by
  simp only [BitVec.ofNat_add, BitVec.add_assoc]

omit [XHost] in
theorem r13_succ (n : Nat) : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  rw [BitVec.ofNat_add]

omit [XHost] in
theorem getD_get {L : List (BitVec 8)} {j : Nat} (h : j < L.length) : L.getD j 0#8 = L[j] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

omit [XHost] in
/-- `subq $1, 64(%r14)` does not borrow on the continuing branch, so one unit of fuel is spent and the
bound on the entry fuel is kept. -/
theorem sub_one_le_of_ult {f : BitVec 64} {n : Nat} (h : f.ult 1#64 = false) (hn : f.toNat ≤ n) :
    (f - 1#64).toNat ≤ n := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
  bv_omega

omit [XHost] in
/-- The fuel word is not part of the blocks' facts, EXCEPT that `Cells.Keep` now bounds it by the entry's: `pi_objlist` only ever lowers it, so the caller gives the new value's bound. -/
theorem blk_fuel {x : LArgs} {vs : List Json} {os : List ObjRec} {c : Cells} (h : Blk x vs os c)
    (f : BitVec 64) (hf : f.toNat ≤ x.c.fuel.toNat) :
    Blk x vs os { c with fuel := f } :=
  ⟨h.dec, ⟨h.keep.1, h.keep.2.1, h.keep.2.2.1, h.keep.2.2.2.1, hf⟩, h.head, h.top, h.blocks, h.ok, h.ia4,
    h.fresh⟩

/-! ## The contract -/

end ConLecheX86.Prove.F1.ObjList
