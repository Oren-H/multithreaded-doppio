import ConLecheX86Text.Version14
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

/-- The hand-written blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.pi_objlist := by rfl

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

structure Inv (x : LArgs) (c : Nat) (vs : List Json) (os : List ObjRec) (cc : Cells) : Prop where
  c_le : c ≤ x.L.length
  nolf : 0x0A#8 ∉ x.L.take c
  cont : ObjList.ContJ x.L vs c
  blk : Blk x vs os cc

/-- The facts at `pi_objlist__close`: the cursor `c` at the closing `]`, the array `vs` read up to it. -/
structure CInv (x : LArgs) (c : Nat) (vs : List Json) (os : List ObjRec) (cc : Cells) : Prop where
  c_lt : c < x.L.length
  nolf : 0x0A#8 ∉ x.L.take (c + 1)
  val : parseValue (line x.L) = some (.arr vs, (line x.L).drop (c + 1))
  blk : Blk x vs os cc

variable [XHost]

/-- The entry's facts that the loop keeps. -/
structure Fix (r : Nat) (x : LArgs) (t : MachineData) : Prop where
  li : LineInv x.L
  k1 : 1 ≤ x.k
  k4 : x.k ≤ 4
  rk : rank x.k ≤ r
  ok : x.c.OK
  od : x.od + 2 ≤ x.c.IA.n
  rdL : X86WP.RdOK x.p x.L.length
  acc : ObjAcc x.S x.c
  stk : StackAt (dList r) t.regs.rsp.toBitVec
  al : t.regs.rsp.toBitVec.toNat % 16 = 8

/-- The registers inside the function's frame, at the cursor `c` with `|os|` blocks read. -/
def ERegs (x : LArgs) (t s : MachineData) (c : Nat) (os : List ObjRec) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧
  s.regs.rbx.toBitVec = x.p + BitVec.ofNat 64 c ∧ s.regs.rbp.toBitVec = x.c.IA.b + BitVec.ofNat 64 (8 * x.od) ∧
  s.regs.r12.toBitVec = BitVec.ofNat 64 x.k ∧ s.regs.r13.toBitVec = BitVec.ofNat 64 os.length ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧ s.regs.r14.toBitVec = x.S

/-- The memory inside the function's frame: the return cell, the four saved registers, the slot with the block's
size in bytes, a callee's return cell and `pi_obj`'s grant, the line, the descriptors and the cells `cc`. -/
def FMem (r : Nat) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (q : BitVec 64) (cc : Cells) : SepProp :=
  ((q + 40#64) ↦₆₄ ra.toBitVec) ∗ ((q + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((q + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((q + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((q + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (q ↦₆₄ BitVec.ofNat 64 (8 * blockWords x.k)) ∗
    memRegion (q - 8#64) 8 ∗ memRegion (q - 8#64 - BitVec.ofNat 64 (dObj r)) (dObj r) ∗
    (((x.p ↦ᵣ x.L) ∗ Desc.DescImg ∗ ObjCells x.S cc) ∗ R)

/-- The registers at `pi_objlist__start`: the frame built, `rax` the head word's value. -/
def SRegs (x : LArgs) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rax.toBitVec = hdr x ∧
  s.regs.rbx.toBitVec = x.p ∧ s.regs.rbp.toBitVec = x.c.IA.b + BitVec.ofNat 64 (8 * x.od) ∧
  s.regs.r12.toBitVec = BitVec.ofNat 64 x.k ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧ s.regs.r14.toBitVec = x.S

inductive Cut
  | entry
  /-- the frame built, the area's top in `rax` -/
  | start
  /-- the element loop: cursor `c`, the values read `vs`, their objects `os`, the cells `cc` -/
  | elem (c : Nat) (vs : List Json) (os : List ObjRec) (cc : Cells)
  /-- the block allocated: the element at `c` is read into the old top of the kind's area of `cc` -/
  | read (c : Nat) (vs : List Json) (os : List ObjRec) (cc : Cells)
  /-- the closing bracket at `c` -/
  | close (c : Nat) (vs : List Json) (os : List ObjRec) (cc : Cells)

def cuts (r : Nat) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "pi_objlist" | .start => "pi_objlist__start" | .elem _ _ _ _ => "pi_objlist__elem"
    | .read _ _ _ _ => "pi_objlist__read" | .close _ _ _ _ => "pi_objlist__close"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (objlistC r).args x s ∧ (objlistC r).acc x s ∧
        StackAt (dList r) s.regs.rsp.toBitVec
    | .start => fun s => SRegs x t s ∧ Fix r x t
    | .elem c vs os cc => fun s => ERegs x t s c os ∧ Fix r x t ∧ Inv x c vs os cc
    | .read c vs os cc => fun s => ERegs x t s c os ∧ Fix r x t ∧ Inv x c vs os cc ∧
        s.regs.rdx.toBitVec = (areaOf x.k cc).b + BitVec.ofNat 64 (8 * (areaOf x.k cc).n) ∧
        (areaOf x.k cc).n + blockWords x.k ≤ (areaOf x.k cc).W.length
    | .close c vs os cc => fun s => ERegs x t s c os ∧ Fix r x t ∧ CInv x c vs os cc
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dList r)) (dList r) ∗ ((objlistC r).pre x t.noMem ∗ R))
    | .start => fun s => SepProp.Satisfies (FMem r x R ra t s.regs.rsp.toBitVec x.c)
    | .elem _ _ _ cc => fun s => SepProp.Satisfies (FMem r x R ra t s.regs.rsp.toBitVec cc)
    | .read _ _ _ cc => fun s => SepProp.Satisfies (FMem r x R ra t s.regs.rsp.toBitVec (bump x.k cc))
    | .close _ _ _ cc => fun s => SepProp.Satisfies (FMem r x R ra t s.regs.rsp.toBitVec cc)
  meas
    | .entry => fun _ => 2 ^ 65
    | .start => fun _ => x.L.length + 1
    | .elem c _ _ _ => fun _ => x.L.length + 1 - c
    | .read c _ _ _ => fun _ => x.L.length - c
    | .close _ _ _ _ => fun _ => 0

/-! ## Machine-side helpers -/

omit [XHost] in
/-- The grant of `pi_objlist` below the entry `rsp`: six words (four pushes, the slot, a callee's return cell)
and `pi_obj`'s grant. -/
theorem grantL {r : Nat} (hr : r ≤ 2) (q : BitVec 64) :
    memRegion (q - BitVec.ofNat 64 (dList r)) (dList r) =
      memRegion (q - BitVec.ofNat 64 8) 8 ∗ (memRegion (q - BitVec.ofNat 64 16) 8 ∗
        (memRegion (q - BitVec.ofNat 64 24) 8 ∗ (memRegion (q - BitVec.ofNat 64 32) 8 ∗
        (memRegion (q - BitVec.ofNat 64 40) 8 ∗ (memRegion (q - BitVec.ofNat 64 48) 8 ∗
        memRegion (q - BitVec.ofNat 64 48 - BitVec.ofNat 64 (dObj r)) (dObj r)))))) := by
  have hdl : dList r = 128 + 96 * r := rfl
  have hdo : dObj r = 80 + 96 * r := rfl
  have step : ∀ (q : BitVec 64) (d : Nat), 8 ≤ d → d < 2 ^ 64 →
      memRegion (q - BitVec.ofNat 64 d) d =
        memRegion (q - 8#64) 8 ∗ memRegion ((q - 8#64) - BitVec.ofNat 64 (d - 8)) (d - 8) :=
    fun q d h1 h2 => X86WP.region_top_split (n := 8) h1 h2
  rw [step q (dList r) (by omega) (by omega), step (q - 8#64) (dList r - 8) (by omega) (by omega),
    step (q - 8#64 - 8#64) (dList r - 8 - 8) (by omega) (by omega),
    step (q - 8#64 - 8#64 - 8#64) (dList r - 8 - 8 - 8) (by omega) (by omega),
    step (q - 8#64 - 8#64 - 8#64 - 8#64) (dList r - 8 - 8 - 8 - 8) (by omega) (by omega),
    step (q - 8#64 - 8#64 - 8#64 - 8#64 - 8#64) (dList r - 8 - 8 - 8 - 8 - 8) (by omega) (by omega)]
  have e16 : q - 8#64 - 8#64 = q - 16#64 := by rw [BitVec.sub_sub]; rfl
  have e24 : q - 16#64 - 8#64 = q - 24#64 := by rw [BitVec.sub_sub]; rfl
  have e32 : q - 24#64 - 8#64 = q - 32#64 := by rw [BitVec.sub_sub]; rfl
  have e40 : q - 32#64 - 8#64 = q - 40#64 := by rw [BitVec.sub_sub]; rfl
  have e48 : q - 40#64 - 8#64 = q - 48#64 := by rw [BitVec.sub_sub]; rfl
  have en : dList r - 8 - 8 - 8 - 8 - 8 - 8 = dObj r := by rw [hdl, hdo]; omega
  rw [e16, e24, e32, e40, e48, en]

/-- A word load at word `j` of a read-only word list, stated at the goal. -/
theorem wpS_rdw {prog : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {W : List (BitVec 64)} (j : Nat) {addr : BitVec 64}
    (h : ∃ F, P ⊢ (a ↦₆₄ᵣ* W) ∗ F) (hj : j < W.length) (haddr : addr = a + BitVec.ofNat 64 (8 * j))
    (k : X86WP.MemRd (SepProp.Satisfies P) addr .W64 (W.getD j 0#64) →
      X86WP.wpS prog Q E s (SepProp.Satisfies P)) :
    X86WP.wpS prog Q E s (SepProp.Satisfies P) :=
  let ⟨_, hF⟩ := h; k (rdRO j hF hj haddr)

/-- The descriptor of kind `k` out of a memory that holds `DescImg`. -/
theorem desc_pick {P F : SepProp} {k : Nat} (hk : 1 ≤ k ∧ k ≤ 5) (h : P ⊢ DescImg ∗ F) :
    ∃ G, P ⊢ (descAddr k ↦₆₄ᵣ* descWords k) ∗ G := by
  obtain ⟨G, hG⟩ := descImg_pick hk
  exact ⟨G ∗ F, SepProp.entails_trans h (by rw [← SepProp.sepConj_assoc]; exact SepProp.sepConj_mono_left hG)⟩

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

/-- A jump to one of the three exits: the contract's end, the caller's frame unchanged. -/
theorem ol_rej {r : Nat} {x : LArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64} {P : SepProp}
    (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) (h14 : st.regs.r14 = t.regs.r14)
    (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (ha : ConLecheX86.Prove.Exit.GiveUp a := by
      first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr rfl)) :
    (objlistC r).Outcome (dList r) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, SepProp.Satisfies.mono hP hm⟩

theorem pre_eq (r : Nat) (x : LArgs) (t : MachineData) :
    (objlistC r).pre x t = (x.p ↦ᵣ x.L) ∗ Desc.DescImg ∗ ObjCells x.S x.c := rfl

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

/-- A return of `pi_objlist`: what the contract's outcome asks, from the result and the memory. -/
theorem ol_ret {r : Nat} {x : LArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (cf : Cells)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hres : ListRes x st.regs.rdx.toBitVec cf)
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dList r)) (dList r) ∗
      (((x.p ↦ᵣ x.L) ∗ Desc.DescImg ∗ ObjCells x.S cf) ∗ R)) (hd : dList r ≤ 2 ^ 64) :
    (objlistC r).Outcome (dList r) x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem hd
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.sepConj_mono (SepProp.entails_refl _)
    (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono_left ?_))
  rw [objlistC_post]
  exact X86WP.Heap.Entails.sepExists_right cf (SepProp.pure_intro hres)

/-- The stack cells inside the frame, from the entry's stack fact. -/
theorem stk_frame {r : Nat} (hr : r ≤ 2) {q tr : BitVec 64} (h : StackAt (dList r) tr) (hq : tr = q + 40#64) :
    X86WP.RdOK (q - 8#64) 56 ∧ X86WP.WrOK (q - 8#64) 56 := by
  have hdl : dList r = 128 + 96 * r := rfl
  subst hq
  refine ⟨h.1.within ?_, h.2.within ?_⟩ <;>
  · simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-! ## The close -/

theorem r_close {kk : Nat} (hk : XInfixAt code kk) (r : Nat) (hr : r ≤ 2) (x : LArgs) (R : SepProp)
    (ra : Int64) (t : MachineData) (c : Nat) (vs : List Json) (os : List ObjRec) (cc : Cells) :
    (cuts r x R ra t).Region ((objlistC r).Outcome (dList r) x R ra t) (.close c vs os cc) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS⟩, hfix, hci⟩ := hpre
  obtain ⟨c_lt, nolf, val, blk⟩ := hci
  have keep := blk.keep
  have hb : cc.IA.b = x.c.IA.b := keep.2.2.1.1
  have hlen : cc.IA.W.length = x.c.IA.W.length := keep.2.2.1.2.1
  obtain ⟨_, ⟨hIAn, hIA64⟩, _⟩ := hfix.ok
  have hod := hfix.od
  have hod1 : x.od + 1 < cc.IA.W.length := by omega
  have hwIA := hfix.acc.2.2.2.1.1
  have hw : WrOK (s.regs.rbp.toBitVec + 8#64) 8 := by
    rw [hbp]; exact hwIA.within (by bv_omega)
  have ea : cc.IA.b + BitVec.ofNat 64 (8 * (x.od + 1)) = s.regs.rbp.toBitVec + 8#64 := by
    rw [hbp, hb]; bv_omega
  rw [FMem, ObjCells_def, AreaCells_def, AreaCells_def, AreaCells_def,
    ConLecheX86.WordArrays.words_split cc.IA.b cc.IA.W (x.od + 1) hod1, ConLecheX86.WordArrays.ofNat_mul8, ea]
  obtain ⟨hsr, hsw⟩ := stk_frame hr hfix.stk hsp
  xrun hk
  xend
  have hbc := blk_close hfix.k4 hod blk (BitVec.ofNat 64 os.length)
  refine ol_ret (setCnt cc x.od (BitVec.ofNat 64 os.length)) ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ?_ ?_
    (by rw [show dList r = 128 + 96 * r from rfl]; omega)
  · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
    rw [hsp]; bv_omega
  · refine ⟨c + 1, vs, os, ?_, by omega, nolf, val, blk.dec, hbc.1, ?_, hbc.2.1, hbc.2.2.1, hbc.2.2.2.1,
      hbc.2.2.2.2.1, hbc.2.2.2.2.2.1, hbc.2.2.2.2.2.2⟩
    · show s.regs.rbx.toBitVec + 1#64 = x.p + BitVec.ofNat 64 (c + 1)
      rw [hbx, BitVec.ofNat_add, BitVec.add_assoc]
    · simp only [setCnt]; exact getD_set_eq' (by omega)
  · show m ⊨ _
    rw [hsp, grantL hr, ObjCells_def, AreaCells_def, AreaCells_def, AreaCells_def]
    simp only [setCnt]
    rw [← ConLecheX86.WordArrays.words_set cc.IA.b cc.IA.W (x.od + 1) hod1, ConLecheX86.WordArrays.ofNat_mul8, ea,
      ← h13]
    xnormt
    xsep hm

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

theorem r_entry {kk : Nat} (hk : XInfixAt code kk) (r : Nat)
    (hdesc : descC.Meets 0 (Kraken.Labels.label! "pi_desc"))
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (hr : r ≤ 2) (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts r x R ra t).Region ((objlistC r).Outcome (dList r) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hdi, hLI, hsi, hdx, hk1, hk4, hrk, hS, hok, hod⟩, ⟨hrL, hacc⟩, hstk⟩ := hpre
  have hacc0 := hacc
  obtain ⟨hr56, hw64, ⟨hwLA, hwL760⟩, ⟨hwIA, hwI784⟩, ⟨hwRA, hwR808⟩, hdacc⟩ := hacc0
  rw [← hS] at hr56 hw64 hwL760 hwI784 hwR808
  obtain ⟨⟨hLAn, hLA64⟩, ⟨hIAn, hIA64⟩, ⟨hRAn, hRA64⟩⟩ := hok
  have hodW : x.od < x.c.IA.W.length := by omega
  have hwod : WrOK s.regs.rsi.toBitVec 16 := by
    rw [hsi]; exact hwIA.within (by rw [off_toNat (by omega)]; omega)
  have hrd := descAcc_of ⟨hk1, by omega⟩ hdacc
  rw [descWords_length] at hrd
  rw [pre_eq, grantL hr, ObjCells_def, AreaCells_def, AreaCells_def, AreaCells_def, ← hS]
  have hL1 : 1 ≤ x.L.length := by obtain ⟨⟨e, he, hlen⟩, -⟩ := hLI; omega
  have hL64 : x.L.length < 2 ^ 64 := hLI.2
  have hrL' : RdOK s.regs.rdi.toBitVec x.L.length := hdi ▸ hrL
  have hdl : dList r = 128 + 96 * r := rfl
  have hdo : dObj r = 80 + 96 * r := rfl
  have hsr : RdOK (s.regs.rsp.toBitVec - 48#64) 56 := hstk.1.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have hsw : WrOK (s.regs.rsp.toBitVec - 48#64) 56 := hstk.2.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  xrun hk
  · xend
    exact ol_rej hm (by simp only [← SepProp.sepConj_assoc]; exact any_frame) hsaved.2.2.2.2.1
      hsaved.2.2.2.2.2 hdf hkept
  xcallHe hdesc with x.k (frame := F1)
  case hd => omega
  case hmem =>
    simp only [descC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    have e1 : s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 := by bv_omega
    rw [e1, memRegion_zero]
    xent
  case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; bv_omega
  case hdf => exact hdf
  case hargs =>
    show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat % 2 ^ 32 = x.k
    simp only [BitVec.toNat_setWidth]; omega
  case hacc => trivial
  case hstk =>
    show X86WP.Mech.StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8#64)
    exact ⟨hsr.within (by bv_omega), hsw.within (by bv_omega)⟩
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s' hres
    simp only [descC, X86WP.afterCall] at hres
    simp only [descC, SepProp.emp_sepConj]
    rw [← hres] at hrd
    simp only [X86WP.afterCall, Reg64s.get64]
    xnormt
    refine wpS_rdw (a := descAddr x.k) (W := descWords x.k) 2 (addr := s'.regs.rax.toBitVec + 16#64)
      (desc_pick ⟨hk1, by omega⟩ (by xent)) (by rw [descWords_length]; omega) (by rw [hres]) (fun r16 => ?_)
    rw [descWords_get2] at r16
    xrun hk
    · have hkb : ¬ x.k = 4 := k_ne4 hdx (by assumption)
      xcut .start
      · refine ⟨⟨by rw [← hsp]; bv_omega, by simp only [hdr, areaOf_def, hkb, ↓reduceIte], hdi, hsi, r12_eq hdx,
          hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, rfl, hkept, hS⟩,
          ⟨hLI, hk1, hk4, hrk, ⟨⟨hLAn, hLA64⟩, ⟨hIAn, hIA64⟩, ⟨hRAn, hRA64⟩⟩, hod, hrL, hacc,
            by rw [← hsp]; exact hstk, by rw [← hsp]; exact hal⟩⟩
      · rw [slot_eq] at hm
        rw [FMem, ObjCells_def, AreaCells_def, AreaCells_def, AreaCells_def, ← hS, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1,
          ← hsaved.2.2.2.1]
        xnormt
        xsep hm
      · omega
    · have hkb : x.k = 4 := k_eq4 hdx (by assumption)
      xcut .start
      · refine ⟨⟨by rw [← hsp]; bv_omega, by simp only [hdr, areaOf_def, hkb, ↓reduceIte], hdi, hsi, r12_eq hdx,
          hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, rfl, hkept, hS⟩,
          ⟨hLI, hk1, hk4, hrk, ⟨⟨hLAn, hLA64⟩, ⟨hIAn, hIA64⟩, ⟨hRAn, hRA64⟩⟩, hod, hrL, hacc,
            by rw [← hsp]; exact hstk, by rw [← hsp]; exact hal⟩⟩
      · rw [slot_eq] at hm
        rw [FMem, ObjCells_def, AreaCells_def, AreaCells_def, AreaCells_def, ← hS, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1,
          ← hsaved.2.2.2.1]
        xnormt
        xsep hm
      · omega

/-! ## The start: the head word, the opening bracket, the first element or the empty array -/

theorem r_start {kk : Nat} (hk : XInfixAt code kk) (r : Nat) (hr : r ≤ 2)
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts r x R ra t).Region ((objlistC r).Outcome (dList r) x R ra t) .start := by
  xenter hk
  obtain ⟨⟨hsp, hax, hbx, hbp, h12, h14, h15, hdf, hkept, hS⟩, hfix⟩ := hpre
  have hfix' := hfix
  obtain ⟨hLI, hk1, hk4, hrk, hok, hod, hrL, hacc, hstk, hal⟩ := hfix'
  have hok' := hok
  obtain ⟨⟨hLAn, hLA64⟩, ⟨hIAn, hIA64⟩, ⟨hRAn, hRA64⟩⟩ := hok'
  obtain ⟨hsr, hsw⟩ := stk_frame hr hstk hsp
  have hodW : x.od < x.c.IA.W.length := by omega
  have hwIA := hacc.2.2.2.1.1
  have hwod : WrOK s.regs.rbp.toBitVec 16 := by
    rw [hbp]; exact hwIA.within (by rw [off_toNat (by omega)]; omega)
  have hL1 : 1 ≤ x.L.length := by obtain ⟨⟨e, he, hlen⟩, -⟩ := hLI; omega
  have hL64 : x.L.length < 2 ^ 64 := hLI.2
  have hrL' : RdOK s.regs.rbx.toBitVec x.L.length := hbx ▸ hrL
  rw [FMem, ObjCells_def, AreaCells_def, AreaCells_def, AreaCells_def,
    ConLecheX86.WordArrays.words_split x.c.IA.b x.c.IA.W x.od hodW, ConLecheX86.WordArrays.ofNat_mul8, ← hbp,
    ← hbx, ← hS]
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by
    have h := hal; rw [hsp] at h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h; omega
  xrun hk
  refine wpS_rd (a := s.regs.rbx.toBitVec) (L := x.L) 0 (addr := s.regs.rbx.toBitVec) (by xent) (by omega)
    (by simp) (fun r0 => ?_)
  generalize hb0 : x.L.getD 0 0#8 = b0 at r0
  xrun hk
  · xend
    exact ol_rej hm (by simp only [← SepProp.sepConj_assoc]; exact any_frame) h14 h15 hdf hkept
  rename_i h91
  have hnolf1 : 0x0A#8 ∉ x.L.take 1 := nolf_one hL1 (by rw [hb0, h91]; decide)
  have h0 : line x.L = 0x5B :: line (x.L.drop 1) := line_open (by omega) (by rw [hb0, h91])
  rw [ro_split s.regs.rbx.toBitVec x.L (c := 1) (by omega)]
  xcallHe hws with (⟨s.regs.rbx.toBitVec + 1#64, x.L.drop 1⟩ : LineArgs) (frame := f1)
  case hd => omega
  case hmem =>
    simp only [SkipWs.skipWsC, memRegion_zero]
    xnormt
    xent
  case hal => exact hal0
  case hdf => exact hdf
  case hargs => exact ⟨rfl, lineInv_drop hLI hnolf1⟩
  case hacc =>
    show X86WP.RdOK (s.regs.rbx.toBitVec + 1#64) (x.L.drop 1).length
    rw [List.length_drop]
    exact rd_from hrL' rfl hL1 (by decide)
  case hstk =>
    show X86WP.Mech.StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact ⟨hsr.within (by bv_omega), hsw.within (by bv_omega)⟩
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s' hres
    obtain ⟨j, hj, hrdx, hrax, hnolf, hwsd⟩ := hres
    simp only [X86WP.afterCall] at hrdx hrax hj hnolf hwsd
    simp only [List.length_drop] at hj
    have hrd1 : RdOK s'.regs.rdx.toBitVec (x.L.length - (1 + j)) :=
      rd_from hrL' (by rw [hrdx, BitVec.ofNat_add, BitVec.add_assoc]) (by omega) (by omega)
    xrun hk
    refine wpS_rd (a := s.regs.rbx.toBitVec + 1#64) (L := x.L.drop 1) j (addr := s'.regs.rdx.toBitVec)
      (by simp only [SkipWs.skipWsC]; xent) (by simp only [List.length_drop]; omega) hrdx (fun r1 => ?_)
    generalize hb1 : (x.L.drop 1).getD j 0#8 = b1 at r1
    have hj1 : 1 + j < x.L.length := by omega
    have hb1' : x.L[1 + j] = b1 := by rw [← getD_drop hj1]; exact hb1
    have hnolfj : 0x0A#8 ∉ x.L.take (1 + j) := NatList.nolf_add hnolf1 hnolf
    have hws' : ConLeche.Json.skipWs (line (x.L.drop 1)) = line (x.L.drop (1 + j)) := by
      rw [← hwsd, NatList.line_drop_eq (by simp only [List.length_drop]; omega) hnolf, NatList.drop_drop']
    xrun hk
    ·
      rename_i h93
      have h93' : b1 = 93#8 := by simpa using h93
      have hnolf2 : 0x0A#8 ∉ x.L.take (1 + j + 1) := NatList.nolf_succ hnolfj hj1 (by rw [hb1', h93']; decide)
      xcut (.close (1 + j) [] [] (setHd x.c x.od (hdr x)))
      · refine ⟨⟨hsp, by rw [hrdx, hbx, BitVec.ofNat_add, BitVec.add_assoc], hbp, h12, rfl, h14, h15, rfl, hkept,
          hS⟩, hfix, ⟨hj1, hnolf2, ?_, blk_start hok hod⟩⟩
        rw [NatList.line_drop_eq (by omega) hnolf2]
        exact valueJ_empty h0 hws' (by rw [line_cons_of hj1 hb1' (by rw [h93']; decide), h93']; rfl)
      · simp only [SkipWs.skipWsC] at hm
        rw [FMem, ObjCells_def, AreaCells_def, AreaCells_def, AreaCells_def]
        simp only [setHd]
        rw [← ConLecheX86.WordArrays.words_set x.c.IA.b x.c.IA.W x.od hodW, ConLecheX86.WordArrays.ofNat_mul8,
          ← hbp, ← hbx, ← hS, ← hax, ro_split s.regs.rbx.toBitVec x.L (c := 1) (by omega)]
        xnormt
        xsep hm
      · omega

    ·
      rename_i h93
      xcut (.elem (1 + j) [] [] (setHd x.c x.od (hdr x)))
      · refine ⟨⟨hsp, by rw [hrdx, hbx, BitVec.ofNat_add, BitVec.add_assoc], hbp, h12, rfl, h14, h15, rfl, hkept,
          hS⟩, hfix, ⟨by omega, hnolfj,
          contJ_open h0 hws' (line_ne_cons (c := 93#8) hj1 hb1' (by simpa using h93)), blk_start hok hod⟩⟩
      · simp only [SkipWs.skipWsC] at hm
        rw [FMem, ObjCells_def, AreaCells_def, AreaCells_def, AreaCells_def]
        simp only [setHd]
        rw [← ConLecheX86.WordArrays.words_set x.c.IA.b x.c.IA.W x.od hodW, ConLecheX86.WordArrays.ofNat_mul8,
          ← hbp, ← hbx, ← hS, ← hax, ro_split s.regs.rbx.toBitVec x.L (c := 1) (by omega)]
        xnormt
        xsep hm
      · omega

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

theorem r_elem {kk : Nat} (hk : XInfixAt code kk) (r : Nat) (hr : r ≤ 2) (x : LArgs) (R : SepProp)
    (ra : Int64) (t : MachineData) (c : Nat) (vs : List Json) (os : List ObjRec) (cc : Cells) :
    (cuts r x R ra t).Region ((objlistC r).Outcome (dList r) x R ra t) (.elem c vs os cc) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS⟩, hfix, hinv⟩ := hpre
  have blk := hinv.blk
  obtain ⟨hr56, hw64, ⟨hwLA, hwL760⟩, ⟨hwIA, hwI784⟩, ⟨hwRA, hwR808⟩, hdacc⟩ := hfix.acc
  rw [← hS] at hwI784 hwR808
  obtain ⟨hsr, hsw⟩ := stk_frame hr hfix.stk hsp
  have hd12 : s.regs.r12.toBitVec.toNat % 2 ^ 32 = x.k := by
    rw [h12, BitVec.toNat_ofNat]; have := hfix.k4; omega
  rw [FMem, ObjCells_def, AreaCells_def, AreaCells_def, AreaCells_def, ← hS]
  xrun hk
  · xend
    exact ol_rej hm (by simp only [← SepProp.sepConj_assoc]; exact any_frame) h14 h15 hdf hkept
  · rename_i h4 hroom
    have hkb : ¬ x.k = 4 := k_ne4 hd12 h4
    have hIok := blk.ok.2.1
    have hn : (areaOf x.k cc).n + blockWords x.k ≤ (areaOf x.k cc).W.length := by
      simp only [areaOf_def, hkb, ↓reduceIte]
      exact room_ok hIok.1 (by have := hIok.2; omega) (by have := bw_le x.k; omega) hroom
    xcut (.read c vs os cc)
    · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS⟩, hfix, hinv,
        by simp only [areaOf_def, hkb, ↓reduceIte], hn⟩
    · rw [top_bump] at hm
      rw [FMem, ObjCells_def, AreaCells_def, AreaCells_def, AreaCells_def, ← hS]
      simp only [bump, hkb, ↓reduceIte]
      xnormt
      xsep hm
    · have := hinv.c_le; omega
  · xend
    exact ol_rej hm (by simp only [← SepProp.sepConj_assoc]; exact any_frame) h14 h15 hdf hkept
  · rename_i h4 hroom
    have hkb : x.k = 4 := k_eq4 hd12 h4
    have hRok := blk.ok.2.2
    have hn : (areaOf x.k cc).n + blockWords x.k ≤ (areaOf x.k cc).W.length := by
      simp only [areaOf_def, hkb, ↓reduceIte]
      exact room_ok hRok.1 (by have := hRok.2; omega) (by have := bw_le 4; omega) (hkb ▸ hroom)
    xcut (.read c vs os cc)
    · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS⟩, hfix, hinv,
        by simp only [areaOf_def, hkb, ↓reduceIte], hn⟩
    · rw [top_bump] at hm
      rw [FMem, ObjCells_def, AreaCells_def, AreaCells_def, AreaCells_def, ← hS]
      simp only [bump, if_pos hkb]
      xnormt
      xsep hm
    · have := hinv.c_le; omega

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

/-- `pi_obj`'s stack at the call inside the frame: its grant and its return cell lie in `pi_objlist`'s grant. -/
theorem stk_obj {r : Nat} (hr : r ≤ 2) {q tr : BitVec 64} (h : StackAt (dList r) tr) (hq : tr = q + 40#64) :
    StackAt (dObj r) (q - 8#64) := by
  have hdl : dList r = 128 + 96 * r := rfl
  have hdo : dObj r = 80 + 96 * r := rfl
  subst hq
  refine ⟨h.1.within ?_, h.2.within ?_⟩ <;>
  · simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem any_absorbL {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← SepProp.sepConj_assoc] at hm; exact SepProp.Satisfies.mono any_frame hm

/-- `ps_skip_ws`'s stack at a call inside the frame: its return cell lies in `pi_objlist`'s grant. -/
theorem stk_skip {r : Nat} (hr : r ≤ 2) {q tr : BitVec 64} (h : StackAt (dList r) tr) (hq : tr = q + 40#64) :
    StackAt 0 (q - 8#64) := by
  have hdl : dList r = 128 + 96 * r := rfl
  subst hq
  refine ⟨h.1.within ?_, h.2.within ?_⟩ <;>
  · simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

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

/-- A give-up of a callee: the contract's end, the caller's frame unchanged. -/
theorem ol_end {r : Nat} {x : LArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (hg : GiveUpAt t a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (objlistC r).Outcome (dList r) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨hg, hm⟩

theorem r_read {kk : Nat} (hk : XInfixAt code kk) (r : Nat) (hr : r ≤ 2)
    (hobj : (objC r).Meets (dObj r) (Kraken.Labels.label! "pi_obj"))
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : Nat) (vs : List Json) (os : List ObjRec)
    (cc : Cells) :
    (cuts r x R ra t).Region ((objlistC r).Outcome (dList r) x R ra t) (.read c vs os cc) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS⟩, hfix, hinv, hrdx, hn⟩ := hpre
  have blk := hinv.blk
  have hc := hinv.c_le
  have hLI := hfix.li
  have hL64 : x.L.length < 2 ^ 64 := hLI.2
  have hrL' : RdOK s.regs.rbx.toBitVec (x.L.drop c).length := by
    rw [List.length_drop]; exact rd_from hfix.rdL hbx hc (by omega)
  have hd12 : s.regs.r12.toBitVec.toNat % 2 ^ 32 = x.k := by
    rw [h12, BitVec.toNat_ofNat]; have := hfix.k4; omega
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by
    have h := hfix.al; rw [hsp] at h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h; omega
  have hacc' : ObjAcc x.S (bump x.k cc) :=
    objAcc_keep (objAcc_keep hfix.acc blk.keep) (bump_keep _ _ (fun _ => False) (fun _ => False))
  have hokb : (bump x.k cc).OK := bump_ok blk.ok hn
  obtain ⟨hba, -, hna⟩ := bump_area x.k cc
  rw [FMem, ro_split x.p x.L (c := c) hc, ← hbx]
  xrun hk
  xcallHe hobj with (⟨s.regs.rbx.toBitVec, x.L.drop c, x.k, x.S, bump x.k cc, (areaOf x.k cc).n⟩ : OArgs)
    (frame := f1)
  case hd => have : dObj r = 80 + 96 * r := rfl; omega
  case hmem =>
    simp only [objC_pre, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal0
  case hdf => exact hdf
  case hargs =>
    rw [objC_args]
    refine ⟨rfl, lineInv_drop hLI hinv.nolf, ?_, hfix.k1, by dsimp only; have := hfix.k4; omega, hfix.rk, ?_, hS,
      hokb, by dsimp only; omega⟩
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec)).toNat % 2 ^ 32 = x.k
      simp only [BitVec.toNat_setWidth]; omega
    · show s.regs.rdx.toBitVec = _
      rw [hba]; exact hrdx
  case hacc => exact ⟨hrL', hacc'⟩
  case hstk => exact stk_obj hr hfix.stk hsp
  case hend =>
    intro ra' a' s' hends hm'
    refine X86WP.Runs.done (Or.inl (ol_end (ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept) ?_))
    repeat (first | exact hm' | replace hm' := any_absorbL hm')
  case hret =>
    intro s' _
    simp only [objC_post]
    refine wpS_open1 (fun c' hres' => ?_)
    obtain ⟨q, v, o, hrdq, hq, hnolfq, hval, hdec, hblk', hkeep', hok', htop', h4', hfr'⟩ := hres'
    simp only [X86WP.afterCall, MachineData.noMem] at hrdq
    simp only [List.length_drop] at hq
    simp only [X86WP.afterCall, Reg64s.get64, MachineData.noMem]
    rw [ro_split s.regs.rbx.toBitVec (x.L.drop c) (c := q) (by simp only [List.length_drop]; omega), ← hrdq]
    xnormt
    xrun hk
    have hLc : LineInv (x.L.drop c) := lineInv_drop hLI hinv.nolf
    have hLq : LineInv ((x.L.drop c).drop q) := lineInv_drop hLc hnolfq
    have hrq : RdOK s'.regs.rdx.toBitVec ((x.L.drop c).drop q).length := by
      simp only [List.length_drop]
      have := rd_from hrL' hrdq (by simp only [List.length_drop]; omega) (by omega)
      simp only [List.length_drop] at this; exact this
    xcallHe hws with (⟨s'.regs.rdx.toBitVec, (x.L.drop c).drop q⟩ : LineArgs) (frame := f2)
    case hd => omega
    case hmem =>
      simp only [SkipWs.skipWsC, memRegion_zero]
      xnormt
      xent
    case hal => exact hal0
    case hdf => rfl
    case hargs => exact ⟨rfl, hLq⟩
    case hacc => exact hrq
    case hstk => exact stk_skip hr hfix.stk hsp
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s2 hres2
      obtain ⟨j1, hj1, hrd2, hrax2, hnolf2, hwsd2⟩ := hres2
      simp only [X86WP.afterCall] at hrd2 hrax2 hj1 hnolf2 hwsd2
      simp only [List.length_drop] at hj1
      have hrd1 : RdOK s2.regs.rdx.toBitVec (((x.L.drop c).drop q).length - j1) := by
        have := rd_from hrq hrd2 (by simp only [List.length_drop]; omega) (by omega)
        exact this
      xrun hk
      refine wpS_rd (a := s'.regs.rdx.toBitVec) (L := (x.L.drop c).drop q) j1 (addr := s2.regs.rdx.toBitVec)
        (by simp only [SkipWs.skipWsC]; xent) (by simp only [List.length_drop]; omega) hrd2 (fun r1 => ?_)
      generalize hb1 : ((x.L.drop c).drop q).getD j1 0#8 = b1 at r1
      have hc2 : c + q + j1 < x.L.length := by omega
      have hb1' : x.L[c + q + j1] = b1 := by
        rw [← hb1, NatList.drop_drop', getD_drop (by omega)]
      have hq1 : 1 ≤ q := by
        have := parseValue_shorter hval; simp only [List.length_drop] at this; omega
      have hv : parseValue (line (x.L.drop c)) = some (v, line (x.L.drop (c + q))) := by
        rw [hval, NatList.line_drop_eq (by simp only [List.length_drop]; omega) hnolfq, NatList.drop_drop']
      have hws1 : ConLeche.Json.skipWs (line (x.L.drop (c + q))) = line (x.L.drop (c + q + j1)) := by
        rw [← NatList.drop_drop', ← hwsd2, NatList.line_drop_eq (by simp only [List.length_drop]; omega) hnolf2,
          NatList.drop_drop', NatList.drop_drop', Nat.add_assoc]
      have hnolf2' := hnolf2
      have hn3 : 0x0A#8 ∉ x.L.take (c + q + j1) := by
        rw [NatList.drop_drop'] at hnolf2
        exact NatList.nolf_add (NatList.nolf_add hinv.nolf hnolfq) hnolf2
      have hblk : Blk x (vs ++ [v]) (os ++ [o]) c' := blk_step hfix.k4 hfix.od blk hdec hblk' hkeep' hok' htop' h4' hfr'
      have hrx2 : s2.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (c + q + j1) := by
        rw [hrd2, hrdq, hbx, addr3]
      xrun hk
      ·
        rename_i hcomma
        have hcm : line (x.L.drop (c + q + j1)) = 0x2C :: line (x.L.drop (c + q + j1 + 1)) := by
          rw [line_cons_of hc2 hb1' (by rw [hcomma]; decide), hcomma]; rfl
        have hn4 : 0x0A#8 ∉ x.L.take (c + q + j1 + 1) := NatList.nolf_succ hn3 hc2 (by rw [hb1', hcomma]; decide)
        have hjl : j1 < ((x.L.drop c).drop q).length := by simp only [List.length_drop]; omega
        have hnj : 0x0A#8 ∉ ((x.L.drop c).drop q).take (j1 + 1) :=
          NatList.nolf_succ hnolf2' hjl (by rw [← getD_get hjl, hb1, hcomma]; decide)
        have ea2 : s'.regs.rdx.toBitVec + BitVec.ofNat 64 (j1 + 1) = s2.regs.rdx.toBitVec + 1#64 := by
          rw [hrd2, BitVec.ofNat_add, BitVec.add_assoc]
        simp only [SkipWs.skipWsC]
        rw [ro_split s'.regs.rdx.toBitVec ((x.L.drop c).drop q) (c := j1 + 1) (by omega), ea2]
        xnormt
        xcallHe hws with (⟨s2.regs.rdx.toBitVec + 1#64, ((x.L.drop c).drop q).drop (j1 + 1)⟩ : LineArgs)
          (frame := f3)
        case hd => omega
        case hmem =>
          simp only [SkipWs.skipWsC, memRegion_zero]
          xnormt
          xent
        case hal => exact hal0
        case hdf => rfl
        case hargs => exact ⟨rfl, lineInv_drop hLq hnj⟩
        case hacc =>
          show RdOK (s2.regs.rdx.toBitVec + 1#64) (((x.L.drop c).drop q).drop (j1 + 1)).length
          have := rd_from hrd1 (j := 1) rfl (by omega) (by decide)
          rw [List.length_drop]
          rw [show ((x.L.drop c).drop q).length - j1 - 1 = ((x.L.drop c).drop q).length - (j1 + 1) by omega] at this
          exact this
        case hstk => exact stk_skip hr hfix.stk hsp
        case hend => intro _ _ _ h; exact h.elim
        case hret =>
          intro s3 hres3
          obtain ⟨j2, hj2, hrd3, hrax3, hnolf3, hwsd3⟩ := hres3
          simp only [X86WP.afterCall] at hrd3 hrax3 hj2 hnolf3 hwsd3
          have hL3 : ((x.L.drop c).drop q).drop (j1 + 1) = x.L.drop (c + q + j1 + 1) := by
            rw [NatList.drop_drop', NatList.drop_drop', show c + (q + (j1 + 1)) = c + q + j1 + 1 by omega]
          rw [hL3] at hwsd3 hnolf3 hj2
          simp only [List.length_drop] at hj2
          have hws2 : ConLeche.Json.skipWs (line (x.L.drop (c + q + j1 + 1))) =
              line (x.L.drop (c + q + j1 + 1 + j2)) := by
            rw [← hwsd3, NatList.line_drop_eq (by simp only [List.length_drop]; omega) hnolf3, NatList.drop_drop']
          have hw64 : WrOK (s.regs.r14.toBitVec + 64#64) 8 := by rw [hS]; exact hfix.acc.2.1
          simp only [X86WP.afterCall, Reg64s.get64]
          rw [ObjCells_def, ← hS]
          xnormt
          xrun hk
          · xend
            exact ol_rej hm (by simp only [← SepProp.sepConj_assoc]; exact any_frame) h14 h15 rfl hkept
          · xcut (.elem (c + q + j1 + 1 + j2) (vs ++ [v]) (os ++ [o]) { c' with fuel := c'.fuel - 1#64 })
            · refine ⟨⟨hsp, ?_, hbp, h12, ?_, h14, h15, rfl, hkept, hS⟩, hfix, ⟨by omega,
                NatList.nolf_add hn4 hnolf3, contJ_step hinv.cont hv hws1 hcm hws2, blk_fuel hblk _ (sub_one_le_of_ult (by assumption) (Cells.Keep.fuel_le hblk.keep))⟩⟩
              · show s3.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (c + q + j1 + 1 + j2)
                rw [hrd3, hrd2, hrdq, hbx, addr5]
              · show s.regs.r13.toBitVec + 1#64 = BitVec.ofNat 64 (os ++ [o]).length
                rw [h13, r13_succ, List.length_append, List.length_singleton]
            · simp only [SkipWs.skipWsC] at hm
              rw [FMem, ObjCells_def, ro_split x.p x.L (c := c) hc, ← hbx,
                ro_split s.regs.rbx.toBitVec (x.L.drop c) (c := q) (by simp only [List.length_drop]; omega), ← hrdq,
                ro_split s'.regs.rdx.toBitVec ((x.L.drop c).drop q) (c := j1 + 1) (by omega), ea2, ← hS]
              xnormt
              xsep hm
            · omega
      ·
        xend
        exact ol_rej hm (by simp only [← SepProp.sepConj_assoc]; exact any_frame) h14 h15 rfl hkept
      ·
        rename_i hcomma hcl
        have hn4 : 0x0A#8 ∉ x.L.take (c + q + j1 + 1) := NatList.nolf_succ hn3 hc2 (by rw [hb1', hcl]; decide)
        have hclose : line (x.L.drop (c + q + j1)) = 0x5D :: line (x.L.drop (c + q + j1 + 1)) := by
          rw [line_cons_of hc2 hb1' (by rw [hcl]; decide), hcl]; rfl
        xcut (.close (c + q + j1) (vs ++ [v]) (os ++ [o]) c')
        · refine ⟨⟨hsp, hrx2, hbp, h12, ?_, h14, h15, rfl, hkept, hS⟩, hfix, ⟨hc2, hn4, ?_, hblk⟩⟩
          · show s.regs.r13.toBitVec + 1#64 = BitVec.ofNat 64 (os ++ [o]).length
            rw [h13, r13_succ, List.length_append, List.length_singleton]
          · rw [NatList.line_drop_eq (by omega) hn4]
            exact valueJ_end hinv.cont hv hws1 hclose
        · simp only [SkipWs.skipWsC] at hm
          rw [FMem, ro_split x.p x.L (c := c) hc, ← hbx,
            ro_split s.regs.rbx.toBitVec (x.L.drop c) (c := q) (by simp only [List.length_drop]; omega), ← hrdq]
          xnormt
          xsep hm
        · omega

/-! ## The contract -/

/-- **`pi_objlist` meets its contract at rank bound `r ≤ 2`**, given `pi_obj`'s contract at the same bound and the
contracts of `pi_desc` and `ps_skip_ws`, on every host that holds its code, at every placement `kk`. -/
theorem piObjlist_meets_code {kk : Nat} (hk : XInfixAt code kk) {r : Nat} (hr : r ≤ 2)
    (hobj : (objC r).Meets (dObj r) (Kraken.Labels.label! "pi_obj"))
    (hdesc : descC.Meets 0 (Kraken.Labels.label! "pi_desc"))
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws")) :
    (objlistC r).Meets (dList r) (Kraken.Labels.label! "pi_objlist") := by
  intro x R ra t hcall hargs hacc hstk
  have hdl : dList r = 128 + 96 * r := rfl
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts r x R ra t).runs_label (fun
    | .entry => r_entry hk r hdesc hws hr x R ra t
    | .start => r_start hk r hr hws x R ra t
    | .elem c vs os cc => r_elem hk r hr x R ra t c vs os cc
    | .read c vs os cc => r_read hk r hr hobj hws x R ra t c vs os cc
    | .close c vs os cc => r_close hk r hr x R ra t c vs os cc)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

/-- **`pi_objlist` meets its contract**: the code the reader reads from the pinned text of `pi_objlist`, placed anywhere in any host program, at rank bound `r ≤ 2`, given `pi_obj`'s contract at `r`
and the contracts of `pi_desc` and `ps_skip_ws`. -/
theorem pi_objlist_meets {kk : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pi_objlist kk) {r : Nat} (hr : r ≤ 2)
    (hobj : (objC r).Meets (dObj r) (Kraken.Labels.label! "pi_obj"))
    (hdesc : descC.Meets 0 (Kraken.Labels.label! "pi_desc"))
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws")) :
    (objlistC r).Meets (dList r) (Kraken.Labels.label! "pi_objlist") :=
  piObjlist_meets_code (code_eq_text ▸ hk) hr hobj hdesc hws

end ConLecheX86.Prove.F1.ObjList
