import ConLecheX86.F2.Prove.Lvl.FlatInv
import ConLecheX86.F2.Prove.Lvl.ZwwGoC
import ConLecheX86.F2.Prove.Ctx.CtxOpenCuts
import ConLecheX86.F2.Prove.F11.DmatchTcm
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Flat
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Lvl.Flat

/-! ## The code -/

/-- `lvl_flat:` (26 instructions). -/
def b0 : Program := ⸨prog|
lvl_flat:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $5192, %rsp
  movl %esi, %r13d
  xorl %r8d, %r8d
  movq $0, 264(%rsp)
  movq $0, 272(%rsp)
  movq $0, 280(%rsp)
  movq $0, 288(%rsp)
  movq $0, 296(%rsp)
  movq $0, 304(%rsp)
  movq $0, 312(%rsp)
  movq $0, 320(%rsp)
  movq $0, 328(%rsp)
  movq $0, 336(%rsp)
  movq $0, 344(%rsp)
  movq $0, 352(%rsp)
  movq $0, 360(%rsp)
  movq $0, 368(%rsp)
  movq $0, 376(%rsp)
  movq $0, 384(%rsp)
  movabsq $11400714819323198485, %r10
  leaq 392(%rsp), %r12
  leaq 264(%rsp), %r11⸩

/-- `lvl_flat__side:` (4 instructions). -/
def b1 : Program := ⸨prog|
lvl_flat__side:
  xorl %ebx, %ebx
  xorl %esi, %esi
  movl $600, %ebp
  movq %r12, %r9⸩

/-- `lvl_flat__node:` (11 instructions). -/
def b2 : Program := ⸨prog|
lvl_flat__node:
  movzbl 0(%r15,%rdi,4), %eax
  cmpl $18, %eax
  je lvl_flat__max
  cmpl $20, %eax
  je lvl_flat__param
  cmpl $17, %eax
  je lvl_flat__succ
  cmpl $16, %eax
  jne lvl_flat__none
  cmpl %ebx, %esi
  cmoval %esi, %ebx⸩

/-- `lvl_flat__pop:` (6 instructions). -/
def b3 : Program := ⸨prog|
lvl_flat__pop:
  cmpq %r12, %r9
  je lvl_flat__done
  subq $8, %r9
  movl (%r9), %edi
  movl 4(%r9), %esi
  jmp lvl_flat__node⸩

/-- `lvl_flat__max:` (8 instructions). -/
def b4 : Program := ⸨prog|
lvl_flat__max:
  subl $1, %ebp
  jb lvl_flat__none
  movl 12(%r15,%rdi,4), %eax
  movl %eax, (%r9)
  movl %esi, 4(%r9)
  addq $8, %r9
  movl 8(%r15,%rdi,4), %edi
  jmp lvl_flat__node⸩

/-- `lvl_flat__succ:` (5 instructions). -/
def b5 : Program := ⸨prog|
lvl_flat__succ:
  subl $1, %ebp
  jb lvl_flat__none
  addl $1, %esi
  movl 8(%r15,%rdi,4), %edi
  jmp lvl_flat__node⸩

/-- `lvl_flat__param:` (7 instructions). -/
def b6 : Program := ⸨prog|
lvl_flat__param:
  cmpl %ebx, %esi
  cmoval %esi, %ebx
  cmpl $7, %esi
  ja lvl_flat__none
  movq %rdi, %rcx
  imulq %r10, %rcx
  shrq $58, %rcx⸩

/-- `lvl_flat__probe:` (9 instructions). -/
def b7 : Program := ⸨prog|
lvl_flat__probe:
  movl $1, %edx
  shlq %cl, %rdx
  testq %rdx, %r8
  je lvl_flat__new
  cmpl %edi, 8(%rsp,%rcx,4)
  je lvl_flat__have
  addl $1, %ecx
  andl $63, %ecx
  jmp lvl_flat__probe⸩

/-- `lvl_flat__new:` (4 instructions). -/
def b8 : Program := ⸨prog|
lvl_flat__new:
  orq %rdx, %r8
  cmpq $-1, %r8
  je lvl_flat__none
  movl %edi, 8(%rsp,%rcx,4)⸩

/-- `lvl_flat__have:` (2 instructions). -/
def b9 : Program := ⸨prog|
lvl_flat__have:
  orq %rdx, (%r11,%rsi,8)
  jmp lvl_flat__pop⸩

/-- `lvl_flat__done:` (7 instructions). -/
def b10 : Program := ⸨prog|
lvl_flat__done:
  leaq 328(%rsp), %rax
  cmpq %rax, %r11
  je lvl_flat__both
  movl %ebx, (%rsp)
  movq %rax, %r11
  movl %r13d, %edi
  jmp lvl_flat__side⸩

/-- `lvl_flat__both:` (11 instructions). -/
def b11 : Program := ⸨prog|
lvl_flat__both:
  movl (%rsp), %ecx
  movl %ebx, %esi
  cmpl %esi, %ecx
  cmoval %ecx, %esi
  movl $7, %eax
  cmpl %eax, %esi
  cmoval %eax, %esi
  xorl %r9d, %r9d
  xorl %r10d, %r10d
  xorl %r11d, %r11d
  xorl %r12d, %r12d⸩

/-- `lvl_flat__k:` (17 instructions). -/
def b12 : Program := ⸨prog|
lvl_flat__k:
  orq 264(%rsp,%rsi,8), %r9
  orq 328(%rsp,%rsi,8), %r10
  movq %r9, %rax
  orq %r10, %rax
  movq %rax, %rdx
  xorq %r10, %rax
  orq %rax, %r11
  xorq %r9, %rdx
  orq %rdx, %r12
  subl $1, %esi
  jae lvl_flat__k
  movl $4, %eax
  testq %r11, %r11
  jne lvl_flat__b1
  cmpl %ebx, %ecx
  ja lvl_flat__b1
  movl $5, %eax⸩

/-- `lvl_flat__b1:` (5 instructions). -/
def b13 : Program := ⸨prog|
lvl_flat__b1:
  testq %r12, %r12
  jne lvl_flat__out
  cmpl %ecx, %ebx
  ja lvl_flat__out
  orl $2, %eax⸩

/-- `lvl_flat__out:` (6 instructions). -/
def b14 : Program := ⸨prog|
lvl_flat__out:
  addq $5192, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `lvl_flat__none:` (2 instructions). -/
def b15 : Program := ⸨prog|
lvl_flat__none:
  xorl %eax, %eax
  jmp lvl_flat__out⸩

/-- **The code of `lvl_flat`** (`lvl_flat.s`). -/
def code : Program :=
  b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15

/-! ## An array split around the cells that a step reads or writes -/

section
variable {a e : BitVec 64} {j : Nat}

/-- What stands beside cell `j`. -/
def rest32 (a : BitVec 64) (vs : List (BitVec 32)) (j : Nat) : SepProp :=
  (X86WP.Heap.pointsToWords32 a (vs.take j)) ∗ (X86WP.Heap.pointsToWords32 (a + BitVec.ofNat 64 (4 * j) + 4#64) (vs.drop (j + 1)))

theorem cell32 {vs : List (BitVec 32)} (hj : j < vs.length) (he : e = a + BitVec.ofNat 64 (4 * j)) : X86WP.Heap.pointsToWords32 a vs = (e ↦₃₂ vs.getD j 0#32) ∗ rest32 a vs j := by
  subst he; exact WordList.words32_cell a vs j hj

theorem cell32_set {vs : List (BitVec 32)} (hj : j < vs.length) (he : e = a + BitVec.ofNat 64 (4 * j)) (v : BitVec 32) :
    X86WP.Heap.pointsToWords32 a (vs.set j v) = (e ↦₃₂ v) ∗ rest32 a vs j := by
  subst he; exact (WordList.words32_cell_set a vs j hj v).symm

/-- What stands beside the cells `j` and `j + 1`. -/
def rest32' (a : BitVec 64) (vs : List (BitVec 32)) (j : Nat) : SepProp :=
  (X86WP.Heap.pointsToWords32 a (vs.take j)) ∗ (X86WP.Heap.pointsToWords32 (a + BitVec.ofNat 64 (4 * j) + 4#64 + 4#64) (vs.drop (j + 2)))

theorem pair32 {vs : List (BitVec 32)} (hj : j + 1 < vs.length) (he : e = a + BitVec.ofNat 64 (4 * j)) :
    X86WP.Heap.pointsToWords32 a vs = (e ↦₃₂ vs.getD j 0#32) ∗ ((e + 4#64) ↦₃₂ vs.getD (j + 1) 0#32) ∗ rest32' a vs j := by
  subst he
  have h1 : vs.drop (j + 1) = vs.getD (j + 1) 0#32 :: vs.drop (j + 2) := by
    rw [List.drop_eq_getElem_cons hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  rw [WordList.words32_cell a vs j (by omega), h1, X86WP.Heap.pointsToWords32_cons]
  unfold rest32'
  rw [sepConj_left_comm (X86WP.Heap.pointsToWords32 a (vs.take j))]

theorem pair32_set {vs : List (BitVec 32)} (hj : j + 1 < vs.length) (he : e = a + BitVec.ofNat 64 (4 * j)) (v w : BitVec 32) :
    X86WP.Heap.pointsToWords32 a ((vs.set j v).set (j + 1) w) = (e ↦₃₂ v) ∗ ((e + 4#64) ↦₃₂ w) ∗ rest32' a vs j := by
  rw [pair32 (by simpa using hj) he]
  have e1 : ((vs.set j v).set (j + 1) w).getD j 0#32 = v := by rw [getD_set_ne (by omega), getD_set_self (by omega)]
  have e2 : ((vs.set j v).set (j + 1) w).getD (j + 1) 0#32 = w := getD_set_self (by simpa using hj)
  have e3 : ((vs.set j v).set (j + 1) w).take j = vs.take j := by rw [List.take_set_of_le (by omega), List.take_set_of_le (Nat.le_refl j)]
  have e4 : ((vs.set j v).set (j + 1) w).drop (j + 2) = vs.drop (j + 2) := by rw [List.drop_set_of_lt (by omega), List.drop_set_of_lt (by omega)]
  rw [e1, e2]; unfold rest32'; rw [e3, e4]

def rest64 (a : BitVec 64) (vs : List (BitVec 64)) (j : Nat) : SepProp :=
  (a ↦₆₄* vs.take j) ∗ ((a + BitVec.ofNat 64 (8 * j) + 8#64) ↦₆₄* vs.drop (j + 1))

theorem cell64 {vs : List (BitVec 64)} (hj : j < vs.length) (he : e = a + BitVec.ofNat 64 (8 * j)) : (a ↦₆₄* vs) = (e ↦₆₄ vs.getD j 0#64) ∗ rest64 a vs j := by
  subst he; exact WordList.words_cell a vs j hj

theorem cell64_set {vs : List (BitVec 64)} (hj : j < vs.length) (he : e = a + BitVec.ofNat 64 (8 * j)) (v : BitVec 64) : (a ↦₆₄* vs.set j v) = (e ↦₆₄ v) ∗ rest64 a vs j := by
  subst he; exact (WordList.words_cell_set a vs j hj v).symm

end

/-! ## The contract -/

/-- The ghost values: the arena, the store, the stack area's bottom, the two handles and their levels. -/
structure Args where
  B : BitVec 64
  st : Store
  us : List (BitVec 32)
  lo : BitVec 64
  u : Nat
  l : Level
  v : Nat
  m : Level

/-- The memory of a call: the arena's units, read only by the code, and the stack area. -/
def Cells (x : Args) (rsp : BitVec 64) : SepProp := (X86WP.Heap.pointsToWords32 x.B x.us) ∗ memRegion x.lo (rsp.toNat - x.lo.toNat)

/-- **The contract of `lvl_flat`** (System V, reservation 0; not guarded: 5,224 bytes below `rsp`): the memory is as it was, `rax` the answer. -/
noncomputable def flatC [XHost] : Contract Args where
  pre x t := Cells x t.regs.rsp.toBitVec
  args x t := t.regs.r15.toBitVec = x.B ∧ t.regs.rdi.toBitVec.toNat = x.u ∧ t.regs.rsi.toBitVec.toNat = x.v ∧ x.st.WF2 ∧ ArenaOK2 x.st x.us ∧
    x.st.decodeL x.u = some x.l ∧ x.st.decodeL x.v = some x.m ∧ x.lo.toNat + 5224 ≤ t.regs.rsp.toBitVec.toNat
  post x t _ := Cells x t.regs.rsp.toBitVec
  res x _ s := s.regs.rax.toBitVec = BitVec.ofNat 64 (flatCode x.l x.m)
  ends _ _ _ _ := False
  acc x t := RdOK x.B (4 * x.us.length) ∧ StackArea x.lo t.regs.rsp.toBitVec

variable [XHost]

/-- What a call gives. -/
structure Env (x : Args) (t : MachineData) : Prop where
  r15 : t.regs.r15.toBitVec = x.B
  rdi : t.regs.rdi.toBitVec.toNat = x.u
  rsi : t.regs.rsi.toBitVec.toNat = x.v
  wf : x.st.WF2
  ar : ArenaOK2 x.st x.us
  dl : x.st.decodeL x.u = some x.l
  dm : x.st.decodeL x.v = some x.m
  room : x.lo.toNat + 5224 ≤ t.regs.rsp.toBitVec.toNat
  rd : RdOK x.B (4 * x.us.length)
  area : StackArea x.lo t.regs.rsp.toBitVec

/-- The frame's base. -/
def fp (t : MachineData) : BitVec 64 := t.regs.rsp.toBitVec - 5224#64

theorem Env.fp_toNat {x : Args} {t : MachineData} (h : Env x t) : (fp t).toNat + 5224 = t.regs.rsp.toBitVec.toNat := by
  have := h.room
  have := t.regs.rsp.toBitVec.isLt
  unfold fp
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem Env.wr {x : Args} {t : MachineData} (h : Env x t) : WrOK (fp t) 5232 := by
  have h1 := h.fp_toNat
  have h2 := h.room
  refine h.area.2.2.within ?_
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]; omega

/-! ## What the walk keeps -/

/-- The walk's ghost values: the side, what the first side left, the leaves noted, the parameters, the steps left, the largest offset, the frame's contents, the places taken. -/
structure G where
  rt : Bool
  Nl : List (Option Name × Nat)
  Pl : List Name
  N : List (Option Name × Nat)
  P : List Name
  n : Nat
  c : Nat
  cl : BitVec 32
  T : List (BitVec 32)
  g : BitVec 64
  A : List (BitVec 64)
  B : List (BitVec 64)
  ws : List (BitVec 32)

/-- The walk's stack in the frame: the entry pushed last stands highest. -/
def StkOK (st : Store) (ws : List (BitVec 32)) : List (Level × Nat) → Prop
  | [] => True
  | (a, s) :: S => st.decodeL (ws.getD (2 * S.length) 0#32).toNat = some a ∧ (ws.getD (2 * S.length + 1) 0#32).toNat = s ∧ StkOK st ws S

omit [XHost] in
/-- A push above does not touch it. -/
theorem StkOK.set {st : Store} {ws : List (BitVec 32)} : ∀ {S : List (Level × Nat)} {j : Nat} {v : BitVec 32}, StkOK st ws S → 2 * S.length ≤ j → StkOK st (ws.set j v) S
  | [], _, _, _, _ => trivial
  | (a, s) :: S, j, v, ⟨h1, h2, h3⟩, hj => by
    simp only [List.length_cons] at hj
    exact ⟨by rw [getD_set_ne (by omega)]; exact h1, by rw [getD_set_ne (by omega)]; exact h2, h3.set (by omega)⟩

/-- **The model's walk from here is the whole model's.** -/
def Run (x : Args) (o : G) (r : Option (List (Option Name × Nat) × List Name)) : Prop :=
  if o.rt then walk [(x.l, 0)] 600 [] [] = some (o.Nl, o.Pl) ∧ walk [(x.m, 0)] 600 [] o.Pl = r else walk [(x.l, 0)] 600 [] [] = r

omit [XHost] in
theorem Run.stop {x : Args} {o : G} (h : Run x o none) : flatCode x.l x.m = 0 := by
  unfold Run at h
  split at h
  · exact flatCode_none' h.1 h.2
  · exact flatCode_none h

/-- **The registers and the frame's meaning** at every cut of the walk, `S` what stands on its stack. -/
structure GOK (x : Args) (t : MachineData) (o : G) (S : List (Level × Nat)) (s : MachineData) : Prop where
  sp : s.regs.rsp.toBitVec = fp t
  r15 : s.regs.r15 = t.regs.r15
  r14 : s.regs.r14 = t.regs.r14
  r13 : s.regs.r13.toBitVec.toNat = x.v
  r12 : s.regs.r12.toBitVec = s.regs.rsp.toBitVec + 392#64
  r11 : s.regs.r11.toBitVec = s.regs.rsp.toBitVec + (if o.rt then 328#64 else 264#64)
  r10 : s.regs.r10.toBitVec = 11400714819323198485#64
  r9 : s.regs.r9.toBitVec = s.regs.rsp.toBitVec + 392#64 + BitVec.ofNat 64 (8 * S.length)
  r8 : s.regs.r8.toBitVec = o.g
  rbp : s.regs.rbp.toBitVec.toNat = o.n
  rbx : s.regs.rbx.toBitVec.toNat = o.c
  df : s.df = false
  kept : Kept t s
  tab : TabOK x.st o.T o.g o.P
  eA : EOK x.st o.T o.g (if o.rt then o.Nl else o.N) o.P o.A
  eB : EOK x.st o.T o.g (if o.rt then o.N else []) o.P o.B
  cL : o.rt = true → COK o.cl.toNat o.Nl
  stk : StkOK x.st o.ws S
  wsl : o.ws.length = 1200
  room : o.n + S.length ≤ 600
  offs : ∀ q ∈ S, q.2 + o.n ≤ 600
  cb : o.c ≤ 600

/-- The memory: the return cell and the saved registers, the frame at `F`, the arena, the stack area below. -/
def Mem (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) (o : G) (F : BitVec 64) : SepProp :=
  ((F + 5224#64) ↦₆₄ ra.toBitVec) ∗ ((F + 5216#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((F + 5208#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((F + 5200#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((F + 5192#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (F ↦₃₂ o.cl) ∗ memRegion (F + 4#64) 4 ∗ (X86WP.Heap.pointsToWords32 (F + 8#64) o.T) ∗ ((F + 264#64) ↦₆₄* o.A) ∗ ((F + 328#64) ↦₆₄* o.B) ∗
    (X86WP.Heap.pointsToWords32 (F + 392#64) o.ws) ∗ (X86WP.Heap.pointsToWords32 x.B x.us) ∗ memRegion x.lo (F.toNat - x.lo.toNat) ∗ R

/-! ## The cut table -/

inductive Cut
  | entry
  /-- a level `a` in `edi` with its offset `s` in `esi` -/
  | node (o : G) (S : List (Level × Nat)) (a : Level) (s : Nat)
  /-- the leaf is noted -/
  | pop (o : G) (S : List (Level × Nat))
  /-- the parameter `y` is looked up, `d` places seen -/
  | probe (o : G) (S : List (Level × Nat)) (y : Name) (s d : Nat)
  /-- the end's loop, from the round `m - 1` down, now at `k` -/
  | k (o : G) (m k : Nat)
  | out (o : G)

/-- What the end's loop keeps. -/
structure KOK (x : Args) (t : MachineData) (o : G) (m k : Nat) (s : MachineData) : Prop where
  sp : s.regs.rsp.toBitVec = fp t
  r15 : s.regs.r15 = t.regs.r15
  r14 : s.regs.r14 = t.regs.r14
  df : s.df = false
  kept : Kept t s
  rcx : s.regs.rcx.toBitVec.toNat = o.cl.toNat
  rbx : s.regs.rbx.toBitVec.toNat = o.c
  cb : o.c ≤ 600
  rsi : s.regs.rsi.toBitVec.toNat = k
  km : k < m
  m8 : m ≤ 8
  r9 : s.regs.r9.toBitVec = wor o.A m (m - (k + 1))
  r10 : s.regs.r10.toBitVec = wor o.B m (m - (k + 1))
  r11 : s.regs.r11.toBitVec = dif o.A o.B m (m - (k + 1))
  r12 : s.regs.r12.toBitVec = dif o.B o.A m (m - (k + 1))
  tab : TabOK x.st o.T o.g o.P
  eA : EOK x.st o.T o.g o.Nl o.P o.A
  eB : EOK x.st o.T o.g o.N o.P o.B
  cL : COK o.cl.toNat o.Nl
  cN : COK o.c o.N
  loL : ∀ y s, (some y, s) ∈ o.Nl → s < m
  loN : ∀ y s, (some y, s) ∈ o.N → s < m
  wsl : o.ws.length = 1200
  runL : walk [(x.l, 0)] 600 [] [] = some (o.Nl, o.Pl)
  runR : walk [(x.m, 0)] 600 [] o.Pl = some (o.N, o.P)

def base (o : G) : Nat := if o.rt then 1000 else 1001000

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "lvl_flat"
    | .node .. => "lvl_flat__node"
    | .pop .. => "lvl_flat__pop"
    | .probe .. => "lvl_flat__probe"
    | .k .. => "lvl_flat__k"
    | .out _ => "lvl_flat__out"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ Kept t s
    | .node o S a n => fun s => GOK x t o S s ∧ COK o.c o.N ∧ x.st.decodeL s.regs.rdi.toBitVec.toNat = some a ∧ s.regs.rsi.toBitVec.toNat = n ∧ n + o.n ≤ 600 ∧
        Run x o (walk ((a, n) :: S) o.n o.N o.P)
    | .pop o S => fun s => GOK x t o S s ∧ COK o.c o.N ∧ Run x o (walk S o.n o.N o.P)
    | .probe o S y n d => fun s => GOK x t o S s ∧ COK o.c ((some y, n) :: o.N) ∧ x.st.decodeL s.regs.rdi.toBitVec.toNat = some (.param y) ∧ s.regs.rsi.toBitVec.toNat = n ∧ n < 8 ∧
        s.regs.rcx.toBitVec.toNat = place s.regs.rdi.toBitVec.toNat d ∧ d ≤ 64 ∧ Seek o.T o.g s.regs.rdi.toBitVec.toNat d ∧ Run x o (walk ((.param y, n) :: S) o.n o.N o.P)
    | .k o m k => fun s => KOK x t o m k s
    | .out o => fun s => s.regs.rsp.toBitVec = fp t ∧ s.regs.r15 = t.regs.r15 ∧ s.regs.r14 = t.regs.r14 ∧ s.df = false ∧ Kept t s ∧
        s.regs.rax.toBitVec = BitVec.ofNat 64 (flatCode x.l x.m) ∧ o.T.length = 64 ∧ o.A.length = 8 ∧ o.B.length = 8 ∧ o.ws.length = 1200
  mem
    | .entry => fun _ => Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Cells x t.regs.rsp.toBitVec ∗ R)
    | .node o .. => fun _ => Satisfies (Mem x R ra t o (fp t))
    | .pop o .. => fun _ => Satisfies (Mem x R ra t o (fp t))
    | .probe o .. => fun _ => Satisfies (Mem x R ra t o (fp t))
    | .k o .. => fun _ => Satisfies (Mem x R ra t o (fp t))
    | .out o => fun _ => Satisfies (Mem x R ra t o (fp t))
  meas
    | .entry => fun _ => 3000000
    | .node o S .. => fun _ => base o + 100 * (4 * o.n + 2 * S.length + 1)
    | .pop o S => fun _ => base o + 100 * (4 * o.n + 2 * S.length)
    | .probe o S _ _ d => fun _ => base o + 100 * (4 * o.n + 2 * S.length) + 1 + (64 - d)
    | .k _ _ k => fun _ => 100 + k
    | .out _ => fun _ => 1

end ConLecheX86.F2.Prove.Lvl.Flat
