import ConLecheX86.Prove.F1.PaIndResFacts
import ConLecheX86.Prove.F1.PaLps
import X86WP.Mech.Conseq

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
  ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (end_mem)

namespace ConLecheX86.Prove.F1.PaIndRes

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Apply

/-- `pa_ind_res:` (6 instructions). -/
def b_entry : Program := ⸨prog|
pa_ind_res:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %r12
  movq 16(%r12), %rbx
  movq 24(%r12), %rbp⸩

/-- `pa_ind_res__ty:` (32 instructions). -/
def b_ty : Program := ⸨prog|
pa_ind_res__ty:
  testq %rbp, %rbp
  je pa_ind_res__ct0
  movq 104(%rbx), %rax
  orq 88(%rbx), %rax
  orq 96(%rbx), %rax
  shrq $32, %rax
  jne cl_decline
  movq 8(%rbx), %rdi
  movq 16(%rbx), %rsi
  callq pa_rlist
  movq 24(%rbx), %rdi
  movq 32(%rbx), %rsi
  callq pa_rlist
  movq 80(%rbx), %rax
  cmpq 1072(%r14), %rax
  jae cl_reject
  movq 1024(%r14), %rcx
  movl (%rcx,%rax,4), %eax
  testl %eax, %eax
  je cl_reject
  movq %rax, 80(%rbx)
  movq 112(%rbx), %rax
  cmpq 1072(%r14), %rax
  jae cl_reject
  movq 1040(%r14), %rcx
  movl (%rcx,%rax,4), %eax
  testl %eax, %eax
  je cl_reject
  movq %rax, 112(%rbx)
  addq $160, %rbx
  subq $1, %rbp
  jmp pa_ind_res__ty⸩

/-- `pa_ind_res__ct0:` (6 instructions). -/
def b_ct0 : Program := ⸨prog|
pa_ind_res__ct0:
  movq 32(%r12), %rbx
  movq 40(%r12), %rbp
  movq 1072(%r14), %rdx
  movq 1024(%r14), %rsi
  movq 1072(%r14), %r8
  movq 1040(%r14), %r9⸩

/-- `pa_ind_res__ct:` (7 instructions). -/
def b_ct : Program := ⸨prog|
pa_ind_res__ct:
  testq %rbp, %rbp
  je pa_ind_res__rc0
  movq 64(%rbx), %rax
  orq 56(%rbx), %rax
  testb $1, 0(%rbx)
  je pa_ind_res__ctb
  orq 8(%rbx), %rax⸩

/-- `pa_ind_res__ctb:` (11 instructions). -/
def b_ctb : Program := ⸨prog|
pa_ind_res__ctb:
  shrq $32, %rax
  jne cl_decline
  testb $2, 0(%rbx)
  je pa_ind_res__ctn
  movq 16(%rbx), %rax
  cmpq %rdx, %rax
  jae cl_reject
  movl (%rsi,%rax,4), %eax
  testl %eax, %eax
  je cl_reject
  movq %rax, 16(%rbx)⸩

/-- `pa_ind_res__ctn:` (17 instructions). -/
def b_ctn : Program := ⸨prog|
pa_ind_res__ctn:
  movq 48(%rbx), %rax
  cmpq %rdx, %rax
  jae cl_reject
  movl (%rsi,%rax,4), %eax
  testl %eax, %eax
  je cl_reject
  movq %rax, 48(%rbx)
  movq 72(%rbx), %rax
  cmpq %r8, %rax
  jae cl_reject
  movl (%r9,%rax,4), %eax
  testl %eax, %eax
  je cl_reject
  movq %rax, 72(%rbx)
  addq $80, %rbx
  subq $1, %rbp
  jmp pa_ind_res__ct⸩

/-- `pa_ind_res__rc0:` (2 instructions). -/
def b_rc0 : Program := ⸨prog|
pa_ind_res__rc0:
  movq 48(%r12), %rbx
  movq 56(%r12), %rbp⸩

/-- `pa_ind_res__rc:` (31 instructions). -/
def b_rc : Program := ⸨prog|
pa_ind_res__rc:
  testq %rbp, %rbp
  je pa_ind_res__done
  movq 88(%rbx), %rax
  orq 80(%rbx), %rax
  orq 72(%rbx), %rax
  orq 64(%rbx), %rax
  shrq $32, %rax
  jne cl_decline
  movq 8(%rbx), %rdi
  movq 16(%rbx), %rsi
  callq pa_rlist
  movq 1072(%r14), %r10
  movq 1024(%r14), %r11
  movq 1072(%r14), %r8
  movq 1040(%r14), %r9
  movq 56(%rbx), %rax
  cmpq %r10, %rax
  jae cl_reject
  movl (%r11,%rax,4), %eax
  testl %eax, %eax
  je cl_reject
  movq %rax, 56(%rbx)
  movq 112(%rbx), %rax
  cmpq %r8, %rax
  jae cl_reject
  movl (%r9,%rax,4), %eax
  testl %eax, %eax
  je cl_reject
  movq %rax, 112(%rbx)
  movq 96(%rbx), %rdx
  movq 104(%rbx), %rsi⸩

/-- `pa_ind_res__ru:` (22 instructions). -/
def b_ru : Program := ⸨prog|
pa_ind_res__ru:
  testq %rsi, %rsi
  je pa_ind_res__rcn
  movq 16(%rdx), %rax
  shrq $32, %rax
  jne cl_decline
  movq 8(%rdx), %rax
  cmpq %r10, %rax
  jae cl_reject
  movl (%r11,%rax,4), %eax
  testl %eax, %eax
  je cl_reject
  movq %rax, 8(%rdx)
  movq 24(%rdx), %rax
  cmpq %r8, %rax
  jae cl_reject
  movl (%r9,%rax,4), %eax
  testl %eax, %eax
  je cl_reject
  movq %rax, 24(%rdx)
  addq $32, %rdx
  subq $1, %rsi
  jmp pa_ind_res__ru⸩

/-- `pa_ind_res__rcn:` (3 instructions). -/
def b_rcn : Program := ⸨prog|
pa_ind_res__rcn:
  addq $120, %rbx
  subq $1, %rbp
  jmp pa_ind_res__rc⸩

/-- `pa_ind_res__done:` (4 instructions). -/
def b_done : Program := ⸨prog|
pa_ind_res__done:
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b_entry ++ b_ty ++ b_ct0 ++ b_ct ++ b_ctb ++ b_ctn ++ b_rc0 ++ b_rc ++ b_ru ++ b_rcn ++ b_done

/-- What the caller gives: LREC's words 2..7 the three block groups with their counts, the records raw in INDBUF,
LISTBUF and RULEBUF in the layout an in-place resolution needs, the maps as the parse state, the sizes. -/
def ArgsOK (x : Args) : Prop :=
  x.LR.length = 12 ∧ x.LR.getD 2 0#64 = x.ib + BitVec.ofNat 64 (8 * x.o) ∧
  x.LR.getD 3 0#64 = BitVec.ofNat 64 x.tys.length ∧ x.LR.getD 4 0#64 = x.ib + BitVec.ofNat 64 (8 * x.oc) ∧
  x.LR.getD 5 0#64 = BitVec.ofNat 64 x.cts.length ∧ x.LR.getD 6 0#64 = x.ib + BitVec.ofNat 64 (8 * x.or) ∧
  x.LR.getD 7 0#64 = BitVec.ofNat 64 x.rcs.length ∧
  TysAt rawR rawR x.lb x.LW x.IW x.o x.tys ∧ CtsAt rawR rawR x.lb x.LW x.IW x.oc x.cts ∧
  RcsAt rawR rawR x.lb x.LW x.IW x.or x.rcs ∧ RcsRules rawR rawR x.rb x.RW x.IW x.or x.rcs ∧ Layout x ∧
  Look x.p.names x.ren.names.word x.m.nm.cells x.m.cap ∧ Look x.p.exprs x.ren.exprs.word x.m.ex.cells x.m.cap ∧ x.m.cap ≤ 2 ^ 32 ∧
  8 * x.IW.length < 2 ^ 64 ∧ x.LW.length < 2 ^ 32 ∧ 8 * x.RW.length < 2 ^ 64

def ResOK (x : Args) : Prop :=
  TysAt (namesR x.p) (exprsR x.p) x.lb (LWs x x.tys.length x.rcs.length)
      (IWs x x.tys.length x.cts.length x.rcs.length) x.o (mT x) ∧
    CtsAt (namesR x.p) (exprsR x.p) x.lb (LWs x x.tys.length x.rcs.length)
      (IWs x x.tys.length x.cts.length x.rcs.length) x.oc (mC x) ∧
    RcsAt (namesR x.p) (exprsR x.p) x.lb (LWs x x.tys.length x.rcs.length)
      (IWs x x.tys.length x.cts.length x.rcs.length) x.or (mR x) ∧
    RcsRules (namesR x.p) (exprsR x.p) x.rb (RWs x x.rcs.length 0)
      (IWs x x.tys.length x.cts.length x.rcs.length) x.or (mR x) ∧
    CountsOK (mT x) (mC x) (mR x)

/-- The memory of the call: the id maps, LREC, INDBUF, LISTBUF, RULEBUF with the given words. -/
def Cells (x : Args) (S lr : BitVec 64) (IW LW RW : List (BitVec 64)) : SepProp :=
  IdCells S x.m ∗ (lr ↦₆₄* x.LR) ∗ (x.ib ↦₆₄* IW) ∗ (x.lb ↦₆₄* LW) ∗ (x.rb ↦₆₄* RW)

/-! ## A window of a word list -/

/-- A word list with the window of `n` words from `a` cut out. -/
def holes (b : BitVec 64) (L : List (BitVec 64)) (a n : Nat) : SepProp :=
  (b ↦₆₄* L.take a) ∗ ((b + BitVec.ofNat 64 (8 * (a + n))) ↦₆₄* L.drop (a + n))

theorem add8 (b : BitVec 64) (a n : Nat) :
    b + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 (8 * n) = b + BitVec.ofNat 64 (8 * (a + n)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem win_split (b : BitVec 64) (L : List (BitVec 64)) (a n : Nat) (h : a + n ≤ L.length) :
    (b ↦₆₄* L) = ((b + BitVec.ofNat 64 (8 * a)) ↦₆₄* (L.drop a).take n) ∗ holes b L a n := by
  rw [PaLps.words_split3 b L a n (by omega), WordList.ofNat_mul8, List.length_take, List.length_drop,
    Nat.min_eq_left (by omega), add8, holes, SepProp.sepConj_left_comm]

theorem win_join (b : BitVec 64) (L W : List (BitVec 64)) (a n : Nat) (h : a + n ≤ L.length)
    (hW : W.length = n) :
    ((b + BitVec.ofNat 64 (8 * a)) ↦₆₄* W) ∗ holes b L a n = (b ↦₆₄* (L.take a ++ W ++ L.drop (a + n))) := by
  rw [← PaLps.words_join3 b (L.take a) W (L.drop (a + n)) a (by simp; omega), WordList.ofNat_mul8, hW, add8,
    holes, SepProp.sepConj_left_comm]

/-- `pa_rlist` on a window of a larger word list (the window's pointer and count as arguments). -/
structure WArgs where
  m : IdImg
  b : BitVec 64
  L : List (BitVec 64)
  a : Nat
  n : Nat
  names : Array Handle

def WArgs.ids (y : WArgs) : List (BitVec 64) := (y.L.drop y.a).take y.n
def WArgs.rl (y : WArgs) : PaRlist.Args := ⟨y.m, y.ids, y.names⟩
def WArgs.out (y : WArgs) : List (BitVec 64) := y.L.take y.a ++ PaRlist.rlOut y.rl ++ y.L.drop (y.a + y.n)

variable [XHost]

/-- `pa_rlist`'s contract read on a window of the list `L` at `b`. -/
def rlW : Contract WArgs where
  pre y t := IdCells t.regs.r14.toBitVec y.m ∗ (y.b ↦₆₄* y.L)
  args y t := t.regs.rdi.toBitVec = y.b + BitVec.ofNat 64 (8 * y.a) ∧ t.regs.rsi.toBitVec.toNat = y.n ∧
    y.a + y.n ≤ y.L.length ∧ y.m.cap ≤ y.m.nm.cells.length ∧ y.m.cap ≤ 2 ^ 32 ∧ y.n < 2 ^ 32
  post y t _ := ⌜∀ i, i < y.n → Bnd y.m.nm.cells y.m.cap (y.L.getD (y.a + i) 0#64).toNat⌝ ∗
    IdCells t.regs.r14.toBitVec y.m ∗ (y.b ↦₆₄* y.out)
  ends _ t a s := GiveUpAt t a s
  acc y t := WrOK t.regs.r14.toBitVec 4096 ∧ RdOK y.m.nm.base (4 * y.m.cap) ∧
    WrOK (y.b + BitVec.ofNat 64 (8 * y.a)) (8 * y.n)

/-- `pa_rlist` meets the window contract (`Contract.Meets.refine`, the rest of the list in the frame). -/
theorem rlW_meets (hrl : PaRlist.rlC.Meets 0 (Kraken.Labels.label! "pa_rlist")) :
    rlW.Meets 0 (Kraken.Labels.label! "pa_rlist") := by
  refine Contract.Meets.refine hrl ?_
  intro y t m R ⟨hdi, hsi, hl, hmap, hcap, hn⟩ ⟨hS, hNM, hW⟩ _
  have hlen : y.ids.length = y.n := by simp only [WArgs.ids, List.length_take, List.length_drop]; omega
  refine ⟨y.rl, holes y.b y.L y.a y.n, ?_, ⟨?_, hmap, hcap, ?_⟩, ⟨hS, hNM, ?_⟩, ?_, fun _ _ => trivial,
    fun _ _ h => h⟩
  · show IdCells t.regs.r14.toBitVec y.m ∗ (y.b ↦₆₄* y.L) ⊢
      (IdCells t.regs.r14.toBitVec y.m ∗ (t.regs.rdi.toBitVec ↦₆₄* y.ids)) ∗ holes y.b y.L y.a y.n
    rw [win_split y.b y.L y.a y.n hl, hdi, SepProp.sepConj_assoc]
    exact SepProp.entails_refl _
  · show t.regs.rsi.toBitVec.toNat = y.ids.length
    rw [hsi, hlen]
  · show y.ids.length < 2 ^ 32
    rw [hlen]; exact hn
  · show WrOK t.regs.rdi.toBitVec (8 * y.ids.length)
    rw [hdi, hlen]; exact hW
  · intro s
    show (⌜∀ i (hi : i < y.ids.length), Bnd y.m.nm.cells y.m.cap (y.ids[i]).toNat⌝ ∗
        IdCells t.regs.r14.toBitVec y.m ∗ (t.regs.rdi.toBitVec ↦₆₄* PaRlist.rlOut y.rl)) ∗
        holes y.b y.L y.a y.n ⊢
      ⌜∀ i, i < y.n → Bnd y.m.nm.cells y.m.cap (y.L.getD (y.a + i) 0#64).toNat⌝ ∗
        IdCells t.regs.r14.toBitVec y.m ∗ (y.b ↦₆₄* y.out)
    rw [SepProp.sepConj_assoc]
    apply SepProp.pure_elim
    intro hφ
    refine Entails.pure_right (fun i hi => ?_) ?_
    · have h1 := hφ i (by rw [hlen]; exact hi)
      have e : y.ids[i]'(by rw [hlen]; exact hi) = y.L.getD (y.a + i) 0#64 := by
        simp only [WArgs.ids, List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show y.a + i < y.L.length by omega), Option.getD_some]
      rw [← e]; exact h1
    · rw [SepProp.sepConj_assoc, hdi, win_join y.b y.L _ y.a y.n hl (by rw [PaRlist.rlOut_length]; exact hlen)]
      exact SepProp.entails_refl _

/-- The access facts: the state block, the two maps read, LREC read, the three areas written. -/
def AccOK (x : Args) (S lr : BitVec 64) : Prop :=
  WrOK S 4096 ∧ RdOK x.m.nm.base (4 * x.m.cap) ∧ RdOK x.m.ex.base (4 * x.m.cap) ∧ RdOK lr 96 ∧
    WrOK x.ib (8 * x.IW.length) ∧ WrOK x.lb (8 * x.LW.length) ∧ WrOK x.rb (8 * x.RW.length)

/-- **The contract of `pa_ind_res`.** -/
noncomputable def iresC : Contract Args where
  pre x t := Cells x t.regs.r14.toBitVec t.regs.rdi.toBitVec x.IW x.LW x.RW
  args x _ := ArgsOK x
  post x t _ := ⌜ResOK x⌝ ∗ Cells x t.regs.r14.toBitVec t.regs.rdi.toBitVec
    (IWs x x.tys.length x.cts.length x.rcs.length) (LWs x x.tys.length x.rcs.length) (RWs x x.rcs.length 0)
  ends _ t a s := GiveUpAt t a s
  acc x t := AccOK x t.regs.r14.toBitVec t.regs.rdi.toBitVec

end ConLecheX86.Prove.F1.PaIndRes
