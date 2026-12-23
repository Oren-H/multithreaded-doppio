import ConLecheX86.Prove.F1.Rn.LineFacts
import ConLecheX86.Prove.F1.ValBase
import X86WP.Heap.Store
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Frontend ConLecheX86.Model.Renum ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1.PgView ConLecheX86.Prove.F1.PgLine ConLecheX86.Prove.F1.Apply
open ConLecheX86.Prove.F1 (end_mem)

namespace ConLecheX86.Prove.F1.Rn.RnLine

/-- `rn_line:` the head: the kind code decides which words hold used numbers. -/
def b0 : Program := ⸨prog|
rn_line:
  pushq %rbx
  movq %rdi, %rbx
  movq 0(%rbx), %rax
  cmpq $22, %rax
  je rn_line__ind
  leaq 16(%rbx), %rdi
  movl $2, %esi
  movl $3, %edx
  cmpq $10, %rax
  je rn_line__last
  movl $2, %edx
  cmpq $4, %rax
  je rn_line__last
  cmpq $5, %rax
  je rn_line__last
  movl $1, %esi
  cmpq $3, %rax
  je rn_line__last
  cmpq $8, %rax
  je rn_line__last
  movl $1, %edx
  cmpq $1, %rax
  je rn_line__last
  cmpq $2, %rax
  je rn_line__last
  cmpq $6, %rax
  je rn_line__last
  cmpq $7, %rax
  je rn_line__bind
  cmpq $15, %rax
  je rn_line__bind
  cmpq $16, %rax
  je rn_line__bind
  cmpq $24, %rax
  je rn_line__bind
  leaq 32(%rbx), %rdi
  movl $2, %esi
  movl $3, %edx
  cmpq $11, %rax
  je rn_line__last
  cmpq $12, %rax
  je rn_line__last
  leaq 24(%rbx), %rdi
  movl $3, %esi
  cmpq $13, %rax
  je rn_line__last⸩

/-- `rn_line__two:` a name and what follows it. -/
def b1 : Program := ⸨prog|
rn_line__two:
  leaq 16(%rbx), %rdi
  movl $1, %esi
  movl $1, %edx
  call rn_ids
  movq 0(%rbx), %rax
  leaq 32(%rbx), %rdi
  movl $1, %esi
  movl $3, %edx
  cmpq $14, %rax
  je rn_line__last
  movq 24(%rbx), %rdi
  movq 32(%rbx), %rsi
  movl $2, %edx
  cmpq $9, %rax
  je rn_line__last
  movl $1, %edx
  call rn_ids
  movq 0(%rbx), %rax
  leaq 40(%rbx), %rdi
  movl $1, %esi
  movl $3, %edx
  cmpq $17, %rax
  je rn_line__last
  cmpq $21, %rax
  je rn_line__last
  movl $2, %esi⸩

/-- `rn_line__last:` the last (or only) group of used numbers. -/
def b2 : Program := ⸨prog|
rn_line__last:
  call rn_ids⸩

/-- `rn_line__bind:` the kind of the line's own number. -/
def b3 : Program := ⸨prog|
rn_line__bind:
  movq 0(%rbx), %rax
  movl $1, %ecx
  cmpq $3, %rax
  jb rn_line__new
  movl $2, %ecx
  cmpq $7, %rax
  jb rn_line__new
  movl $3, %ecx
  cmpq $17, %rax
  jb rn_line__new
  cmpq $24, %rax
  jne rn_line__ret⸩

/-- `rn_line__new:` the line's own number: free, bound to the next dense number. -/
def b4 : Program := ⸨prog|
rn_line__new:
  movq 8(%rbx), %rax
  cmpq $1048576, %rax
  jae cl_decline
  movq 1040(%r14,%rcx,8), %rsi
  cmpq $1048576, %rsi
  ja cl_decline
  leaq -1(%rcx), %rdx
  shlq $22, %rdx
  leaq 54525952(%r14,%rdx), %rdx
  cmpl $0, (%rdx,%rax,4)
  jne cl_reject
  movq %rsi, 8(%rbx)
  addq $1, %rsi
  movl %esi, (%rdx,%rax,4)
  jmp rn_line__ret⸩

/-- `rn_line__ind:` an inductive record. -/
def b5 : Program := ⸨prog|
rn_line__ind:
  movq %rbx, %rdi
  call rn_ind⸩

/-- `rn_line__ret:` the return. -/
def b6 : Program := ⸨prog|
rn_line__ret:
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6

variable [XHost]

/-- The cuts: the entry, the line's own number, the return. -/
inductive Cut
  | entry
  | two
  | last (wi1 : LImg) (inList : Bool) (a n k : Nat)
  | bind (wi1 : LImg)
  | ret (wi1 : LImg) (T1 : TabImg)

/-- What the registers keep from the call's entry to every later cut. -/
def Regs (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64 ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧
    s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    s.regs.rbx.toBitVec = t.regs.r14.toBitVec + 1280#64

/-- The memory at every later cut: the return cell, the saved `rbx`, the callees' room, the contract's cells. -/
def Mem (dc : Nat) (x : RnArgs) (R : SepProp) (ra : Int64) (t : MachineData) (wi1 : LImg) (T1 : TabImg)
    (r : BitVec 64) : SepProp :=
  ((r + 8#64) ↦₆₄ ra.toBitVec) ∗ (r ↦₆₄ t.regs.rbx.toBitVec) ∗ memRegion (r - 8#64) 8 ∗
    memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc ∗
    ((RecCells t.regs.r14.toBitVec wi1 ∗ IdCells t.regs.r14.toBitVec x.ids ∗ TabCells t.regs.r14.toBitVec T1) ∗ R)

def Used (x : RnArgs) (wi1 : LImg) : Prop :=
  PlAt x.base x.L wi1 wi1.lr (renPl x.m x.pl) ∧ (x.idx.isSome → wn wi1.lr 1 = idxVal x.idx) ∧ Reworded x.wi wi1

/-- What holds at every cut before the return: the registers, the call's facts, the stack. -/
def Call (dc : Nat) (x : RnArgs) (t s : MachineData) : Prop :=
  Regs t s ∧ lineC.args x t ∧ lineC.acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ StackAt (dc + 16) t.regs.rsp.toBitVec ∧ dc + 16 < 2 ^ 64

def cuts (dc : Nat) (x : RnArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "rn_line"
    | .two => "rn_line__two"
    | .last .. => "rn_line__last"
    | .bind .. => "rn_line__bind"
    | .ret .. => "rn_line__ret"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ lineC.args x t ∧ lineC.acc x t ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ StackAt (dc + 16) s.regs.rsp.toBitVec ∧ dc + 16 < 2 ^ 64
    | .two => fun s => Call dc x t s ∧ (plCode x.pl = 9 ∨ plCode x.pl = 14 ∨ (17 ≤ plCode x.pl ∧ plCode x.pl ≤ 21))
    | .last wi1 inList a n k => fun s => Call dc x t s ∧
        s.regs.rdi.toBitVec = segBase t.regs.r14.toBitVec wi1 inList + BitVec.ofNat 64 (8 * a) ∧
        s.regs.rsi.toBitVec = BitVec.ofNat 64 n ∧ s.regs.rdx.toBitVec = BitVec.ofNat 64 k ∧ 1 ≤ k ∧ k ≤ 3 ∧ n < 2 ^ 61 ∧
        a + n ≤ (segWords wi1 inList).length ∧ Reworded x.wi wi1 ∧ plCode x.pl ≠ 22 ∧
        PlAt x.base x.L (segImg x.T wi1 inList a n k) (segImg x.T wi1 inList a n k).lr (renPl x.m x.pl) ∧
        (x.idx.isSome → wn (segImg x.T wi1 inList a n k).lr 1 = idxVal x.idx)
    | .bind wi1 => fun s => Call dc x t s ∧ plCode x.pl ≠ 22 ∧ Used x wi1
    | .ret wi1 T1 => fun s => Regs t s ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ StackAt (dc + 16) t.regs.rsp.toBitVec ∧ dc + 16 < 2 ^ 64 ∧
        RecAt x.base x.L wi1 (renPl x.m x.pl) (renIdx x.m x.idx) ∧ FreeIdx x.m x.idx ∧ TabsOK (after x.m x.idx) T1 ∧
        Reworded x.wi wi1
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dc + 16)) (dc + 16) ∗ (lineC.pre x t.noMem ∗ R))
    | .two => fun s => SepProp.Satisfies (Mem dc x R ra t x.wi x.T s.regs.rsp.toBitVec)
    | .last wi1 .. => fun s => SepProp.Satisfies (Mem dc x R ra t wi1 x.T s.regs.rsp.toBitVec)
    | .bind wi1 => fun s => SepProp.Satisfies (Mem dc x R ra t wi1 x.T s.regs.rsp.toBitVec)
    | .ret wi1 T1 => fun s => SepProp.Satisfies (Mem dc x R ra t wi1 T1 s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 5
    | .two => fun _ => 4
    | .last .. => fun _ => 3
    | .bind _ => fun _ => 2
    | .ret .. => fun _ => 1

/-- The callee's stack at a call made 16 bytes below the entry's stack pointer. -/
theorem stk16 {d : Nat} {r : BitVec 64} (h : StackAt (d + 16) r) : StackAt d (r - 16#64) := by
  have e : r - 16#64 - BitVec.ofNat 64 d = r - BitVec.ofNat 64 (d + 16) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 d = D; bv_omega
  refine ⟨h.1.within ?_, h.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> omega

omit [XHost] in
theorem al16 {a b : BitVec 64} (h : a = b - 8#64) (hb : b.toNat % 16 = 8) : a.toNat % 16 = 0 := by
  subst h; bv_omega

theorem callFacts {dc : Nat} {x : RnArgs} {t s : MachineData} (h : Call dc x t s) :
    s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
      s.df = false ∧ Kept t s ∧ s.regs.rbx.toBitVec = t.regs.r14.toBitVec + 1280#64 := by
  obtain ⟨⟨h1, -, -, -, h5, h6, h7, h8, h9⟩, -⟩ := h
  exact ⟨h1, h5, h6, h7, h8, h9⟩

set_option maxHeartbeats 1000000 in
/-- Region `last`: one call of `rn_ids`. -/
theorem r_last {k0 : Nat} (hk : XInfixAt code k0) (dc : Nat) (hseg : segC.Meets dc (Kraken.Labels.label! "rn_ids"))
    (x : RnArgs) (R : SepProp) (ra : Int64) (t : MachineData) (wi1 : LImg) (inList : Bool) (a n k : Nat) :
    (cuts dc x R ra t).Region (lineC.Outcome (dc + 16) x R ra t) (.last wi1 inList a n k) := by
  xenter hk
  obtain ⟨hcall, hdi, hsi, hdx, hk1, hk3, hn61, hle, hrw, hne22, hpl, hidx⟩ := hpre
  obtain ⟨hsp, h14, h15, hdf, hkept, hbx⟩ := callFacts hcall
  obtain ⟨hregs, hargs, hacc, hal, hstk, hdc⟩ := hcall
  have hargs0 := hargs
  obtain ⟨hdi0, hrec, hne23, hT, hcnt⟩ := hargs0
  have hacc0 := hacc
  obtain ⟨⟨hS, hLA, hIA, hRA⟩, hTn, hTl, hTe⟩ := hacc0
  have hTlen : (tabOf x.T k).length = tabLen := (hT.of k).len
  have heq := hrw.eq
  have hbase : segBase t.regs.r14.toBitVec wi1 inList = segBase t.regs.r14.toBitVec x.wi inList := by rw [heq]; cases inList <;> rfl
  have hwlen : (segWords wi1 inList).length = (segWords x.wi inList).length := by
    cases inList
    · exact hrw.lr
    · exact hrw.LA
  have hWacc : WrOK (segBase t.regs.r14.toBitVec wi1 inList + BitVec.ofNat 64 (8 * a)) (8 * n) := by
    rw [hbase]
    cases inList
    · have hl : (segWords x.wi false).length = 12 := hrec.len
      exact (hS.sub 1280 96 (by omega)).sub (8 * a) (8 * n) (by omega)
    · exact hLA.sub (8 * a) (8 * n) (by rw [hwlen] at hle; exact (by simp only [segWords, ite_true] at hle; omega))
  have e16 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 16#64 := by rw [hsp]; bv_omega
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := al16 hsp hal
  have hstk1 : StackAt dc (s.regs.rsp.toBitVec - 8#64) := by rw [e16]; exact stk16 hstk
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hstk1.ret_below
  simp only [Mem]
  rw [recCells_pick _ _ inList, tabCells_pick _ _ hk1 hk3, ← h14]
  xrun hk
  xcallHe hseg with (⟨k, tabOf x.T k, segBase s.regs.r14.toBitVec wi1 inList, segWords wi1 inList, a, n⟩ : SegArgs)
    (frame := F)
  case hd => omega
  case hmem =>
    simp only [segC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal0
  case hdf => exact hdf
  case hargs =>
    refine ⟨by rw [h14] ; exact hdi, ?_, hdx, hk1, hk3, hTlen, hle, hn61⟩
    show s.regs.rsi.toBitVec.toNat = n
    rw [hsi, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  case hacc =>
    show RdOK (tabAt s.regs.r14.toBitVec k) (4 * tabLen) ∧
      WrOK (segBase s.regs.r14.toBitVec wi1 inList + BitVec.ofNat 64 (8 * a)) (8 * n)
    rw [h14]
    exact ⟨RdOK.of_wr (tabAcc_of ⟨hTn, hTl, hTe⟩ hk1 hk3), hWacc⟩
  case hstk => exact hstk1
  case hend => intro _ _ _ hends _; exact False.elim hends
  case hret =>
    intro s' _
    simp only [segC, afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xrun hk
    xcut (.bind (segImg x.T wi1 inList a n k))
    · refine ⟨⟨?_, hargs, hacc, hal, hstk, hdc⟩, hne22, hpl, hidx, segImg_reworded hrw hle⟩
      obtain ⟨-, rbp, r12, r13, -, -, -, -, -⟩ := hregs
      exact ⟨hsp, rbp, r12, r13, h14, h15, rfl, hkept, hbx⟩
    · simp only [Mem]
      rw [recCells_seg _ _ _ inList, tabCells_pick _ _ hk1 hk3, ← h14]
      xsep hm

omit [XHost] in
/-- The class of a kind code, read back. -/
theorem cls_cases (c : Nat) :
    (clsOf c = 1 → c < 3) ∧ (clsOf c = 2 → 3 ≤ c ∧ c < 7) ∧ (clsOf c = 3 → (7 ≤ c ∧ c < 17) ∨ c = 24) ∧
      (clsOf c = 0 → 17 ≤ c ∧ c ≠ 24) := by
  unfold clsOf
  by_cases h1 : c < 3
  · rw [ite_eq_left h1]; omega
  · rw [ite_eq_right h1]
    by_cases h2 : c < 7
    · rw [ite_eq_left h2]; omega
    · rw [ite_eq_right h2]
      by_cases h3 : c < 17
      · rw [ite_eq_left h3]; omega
      · rw [ite_eq_right h3]
        by_cases h4 : c = 24
        · rw [ite_eq_left h4]; omega
        · rw [ite_eq_right h4]; omega

end ConLecheX86.Prove.F1.Rn.RnLine
