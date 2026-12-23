import ConLecheX86.Prove.F1.Rn.RnIndFacts
import X86WP.Mech.CallRoom
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Frontend ConLecheX86.Model.Renum ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1.PgView ConLecheX86.Prove.F1.PgLine ConLecheX86.Prove.F1.Apply

namespace ConLecheX86.Prove.F1.Rn.RnInd

/-! ## The code -/

/-- `rn_ind:` (8 instructions). -/
def b0 : Program := ⸨prog|
rn_ind:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, %r12
  movq 16(%r12), %rbx
  movq 24(%r12), %rbp⸩

/-- `rn_ind__ty:` (25 instructions). -/
def b1 : Program := ⸨prog|
rn_ind__ty:
  testq %rbp, %rbp
  je rn_ind__ct0
  movq 8(%rbx), %rdi
  movq 16(%rbx), %rsi
  movl $1, %edx
  callq rn_ids
  movq 24(%rbx), %rdi
  movq 32(%rbx), %rsi
  movl $1, %edx
  callq rn_ids
  movq 64(%rbx), %rdi
  movq 72(%rbx), %rsi
  movl $1, %edx
  callq rn_ids
  leaq 80(%rbx), %rdi
  movl $1, %esi
  movl $1, %edx
  callq rn_ids
  leaq 112(%rbx), %rdi
  movl $1, %esi
  movl $3, %edx
  callq rn_ids
  addq $160, %rbx
  subq $1, %rbp
  jmp rn_ind__ty⸩

/-- `rn_ind__ct0:` (2 instructions). -/
def b2 : Program := ⸨prog|
rn_ind__ct0:
  movq 32(%r12), %rbx
  movq 40(%r12), %rbp⸩

/-- `rn_ind__ct:` (8 instructions). -/
def b3 : Program := ⸨prog|
rn_ind__ct:
  testq %rbp, %rbp
  je rn_ind__rc0
  testb $2, 0(%rbx)
  je rn_ind__ctl
  leaq 16(%rbx), %rdi
  movl $1, %esi
  movl $1, %edx
  callq rn_ids⸩

/-- `rn_ind__ctl:` (15 instructions). -/
def b4 : Program := ⸨prog|
rn_ind__ctl:
  movq 32(%rbx), %rdi
  movq 40(%rbx), %rsi
  movl $1, %edx
  callq rn_ids
  leaq 48(%rbx), %rdi
  movl $1, %esi
  movl $1, %edx
  callq rn_ids
  leaq 72(%rbx), %rdi
  movl $1, %esi
  movl $3, %edx
  callq rn_ids
  addq $80, %rbx
  subq $1, %rbp
  jmp rn_ind__ct⸩

/-- `rn_ind__rc0:` (2 instructions). -/
def b5 : Program := ⸨prog|
rn_ind__rc0:
  movq 48(%r12), %rbx
  movq 56(%r12), %rbp⸩

/-- `rn_ind__rc:` (20 instructions). -/
def b6 : Program := ⸨prog|
rn_ind__rc:
  testq %rbp, %rbp
  je rn_ind__done
  movq 8(%rbx), %rdi
  movq 16(%rbx), %rsi
  movl $1, %edx
  callq rn_ids
  movq 40(%rbx), %rdi
  movq 48(%rbx), %rsi
  movl $1, %edx
  callq rn_ids
  leaq 56(%rbx), %rdi
  movl $1, %esi
  movl $1, %edx
  callq rn_ids
  leaq 112(%rbx), %rdi
  movl $1, %esi
  movl $3, %edx
  callq rn_ids
  movq 96(%rbx), %r12
  movq 104(%rbx), %r13⸩

/-- `rn_ind__ru:` (13 instructions). -/
def b7 : Program := ⸨prog|
rn_ind__ru:
  testq %r13, %r13
  je rn_ind__rcn
  leaq 8(%r12), %rdi
  movl $1, %esi
  movl $1, %edx
  callq rn_ids
  leaq 24(%r12), %rdi
  movl $1, %esi
  movl $3, %edx
  callq rn_ids
  addq $32, %r12
  subq $1, %r13
  jmp rn_ind__ru⸩

/-- `rn_ind__rcn:` (3 instructions). -/
def b8 : Program := ⸨prog|
rn_ind__rcn:
  addq $120, %rbx
  subq $1, %rbp
  jmp rn_ind__rc⸩

/-- `rn_ind__done:` (6 instructions). -/
def b9 : Program := ⸨prog|
rn_ind__done:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9

/-! ## The buffers in memory, one block of INDBUF open -/

/-- The three buffers with the words `V`. -/
def BufC (x : Cx) (V : Arr) : SepProp := (x.lb ↦₆₄* V.L) ∗ (x.ib ↦₆₄* V.I) ∗ (x.rb ↦₆₄* V.R)

/-- INDBUF without the `n` words from word `p` on. -/
def rest (b : BitVec 64) (W : List (BitVec 64)) (p n : Nat) : SepProp :=
  (b ↦₆₄* W.take p) ∗ ((b + BitVec.ofNat 64 (8 * p) + BitVec.ofNat 64 (8 * n)) ↦₆₄* W.drop (p + n))

/-- The three buffers with the `n` words of INDBUF from word `p` on as an array of their own. -/
def BufO (x : Cx) (V : Arr) (p n : Nat) : SepProp :=
  ((x.ib + BitVec.ofNat 64 (8 * p)) ↦₆₄* (V.I.drop p).take n) ∗ rest x.ib V.I p n ∗ (x.lb ↦₆₄* V.L) ∗ (x.rb ↦₆₄* V.R)

theorem bufO_eq (x : Cx) (V : Arr) {p n : Nat} (h : p + n ≤ V.I.length) : BufC x V = BufO x V p n := by
  have e : (x.ib ↦₆₄* V.I) = ((x.ib + BitVec.ofNat 64 (8 * p)) ↦₆₄* (V.I.drop p).take n) ∗ rest x.ib V.I p n := by
    have hW : V.I = V.I.take p ++ ((V.I.drop p).take n ++ V.I.drop (p + n)) := by
      rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
    conv => lhs; rw [hW]
    rw [ConLecheX86.WordArrays.pointsToWords64_append, ConLecheX86.WordArrays.pointsToWords64_append, List.length_take,
      Nat.min_eq_left (by omega), List.length_take, List.length_drop, Nat.min_eq_left (by omega), rest,
      SepProp.sepConj_left_comm]
  rw [BufC, BufO, e, SepProp.sepConj_left_comm, SepProp.sepConj_assoc]

theorem blk_getD {W : List (BitVec 64)} {p n f : Nat} (hf : f < n) :
    ((W.drop p).take n).getD f 0#64 = W.getD (p + f) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hf, ite_true, List.getElem?_drop]

/-- The address of a buffer. -/
def Cx.base (x : Cx) : Ar → BitVec 64
  | .L => x.lb
  | .I => x.ib
  | .R => x.rb

/-- The two other buffers. -/
def oth (x : Cx) (a : Ar) (V : Arr) : SepProp :=
  match a with
  | .L => (x.ib ↦₆₄* V.I) ∗ (x.rb ↦₆₄* V.R)
  | .I => (x.lb ↦₆₄* V.L) ∗ (x.rb ↦₆₄* V.R)
  | .R => (x.lb ↦₆₄* V.L) ∗ (x.ib ↦₆₄* V.I)

theorem bufC_ar (x : Cx) (a : Ar) (V : Arr) : BufC x V = ((x.base a ↦₆₄* V.get a) ∗ oth x a V) := by
  cases a
  · rfl
  · show _ = (x.ib ↦₆₄* V.I) ∗ ((x.lb ↦₆₄* V.L) ∗ (x.rb ↦₆₄* V.R))
    rw [BufC, SepProp.sepConj_left_comm]
  · show _ = (x.rb ↦₆₄* V.R) ∗ ((x.lb ↦₆₄* V.L) ∗ (x.ib ↦₆₄* V.I))
    rw [BufC, SepProp.sepConj_comm (x.ib ↦₆₄* V.I), SepProp.sepConj_left_comm]

theorem oth_put (x : Cx) (a : Ar) (V : Arr) (W : List (BitVec 64)) : oth x a (V.put a W) = oth x a V := by
  cases a <;> rfl

/-- The two other tables. -/
def othT (S : BitVec 64) (T : TabImg) (k : Nat) : SepProp :=
  if k = 1 then ConLecheX86.Prove.Store.pointsToWords32 (tabAt S 2) T.levels ∗
      ConLecheX86.Prove.Store.pointsToWords32 (tabAt S 3) T.exprs
  else ConLecheX86.Prove.Store.pointsToWords32 (tabAt S 1) T.names ∗
      ConLecheX86.Prove.Store.pointsToWords32 (tabAt S 2) T.levels

theorem tabs_k (S : BitVec 64) (T : TabImg) (x : Cx) (h1 : x.Tn = T.names) (h3 : x.Te = T.exprs) (s : Slot) :
    TabCells S T = (ConLecheX86.Prove.Store.pointsToWords32 (tabAt S s.kd) (x.tb s.kd) ∗ othT S T s.kd) := by
  have hk : s.kd = 1 ∨ s.kd = 3 := by
    cases s with
    | l _ => exact Or.inl rfl
    | ci _ => exact Or.inl rfl
    | ty _ e => cases e <;> simp [Slot.kd]
    | ct _ e => cases e <;> simp [Slot.kd]
    | rc _ e => cases e <;> simp [Slot.kd]
    | ru _ _ e => cases e <;> simp [Slot.kd]
  rcases hk with hk | hk <;> rw [hk]
  · show _ = ConLecheX86.Prove.Store.pointsToWords32 (tabAt S 1) x.Tn ∗ _
    rw [h1]; rfl
  · show _ = ConLecheX86.Prove.Store.pointsToWords32 (tabAt S 3) x.Te ∗
      (ConLecheX86.Prove.Store.pointsToWords32 (tabAt S 1) T.names ∗
        ConLecheX86.Prove.Store.pointsToWords32 (tabAt S 2) T.levels)
    rw [h3, TabCells, SepProp.sepConj_comm (ConLecheX86.Prove.Store.pointsToWords32 (tabAt S 2) T.levels),
      SepProp.sepConj_left_comm]

theorem kd_cases (s : Slot) : s.kd = 1 ∨ s.kd = 3 := by
  cases s with
  | l _ => exact Or.inl rfl
  | ci _ => exact Or.inl rfl
  | ty _ e => cases e <;> simp [Slot.kd]
  | ct _ e => cases e <;> simp [Slot.kd]
  | rc _ e => cases e <;> simp [Slot.kd]
  | ru _ _ e => cases e <;> simp [Slot.kd]

variable [XHost]

/-- The buffers and the tables may be accessed. -/
structure Acc (x : Cx) (S : BitVec 64) : Prop where
  buf : ∀ a, WrOK (x.base a) (8 * (x.W.get a).length)
  tabs : TabAcc S

/-- The facts of a call that no step changes. -/
structure Fx (x : Cx) (S : BitVec 64) (T : TabImg) : Prop where
  good : Good x
  acc : Acc x S
  tn : x.Tn = T.names
  te : x.Te = T.exprs
  ln : T.names.length = tabLen
  le : T.exprs.length = tabLen

/-- **One call of `rn_ids`**: with `rdi`, `rsi`, `rdx` the address, the number of words and the kind of a place that is
not replaced yet, the call replaces it. INDBUF's words `p .. p + n - 1` are an array of their own before and after. -/
theorem wpS_callV {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr
      (Kraken.Labels.label! "rn_ids").toBitVec)
    (hc : segC.Meets 0 (Kraken.Labels.label! "rn_ids")) {x : Cx} {T : TabImg} {D : Slot → Prop} {V : Arr}
    (hF : Fx x s.regs.r14.toBitVec T) (hSt : St x D V) (hD : ∀ s, D s → s.ok x) (sl : Slot) (hs : sl.ok x) (hn : ¬ D sl)
    (p n : Nat) (hpn : p + n ≤ x.W.I.length)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ BufO x V p n ∗ TabCells s.regs.r14.toBitVec T ∗ F)
    (hdi : s.regs.rdi.toBitVec = x.base sl.ar + BitVec.ofNat 64 (8 * sl.start x))
    (hsi : s.regs.rsi.toBitVec.toNat = sl.num x) (hdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 sl.kd)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hstk : StackAt 0 (s.regs.rsp.toBitVec - 8#64))
    (hret : ∀ (s' : MachineData) (V' : Arr), St x (fun s' => D s' ∨ s' = sl) V' →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies
        (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ BufO x V' p n ∗ TabCells s.regs.r14.toBitVec T ∗ F))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have G := hF.good
  have hlen : (V.get sl.ar).length = (x.W.get sl.ar).length := hSt.len _
  have hin := G.inb sl hs
  have hl := G.len sl.ar
  have hst' := hSt.step G hD hs hn
  have hVI : V.I.length = x.W.I.length := hSt.len .I
  have hVI' : (V.put sl.ar (segOut (x.tb sl.kd) (V.get sl.ar) (sl.start x) (sl.num x))).I.length = x.W.I.length :=
    hst'.len .I
  have hdi' : (callEntry s 0).noMem.regs.rdi = s.regs.rdi := rfl
  have hsi' : (callEntry s 0).noMem.regs.rsi = s.regs.rsi := rfl
  have hdx' : (callEntry s 0).noMem.regs.rdx = s.regs.rdx := rfl
  have h14 : (callEntry s 0).noMem.regs.r14 = s.regs.r14 := rfl
  have htl : (x.tb sl.kd).length = tabLen := by
    unfold Cx.tb; split
    · rw [hF.tn]; exact hF.ln
    · rw [hF.te]; exact hF.le
  refine wpS_callR' htgt hc (x := ⟨sl.kd, x.tb sl.kd, x.base sl.ar, V.get sl.ar, sl.start x, sl.num x⟩)
    (F := oth x sl.ar V ∗ othT s.regs.r14.toBitVec T sl.kd ∗ F) (D := 8) (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  · refine SepProp.entails_trans hmem ?_
    rw [← bufO_eq x V (by omega), bufC_ar x sl.ar V, tabs_k _ T x hF.tn hF.te sl]
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      ((ConLecheX86.Prove.Store.pointsToWords32 (tabAt s.regs.r14.toBitVec sl.kd) (x.tb sl.kd) ∗
        (x.base sl.ar ↦₆₄* V.get sl.ar)) ∗ _)
    xent
  · refine ⟨by rw [hdi']; exact hdi, by rw [hsi']; exact hsi, by rw [hdx']; exact hdx, ?_, ?_, htl, by rw [hlen]; exact hin,
      by show sl.num x < 2 ^ 61; omega⟩
    · rcases kd_cases sl with h | h <;> (show 1 ≤ sl.kd; omega)
    · rcases kd_cases sl with h | h <;> (show sl.kd ≤ 3; omega)
  · intro s' _
    refine wpS_conseq (fun mm hmm => ?_) (hret s' _ hst')
    refine SepProp.Satisfies.mono ?_ hmm
    rw [← bufO_eq x _ (by omega), bufC_ar x sl.ar (V.put _ _), Arr.get_put_self, oth_put,
      tabs_k _ T x hF.tn hF.te sl]
    show memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      ((ConLecheX86.Prove.Store.pointsToWords32 (tabAt s.regs.r14.toBitVec sl.kd) (x.tb sl.kd) ∗
        (x.base sl.ar ↦₆₄* segOut (x.tb sl.kd) (V.get sl.ar) (sl.start x) (sl.num x))) ∗ _) ⊢ _
    xent
  · intro ra a' s' h _
    exact h.elim
  · refine ⟨?_, ?_⟩
    · show RdOK (tabAt s.regs.r14.toBitVec sl.kd) (4 * tabLen)
      obtain ⟨t1, -, t3⟩ := hF.acc.tabs
      rcases kd_cases sl with h | h <;> rw [h]
      · exact RdOK.of_wr t1
      · exact RdOK.of_wr t3
    · show WrOK (x.base sl.ar + BitVec.ofNat 64 (8 * sl.start x)) (8 * sl.num x)
      exact (hF.acc.buf sl.ar).sub _ _ (by omega)
  · exact hstk

end ConLecheX86.Prove.F1.Rn.RnInd
