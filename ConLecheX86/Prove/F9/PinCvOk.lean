import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import X86WP.Mech.CallRoom
import Kraken.X64.Parser
import ConLecheX86.Prove.F9.LpsEqRW
import ConLecheX86Text.F9A2

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F9.Pin

namespace ConLecheX86.Prove.F9.PinCv

/-! ## The code -/

def p0 : Program := ⸨prog|
pin_cv_ok:
  cmpl 4(%rcx), %edi
  jne pin_cv_ok__no
  cmpl 8(%rcx), %edx
  jne pin_cv_ok__no
  movl (%rsi), %eax
  movl 12(%rcx), %r8d
  leaq 4(%rsi), %rdi
  movq %rax, %rsi
  leaq 16(%rcx), %rdx
  movq %r8, %rcx
  jmp lps_eq⸩

def p1 : Program := ⸨prog|
pin_cv_ok__no:
  xorl %eax, %eax
  retq⸩

def q0 : Program := ⸨prog|
pin_crec_ok:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rsi, %rbx
  movq %rdx, %rbp
  movq %rcx, %r12
  callq env_find
  testq %rax, %rax
  je pin_crec_ok__no
  movzbl 0(%rax), %ecx
  cmpl %ebp, %ecx
  jne pin_crec_ok__no
  cmpl $5, %ebp
  je pin_crec_ok__c3
  cmpl $6, %ebp
  jne pin_crec_ok__cv⸩

def q1 : Program := ⸨prog|
pin_crec_ok__c3:
  cmpq 24(%rax), %r12
  jne pin_crec_ok__no⸩

def q2 : Program := ⸨prog|
pin_crec_ok__cv:
  movl 8(%rax), %edi
  movl 12(%rax), %esi
  leaq (%rdx,%rsi,8), %rsi
  movl 16(%rax), %edx
  movq %rbx, %rcx
  popq %r12
  popq %rbp
  popq %rbx
  jmp pin_cv_ok⸩

def q3 : Program := ⸨prog|
pin_crec_ok__no:
  xorl %eax, %eax
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

/-- `pin_cv_ok`'s blocks. -/
def codeV : Program := p0 ++ p1

/-- `pin_crec_ok`'s blocks. -/
def codeC : Program := q0 ++ q1 ++ q2 ++ q3

/-- The file's two functions. -/
def code : Program := codeV ++ codeC

/-- The hand-written blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F9A2.fn.pin_cv_ok := by rfl

/-! ## The contract -/

structure Args where
  hb : BitVec 64
  hs : List (BitVec 32)
  b : Nat
  lb : BitVec 64
  lw : List (BitVec 64)
  o : Nat

/-- The count of the list (the u32 at word `o`). -/
def cnt (x : Args) : Nat := ((halves x.lw).getD (2 * x.o) 0#32).toNat

def kp (x : Args) : Nat := (x.hs.getD (x.b + 3) 0#32).toNat

def cvM (x : Args) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.setWidth 32 = x.hs.getD (x.b + 1) 0#32 ∧
    t.regs.rdx.toBitVec.setWidth 32 = x.hs.getD (x.b + 2) 0#32 ∧
    LpsEqRW.sl (halves x.lw) (2 * x.o + 1) (cnt x) = LpsEqRW.sl x.hs (x.b + 4) (kp x)

instance (x : Args) (t : MachineData) : Decidable (cvM x t) := by unfold cvM; infer_instance

variable [XHost]

/-- **The contract of `pin_cv_ok`**: both areas read only and handed back unchanged; `rax` = the decision;
`r9 r10 r11` kept (it writes `rax rcx rdx rsi rdi r8` and the flags; `lps_eq` writes `rax rcx`). -/
def pinCvC : Contract Args where
  pre x _ := (x.hb ↦₃₂* x.hs) ∗ (x.lb ↦₆₄* x.lw)
  args x t := t.regs.rcx.toBitVec = x.hb + BitVec.ofNat 64 (4 * x.b) ∧
    t.regs.rsi.toBitVec = x.lb + BitVec.ofNat 64 (8 * x.o) ∧
    x.b + 4 + kp x ≤ x.hs.length ∧ 2 * x.o + 1 + cnt x ≤ 2 * x.lw.length
  post x _ _ := (x.hb ↦₃₂* x.hs) ∗ (x.lb ↦₆₄* x.lw)
  res x t s := s.regs.rax.toBitVec = (if cvM x t then 1#64 else 0#64) ∧
    s.regs.r9 = t.regs.r9 ∧ s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11
  acc x _ := X86WP.RdOK x.hb (4 * x.hs.length) ∧ X86WP.RdOK x.lb (8 * x.lw.length)

/-! ## The memory as the cells the code reads -/

omit [XHost] in
theorem rec_cells (hb : BitVec 64) (hs : List (BitVec 32)) (b : Nat) (h : b + 4 ≤ hs.length) :
    (hb ↦₃₂* hs) =
      ((hb + BitVec.ofNat 64 (4 * b) + 4#64) ↦₃₂ hs.getD (b + 1) 0#32) ∗
      ((hb + BitVec.ofNat 64 (4 * b) + 8#64) ↦₃₂ hs.getD (b + 2) 0#32) ∗
      ((hb + BitVec.ofNat 64 (4 * b) + 12#64) ↦₃₂ hs.getD (b + 3) 0#32) ∗
      ((hb ↦₃₂* hs.take (b + 1)) ∗ ((hb + BitVec.ofNat 64 (4 * (b + 1 + 3))) ↦₃₂* hs.drop (b + 1 + 3))) := by
  have e3 : (hs.drop (b + 1)).take 3 = [hs.getD (b + 1) 0#32, hs.getD (b + 2) 0#32, hs.getD (b + 3) 0#32] := by
    rw [List.drop_eq_getElem_cons (by omega : b + 1 < hs.length),
      List.drop_eq_getElem_cons (by omega : b + 1 + 1 < hs.length),
      List.drop_eq_getElem_cons (by omega : b + 1 + 1 + 1 < hs.length)]
    simp only [List.take_succ_cons, List.take_zero, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : b + 1 < hs.length), List.getElem?_eq_getElem (by omega : b + 2 < hs.length),
      List.getElem?_eq_getElem (by omega : b + 3 < hs.length), Option.getD_some]
  have a1 : hb + BitVec.ofNat 64 (4 * (b + 1)) = hb + BitVec.ofNat 64 (4 * b) + 4#64 := by
    rw [BitVec.add_assoc]; congr 1; rw [BitVec.ofNat_add_ofNat]; congr 1
  have a2 : hb + BitVec.ofNat 64 (4 * b) + 4#64 + 4#64 = hb + BitVec.ofNat 64 (4 * b) + 8#64 := by
    rw [BitVec.add_assoc]; rfl
  have a3 : hb + BitVec.ofNat 64 (4 * b) + 8#64 + 4#64 = hb + BitVec.ofNat 64 (4 * b) + 12#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [words32_slice hb hs (b + 1) 3 (by omega), e3, pointsToWords32_cons, pointsToWords32_cons,
    pointsToWords32_cons, pointsToWords32_nil, a1, a2, a3, SepProp.sepConj_emp]
  ac_rfl

def splitMem (x : Args) (P Q : BitVec 64) : SepProp :=
  (((P + 4#64) ↦₃₂ x.hs.getD (x.b + 1) 0#32) ∗ ((P + 8#64) ↦₃₂ x.hs.getD (x.b + 2) 0#32) ∗
      ((P + 12#64) ↦₃₂ x.hs.getD (x.b + 3) 0#32) ∗
      ((x.hb ↦₃₂* x.hs.take (x.b + 1)) ∗
        ((x.hb + BitVec.ofNat 64 (4 * (x.b + 1 + 3))) ↦₃₂* x.hs.drop (x.b + 1 + 3)))) ∗
    ((Q ↦₃₂ (halves x.lw).getD (2 * x.o) 0#32) ∗
      ((x.lb ↦₃₂* (halves x.lw).take (2 * x.o)) ∗ ((Q + 4#64) ↦₃₂* (halves x.lw).drop (2 * x.o + 1))))

omit [XHost] in
theorem pre_split (x : Args) {P Q : BitVec 64} (hP : P = x.hb + BitVec.ofNat 64 (4 * x.b))
    (hQ : Q = x.lb + BitVec.ofNat 64 (8 * x.o)) (h1 : x.b + 4 ≤ x.hs.length) (h2 : 2 * x.o < 2 * x.lw.length) :
    (x.hb ↦₃₂* x.hs) ∗ (x.lb ↦₆₄* x.lw) = splitMem x P Q := by
  have ec : x.lb + BitVec.ofNat 64 (4 * (2 * x.o)) = Q := by rw [hQ]; congr 2; omega
  rw [rec_cells x.hb x.hs x.b h1, ← hP, words64_halves,
    WordList.words32_cell x.lb (halves x.lw) (2 * x.o) (by rw [halves_length]; exact h2), ec]
  rfl

omit [XHost] in
/-- The entry's memory in the System V form of a tail jump with no stack (`Meets 0`). -/
theorem call0 {s : MachineData} {ra : Int64} {G : SepProp}
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : s.df = false)
    (hm : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ G) :
    Kraken.X64.SysV.Call 0 (SepProp.Satisfies G) ra s := by
  refine ⟨hal, hdf, ?_⟩
  have h1 : s.dmem ⊨ (s.regs.get64 .rsp ↦₆₄ ra.toBitVec) ∗
      (memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 0) 0 ∗ G) := by
    rw [memRegion_zero, SepProp.emp_sepConj]; exact hm
  have h2 := X86WP.Heap.sat_split_retCell h1
  exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => X86WP.Heap.sat_split_region (by decide) h) h2

/-- A return of `pin_cv_ok` (System V, no stack), from the entry `t`. -/
theorem cv_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hres : pinCvC.res x t.noMem st.noMem)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (pinCvC.pre x t.noMem ∗ R)) :
    pinCvC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  rw [memRegion_zero, SepProp.emp_sepConj]
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

/-! ## The cut table (one cut: the entry) -/

inductive Cut | entry

/-- The registers `pin_cv_ok` keeps from its entry `t` up to the tail jump. -/
def Same (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.r9 = t.regs.r9 ∧ s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11 ∧
    s.regs.rdi = t.regs.rdi ∧ s.regs.rdx = t.regs.rdx

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pin_cv_ok"
  pre | .entry => fun s => Same t s ∧ pinCvC.args x s ∧ pinCvC.acc x s ∧ StackOK 0 s ∧
    s.regs.rsp.toBitVec.toNat % 16 = 8
  mem | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (pinCvC.pre x t.noMem ∗ R))
  meas | .entry => fun _ => 2 ^ 64

theorem r_entry {k : Nat} (hk : XInfixAt codeV k) (hl : LpsEqRW.lpsEqRWC.Meets 0 (Kraken.Labels.label! "lps_eq"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (pinCvC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, h9, h10, h11, hdi, hdx⟩, ⟨hcx, hsi, hk3, hcnt⟩, ⟨hrH, hrL⟩, hstk, hal⟩ := hpre
  have hrP : RdOK s.regs.rcx.toBitVec 16 := by
    rw [hcx]; exact hrH.sub (4 * x.b) 16 (by omega)
  have hrC : RdOK s.regs.rsi.toBitVec 4 := by
    rw [hsi]; exact hrL.sub (8 * x.o) 4 (by omega)
  have hrS : RdOK s.regs.rsp.toBitVec 8 := hstk.ret (by decide)
  have esp := pre_split x hcx hsi (by omega) (by omega)
  rw [show pinCvC.pre x t.noMem = (x.hb ↦₃₂* x.hs) ∗ (x.lb ↦₆₄* x.lw) from rfl, esp]
  simp only [splitMem]
  have eL : (x.lb ↦₃₂* halves x.lw) ∗ (x.hb ↦₃₂* x.hs) = splitMem x s.regs.rcx.toBitVec s.regs.rsi.toBitVec := by
    rw [← esp, words64_halves, SepProp.sepConj_comm]
  xrun hk
  ·
    rename_i hn hty
    refine exit_runs fun m1 hm1 => ?_
    refine hl.use (x := ⟨x.lb, halves x.lw, 2 * x.o + 1, cnt x, x.hb, x.hs, x.b + 4, kp x⟩) (R := R) (ra := ra)
      (call0 (by exact hal) (by exact hdf) ?_) ?_ ?_ (by exact hstk) ?_
    · refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left ?_)) hm1
      show _ ⊢ (x.lb ↦₃₂* halves x.lw) ∗ (x.hb ↦₃₂* x.hs)
      rw [eL]; exact SepProp.entails_refl _
    · have hc : cnt x < 2 ^ 32 := ((halves x.lw).getD (2 * x.o) 0#32).isLt
      have hp : kp x < 2 ^ 32 := (x.hs.getD (x.b + 3) 0#32).isLt
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show s.regs.rsi.toBitVec + 4#64 = x.lb + BitVec.ofNat 64 (4 * (2 * x.o + 1))
        rw [hsi, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega
      · show BitVec.setWidth 64 ((halves x.lw).getD (2 * x.o) 0#32) = BitVec.ofNat 64 (cnt x)
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; simp only [cnt]; all_goals omega
      · show s.regs.rcx.toBitVec + 16#64 = x.hb + BitVec.ofNat 64 (4 * (x.b + 4))
        rw [hcx, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; all_goals omega
      · show BitVec.setWidth 64 (x.hs.getD (x.b + 3) 0#32) = BitVec.ofNat 64 (kp x)
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; simp only [kp]; all_goals omega
      · show 2 * x.o + 1 + cnt x ≤ (halves x.lw).length
        rw [halves_length]; omega
      · show x.b + 4 + kp x ≤ x.hs.length
        omega
      · show cnt x < 2 ^ 60
        omega
      · show kp x < 2 ^ 60
        omega
    · exact ⟨hrL.sub (4 * (2 * x.o + 1)) (4 * cnt x) (by omega), hrH.sub (4 * (x.b + 4)) (4 * kp x) (by omega)⟩
    · intro st ho
      apply Eventually.done
      refine Or.inl ?_
      rcases ho with ⟨hpc, ⟨hrsp1, hdf1, hsv1, hm1'⟩, hkp1, hres1⟩ | ⟨he, -⟩
      · refine Or.inl ⟨hpc, ⟨?_, hdf1, ?_, ?_⟩, ?_, ?_⟩
        · rw [hrsp1]; show s.regs.rsp.toBitVec + 8 = _; rw [hsp]
        · exact ⟨hsv1.1.trans hsaved.1, hsv1.2.1.trans hsaved.2.1, hsv1.2.2.1.trans hsaved.2.2.1,
            hsv1.2.2.2.1.trans hsaved.2.2.2.1, hsv1.2.2.2.2.1.trans hsaved.2.2.2.2.1,
            hsv1.2.2.2.2.2.trans hsaved.2.2.2.2.2⟩
        · rw [← hsp]
          refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
            (fun _ h' => SepProp.Satisfies.mono (SepProp.sepConj_mono_left ?_) h') h) hm1'
          show (x.lb ↦₃₂* halves x.lw) ∗ (x.hb ↦₃₂* x.hs) ⊢ (x.hb ↦₃₂* x.hs) ∗ (x.lb ↦₆₄* x.lw)
          rw [words64_halves, SepProp.sepConj_comm]; exact SepProp.entails_refl _
        · exact ⟨hkp1.1.trans hkept.1, hkp1.2.1.trans hkept.2.1, hkp1.2.2.1.trans hkept.2.2.1,
            hkp1.2.2.2.trans hkept.2.2.2⟩
        · obtain ⟨hax, -, -, -, -, e9, e10, e11⟩ := hres1
          refine ⟨?_, e9.trans h9, e10.trans h10, e11.trans h11⟩
          rw [hax]
          have hc : cvM x t.noMem ↔ LpsEqRW.sl (halves x.lw) (2 * x.o + 1) (cnt x) = LpsEqRW.sl x.hs (x.b + 4) (kp x) :=
            ⟨fun h => h.2.2, fun h => ⟨by rw [← hdi]; exact hn, by rw [← hdx]; exact hty, h⟩⟩
          by_cases hq : LpsEqRW.sl (halves x.lw) (2 * x.o + 1) (cnt x) = LpsEqRW.sl x.hs (x.b + 4) (kp x)
          · simp only [hq, hc.mpr hq, ↓reduceIte]
          · rw [ite_eq_right hq, ite_eq_right (fun h => hq (hc.mp h))]
      · exact he.elim
  ·
    rename_i hne _
    refine exit_end fun m2 hm2 => ?_
    refine cv_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ ?_
    · refine ⟨?_, h9, h10, h11⟩
      show (0#64 : BitVec 64) = _
      have : ¬ cvM x t.noMem := fun h => by
        have h1 := h.1
        rw [← hdi] at h1
        simp [h1] at hne
      rw [ite_eq_right this]
    · rw [hsp] at hm2
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left ?_)) hm2
      rw [show pinCvC.pre x t.noMem = (x.hb ↦₃₂* x.hs) ∗ (x.lb ↦₆₄* x.lw) from rfl, esp]
      exact SepProp.entails_refl _
  ·
    rename_i _ hne _
    refine exit_end fun m2 hm2 => ?_
    refine cv_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ ?_
    · refine ⟨?_, h9, h10, h11⟩
      show (0#64 : BitVec 64) = _
      have : ¬ cvM x t.noMem := fun h => by
        have h1 := h.2.1
        rw [← hdx] at h1
        simp [h1] at hne
      rw [ite_eq_right this]
    · rw [hsp] at hm2
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left ?_)) hm2
      rw [show pinCvC.pre x t.noMem = (x.hb ↦₃₂* x.hs) ∗ (x.lb ↦₆₄* x.lw) from rfl, esp]
      exact SepProp.entails_refl _

/-- **`pin_cv_ok` meets its contract** on every host that holds its code, given `lps_eq`'s. -/
theorem pinCv_meets_code {k : Nat} (hk : XInfixAt codeV k)
    (hl : LpsEqRW.lpsEqRWC.Meets 0 (Kraken.Labels.label! "lps_eq")) :
    pinCvC.Meets 0 (Kraken.Labels.label! "pin_cv_ok") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk hl x R ra t) .entry rfl
    ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk,
      hal⟩ hmem

theorem pin_cv_ok_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F9A2.fn.pin_cv_ok k)
    (hl : LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq")) :
    pinCvC.Meets 0 (Kraken.Labels.label! "pin_cv_ok") :=
  pinCv_meets_code (X86WP.infix_append_left (code_eq_text ▸ hk)) (LpsEqRW.lpsEqRW_meets hl)

end ConLecheX86.Prove.F9.PinCv
