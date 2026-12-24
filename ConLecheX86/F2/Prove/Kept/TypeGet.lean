import ConLecheX86.F2.Prove.Kept.SideGet
import ConLecheX86.F2.Prove.Kept.KrFarX
import ConLecheX86.F2.Prove.Kept.SideWalk
import ConLecheX86.Prove.Kept.Front
import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.F2.Flush.Rehash.Rd64
import ConLecheX86.Prove.Kept.TypeGet
import ConLecheX86.Prove.Kept.XGet
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Acc2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.Kept (SX smallU)

namespace ConLecheX86.F2.Prove.Kept.TypeGet

def b0 : Program := ⸨prog|
kr_type_get:
  cmpb $0, 1240(%r14)
  jne kr_type_get__eager
  movzbl 0(%r15,%rdi,4), %eax
  subl $5, %eax
  cmpl $2, %eax
  jbe kr_type_get__t1m
  movl 16(%r15,%rdi,4), %eax
  testl %eax, %eax
  je kr_type_get__miss
  retq⸩

def b1 : Program := ⸨prog|
kr_type_get__t1m:
  leaq 5120(,%rdi,4), %rax
  andq 1544(%r14), %rax
  movq 1536(%r14), %rcx⸩

def b2 : Program := ⸨prog|
kr_type_get__probe:
  movq (%rcx,%rax), %rdx
  testq %rdx, %rdx
  je kr_type_get__t1miss
  cmpl %edi, %edx
  je kr_type_get__t1hit
  addq $8, %rax
  testb $127, %al
  jne kr_type_get__probe
  subq $8, %rsp
  callq kr_far_t1m
  addq $8, %rsp
  jmp kr_type_get__probe⸩

def b3 : Program := ⸨prog|
kr_type_get__t1hit:
  movq %rdx, %rax
  shrq $32, %rax
  je kr_type_get__miss
  retq⸩

def b4 : Program := ⸨prog|
kr_type_get__t1miss:
  xorl %eax, %eax⸩

def b5 : Program := ⸨prog|
kr_type_get__miss:
  cmpq $0, 536(%r14)
  jne kr_type_get__phase
  retq⸩

def b6 : Program := ⸨prog|
kr_type_get__phase:
  movl $6, %r9d
  jmp lm_get⸩

def b7 : Program := ⸨prog|
kr_type_get__eager:
  movl $3, %esi
  jmp kr_x_get⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7

/-- The ghost values of a call: the arena units, T1M's image, the X-map image, the tower, the key, the overlay
count `S_OVL_N`, and the T15 image. -/
structure Args where
  us : List (BitVec 32)
  t1 : SideImg
  xt : XImg
  e : Bool
  h : Nat
  n : Nat
  l : LImg

/-- **The plain tower's read**: T1M's answer for a 12-byte node, unit `h + 4` for any other (`0` = miss). -/
def plain (x : Args) : Nat := if smallU x.us x.h then x.t1.get x.h else (x.us.getD (x.h + 4) 0#32).toNat

def res (x : Args) : Nat :=
  if x.e then XGet.ans ⟨x.xt, true, 3, x.h, x.n, x.l⟩
  else if plain x ≠ 0 then plain x
  else if x.n = 0 then 0 else x.l.get 6 x.h

/-- The cells of a call: the arena units, the X-map's cells and the tower flag, the `S_OVL_N` word, T15's cells
and the generation cell, and T1M's cells. -/
def Cells (S B : BitVec 64) (x : Args) : SepProp :=
  X86WP.Heap.pointsToWords32 B x.us ∗ (XCells S x.xt ∗ TowerCell S x.e) ∗ (((S + 536#64) ↦₆₄ BitVec.ofNat 64 x.n) ∗ ((S + 3888#64) ↦₃₂ BitVec.ofNat 32 x.n)) ∗
    (LCells S x.l ∗ ((S + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)) ∗ T1MCells S x.t1

variable [XHost]

def typeGetC : Contract Args where
  pre x t := Cells t.regs.r14.toBitVec t.regs.r15.toBitVec x
  args x t := t.regs.rdi.toBitVec.toNat = x.h ∧ x.h + 2 < x.us.length ∧
    (smallU x.us x.h = false → x.h + 5 < x.us.length) ∧ x.us.length ≤ 2 ^ 32 ∧ XOK x.xt ∧
    x.n < 2 ^ 32 ∧ LOK x.l ∧ T1OK x.t1
  post x t s := ⌜s.regs.rax.toBitVec.toNat = res x⌝ ∗ Cells t.regs.r14.toBitVec t.regs.r15.toBitVec x
  acc x t := RdOK t.regs.r14.toBitVec 4096 ∧ RdOK t.regs.r15.toBitVec (4 * x.us.length) ∧
    RdOK x.xt.mbase (8 * x.xt.slots.length) ∧ RdOK x.xt.rbase (8 * x.xt.recs.length) ∧
    RdOK x.l.base (8 * x.l.ws.length) ∧ RdOK x.t1.base (8 * x.t1.slots.length) ∧ RdOK x.xt.base2 ConLecheX86.F2.Prove.Kept.SecondX.x2Bytes

theorem typeGetC_pre (x : Args) (t : MachineData) :
    typeGetC.pre x t = Cells t.regs.r14.toBitVec t.regs.r15.toBitVec x := rfl

/-! ## The answer on each path -/

omit [XHost] in
theorem res_eager {x : Args} (he : x.e = true) : res x = XGet.ans ⟨x.xt, true, 3, x.h, x.n, x.l⟩ := by
  simp only [res, he, ↓reduceIte]

omit [XHost] in
theorem res_hit {x : Args} (he : x.e = false) (hv : plain x ≠ 0) : res x = plain x := by
  simp only [res, he, Bool.false_eq_true, ↓reduceIte, ne_eq, hv, not_false_eq_true]

omit [XHost] in
theorem res_zero {x : Args} (he : x.e = false) (hv : plain x = 0) (hn : x.n = 0) : res x = 0 := by
  simp only [res, he, Bool.false_eq_true, ↓reduceIte, hv, ne_eq, not_true_eq_false, hn]

omit [XHost] in
theorem res_phase {x : Args} (he : x.e = false) (hv : plain x = 0) (hn : x.n ≠ 0) : res x = x.l.get 6 x.h := by
  simp only [res, he, Bool.false_eq_true, ↓reduceIte, hv, ne_eq, not_true_eq_false, hn, not_false_eq_true]

omit [XHost] in
theorem plain_big {x : Args} (hs : smallU x.us x.h = false) : plain x = (x.us.getD (x.h + 4) 0#32).toNat := by
  simp only [plain, hs, Bool.false_eq_true, ↓reduceIte]

omit [XHost] in
theorem plain_small {x : Args} (hs : smallU x.us x.h = true) : plain x = x.t1.get x.h := by
  simp only [plain, hs, ↓reduceIte]

/-! ## Words -/

omit [XHost] in
theorem tag_ult (us : List (BitVec 32)) (j : Nat) :
    (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD j 0#32)) - 5#32) = !smallU us j := by
  unfold smallU
  generalize us.getD j 0#32 = u
  have hb : (BitVec.setWidth 32 (BitVec.setWidth 8 u)).toNat = u.toNat % 256 := by
    simp only [BitVec.toNat_setWidth]; lia
  rw [BitVec.ult, BitVec.toNat_sub, hb]
  have := Nat.mod_lt u.toNat (show 0 < 256 by decide)
  by_cases h1 : 5 ≤ u.toNat % 256 <;> by_cases h2 : u.toNat % 256 ≤ 7 <;> simp [h1, h2] <;> lia

/-! ## The region -/

inductive Cut | entry | probe (p : Nat) (far : Bool) | miss

/-- What holds at the probe head at place `p` of T1M: in the first group every place before it holds another node; behind it (`far`) the walk stops here. -/
def ProbeRegs (x : Args) (t : MachineData) (p : Nat) (far : Bool) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  XOK x.xt ∧ LOK x.l ∧ T1OK x.t1 ∧ s.regs.rdi.toBitVec.toNat = x.h ∧ x.h < 2 ^ 32 ∧ x.n < 2 ^ 32 ∧
  x.e = false ∧ smallU x.us x.h = true ∧
  s.regs.rcx.toBitVec = x.t1.base ∧ s.regs.rax.toBitVec.toNat = 8 * p ∧ p < (SX x.t1).n ∧
  (if far then p = (SX x.t1).stop x.h else XImg.Front (SX x.t1) x.h p) ∧
  typeGetC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8 ∧ StackOK 72 s ∧ Kraken.X64.Stack.EntryAligned s

/-- What holds at the miss head (`kr_type_get__miss`): the plain read is `0`, and so is `rax`. -/
def MissRegs (x : Args) (t : MachineData) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  LOK x.l ∧ s.regs.rdi.toBitVec.toNat = x.h ∧ x.h < 2 ^ 32 ∧ x.n < 2 ^ 32 ∧
  x.e = false ∧ plain x = 0 ∧ s.regs.rax.toBitVec.toNat = 0 ∧
  typeGetC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8 ∧ StackOK 72 s ∧ Kraken.X64.Stack.EntryAligned s

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "kr_type_get" | .probe .. => "kr_type_get__probe" | .miss => "kr_type_get__miss"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        typeGetC.args x s ∧ typeGetC.acc x s ∧ StackOK 72 s ∧ Kraken.X64.Stack.EntryAligned s
    | .probe p far => ProbeRegs x t p far
    | .miss => MissRegs x t
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 72#64) 72 ∗ (typeGetC.pre x t.noMem ∗ R))
    | .probe .. => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 72#64) 72 ∗
        (Cells s.regs.r14.toBitVec s.regs.r15.toBitVec x ∗ R))
    | .miss => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 72#64) 72 ∗
        (Cells s.regs.r14.toBitVec s.regs.r15.toBitVec x ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .probe p far => fun _ => if far then 1 else 2 + (16 - p % 16)
    | .miss => fun _ => 0

/-- A return: what the contract's outcome asks, from the result and the memory. -/
theorem tg_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec.toNat = res x)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 72#64) 72 ∗
      (Cells t.regs.r14.toBitVec t.regs.r15.toBitVec x ∗ R)) :
    typeGetC.Outcome 72 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by lia)
  simp only [typeGetC]
  refine SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left ?_))) hm
  exact SepProp.pure_intro hres

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k)
    (hx : XGet.xGetC.Meets 72 (Kraken.Labels.label! "kr_x_get"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (typeGetC.Outcome 72 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hlen, hbig, hcap, hxok, hn, hlok, hsok⟩, ⟨hS, hB, hM, hRb, hL, hT, h2⟩,
    hstk, hal⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [typeGetC_pre]
  simp only [Cells, TowerCell, T1MCells, SideCells]
  rw [← h14, ← h15]
  have hrs : RdOK s.regs.rsp.toBitVec 8 := hstk.ret (by decide)
  have hj0 : s.regs.rdi.toBitVec.toNat < x.us.length := by lia
  have hpow : (SX x.t1).n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hsok.lg_le
  rcases Bool.eq_false_or_eq_true (smallU x.us x.h) with hs0 | hs0
  · have htag : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32)) -
        5#32) = false := by rw [tag_ult, hdi, hs0]; rfl
    xrun hk
    ·
      simp only [htag, Bool.false_eq_true] at *
    ·
      have he := XGet.XB.e_true (by assumption)
      have hres : res x = XGet.ans ⟨x.xt, x.e, 3, x.h, x.n, x.l⟩ := by rw [res_eager he, he]
      refine exit_runs (fun m hm => ?_)
      refine hx.use (x := ⟨x.xt, x.e, 3, x.h, x.n, x.l⟩)
        (R := (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us ∗ T1MCells s.regs.r14.toBitVec x.t1) ∗ R)
        (ra := ra) ?_ ?_ ?_ ?_ (fun st hst => Eventually.done _ (Or.inl ?_))
      · refine ConLecheX86.Prove.Kept.Tail.call_of_heap hal hdf (by decide) ?_
        simp only [XGet.xGetC_pre, XGet.cells, XGet.OvlNCell, TowerCell, T1MCells, SideCells]
        xsep hm
      · exact ⟨hxok, hlok, hdi, by show x.h < 2 ^ 32; lia, rfl, hn, fun h => absurd h.2 (by show ¬ (3 = 4); decide)⟩
      · exact ⟨hS, hM, hRb, hL, h2⟩
      · exact hstk
      · refine ConLecheX86.Prove.Kept.Tail.outcome_tail hst hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_
          (fun _ _ => trivial) (fun _ _ h => False.elim h)
        intro s''
        simp only [XGet.xGetC, XGet.cells, XGet.OvlNCell, typeGetC, Cells, TowerCell, T1MCells, SideCells]
        rw [← h14, ← h15, SepProp.sepConj_assoc]
        refine SepProp.pure_elim fun hr => ?_
        refine entails_trans ?_ (SepProp.pure_intro (hr.trans hres.symm))
        xent
    ·
      have he := XGet.XB.e_false (by assumption)
      have hu : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32)) -
        5#32) = false := by assumption
      rw [tag_ult, hdi] at hu
      have hs : smallU x.us x.h = true := by simpa using hu
      have hr0 := side_rax0 x.t1 (D := 5120#64) hsok.ord rfl (by decide) hdi (by lia) hsok.lg_pos hsok.lg_le
      xcut (.probe ((SX x.t1).place x.h 0) false)
      · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hxok, hlok, hsok, hdi, by lia, hn, he, hs, rfl,
          hr0, (SX x.t1).place_lt _ _, XImg.front_home _ _, ⟨hS, hB, hM, hRb, hL, hT, h2⟩, hrs, hstk, hal⟩
      · simp only [Cells, TowerCell, T1MCells, SideCells]; xsep hm
      · show 2 + (16 - _) < 2 ^ 64
        lia
  have hj4 : s.regs.rdi.toBitVec.toNat + 4 < x.us.length := by have := hbig hs0; lia
  xrun hk
  ·
    have he := XGet.XB.e_false (by assumption)
    have hu : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32)) -
      5#32) = true := by assumption
    rw [tag_ult, hdi] at hu
    have hs : smallU x.us x.h = false := by simpa using hu
    have hz : x.us.getD (s.regs.rdi.toBitVec.toNat + 4) 0#32 = 0#32 := by assumption
    rw [hdi] at hz
    xcut .miss
    · refine ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hlok, hdi, by lia, hn, he, ?_, ?_,
        ⟨hS, hB, hM, hRb, hL, hT, h2⟩, hrs, hstk, hal⟩
      · rw [plain_big hs, hz]; rfl
      · show (BitVec.setWidth 64 (x.us.getD (s.regs.rdi.toBitVec.toNat + 4) 0#32)).toNat = 0
        rw [hdi, hz]; rfl
    · simp only [Cells, TowerCell, T1MCells, SideCells]; xsep hm
  ·
    have he := XGet.XB.e_false (by assumption)
    have hu : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32)) -
      5#32) = true := by assumption
    rw [tag_ult, hdi] at hu
    have hs : smallU x.us x.h = false := by simpa using hu
    have hnz : (x.us.getD (s.regs.rdi.toBitVec.toNat + 4) 0#32 == 0#32) = false := by assumption
    rw [hdi] at hnz
    have hne : plain x ≠ 0 := by
      rw [plain_big hs]; intro h0
      have : x.us.getD (x.h + 4) 0#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
      rw [this] at hnz; exact absurd hnz (by decide)
    xend
    refine tg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ?_ ?_
    · rw [res_hit he hne, plain_big hs]
      show (BitVec.setWidth 64 (x.us.getD (s.regs.rdi.toBitVec.toNat + 4) 0#32)).toNat = _
      rw [hdi, BitVec.toNat_setWidth]
      have := (x.us.getD (x.h + 4) 0#32).isLt
      lia
    · rw [hsp, h14, h15] at hm; simp only [Cells, TowerCell, T1MCells, SideCells]; xsep hm
  ·
    have he := XGet.XB.e_true (by assumption)
    have hres : res x = XGet.ans ⟨x.xt, x.e, 3, x.h, x.n, x.l⟩ := by rw [res_eager he, he]
    refine exit_runs (fun m hm => ?_)
    refine hx.use (x := ⟨x.xt, x.e, 3, x.h, x.n, x.l⟩)
      (R := (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us ∗ T1MCells s.regs.r14.toBitVec x.t1) ∗ R)
      (ra := ra) ?_ ?_ ?_ ?_ (fun st hst => Eventually.done _ (Or.inl ?_))
    · refine ConLecheX86.Prove.Kept.Tail.call_of_heap hal hdf (by decide) ?_
      simp only [XGet.xGetC_pre, XGet.cells, XGet.OvlNCell, TowerCell, T1MCells, SideCells]
      xsep hm
    · exact ⟨hxok, hlok, hdi, by show x.h < 2 ^ 32; lia, rfl, hn, fun h => absurd h.2 (by show ¬ (3 = 4); decide)⟩
    · exact ⟨hS, hM, hRb, hL, h2⟩
    · exact hstk
    · refine ConLecheX86.Prove.Kept.Tail.outcome_tail hst hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_
        (fun _ _ => trivial) (fun _ _ h => False.elim h)
      intro s''
      simp only [XGet.xGetC, XGet.cells, XGet.OvlNCell, typeGetC, Cells, TowerCell, T1MCells, SideCells]
      rw [← h14, ← h15, SepProp.sepConj_assoc]
      refine SepProp.pure_elim fun hr => ?_
      refine entails_trans ?_ (SepProp.pure_intro (hr.trans hres.symm))
      xent
  ·
    have hu : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32)) -
      5#32) = false := by assumption
    rw [tag_ult, hdi, hs0] at hu
    exact absurd hu (by decide)

/-- A pure fact of a call's post is taken out of the memory. -/
theorem wpS_fact {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {A B C F : SepProp} (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ (C ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ F))) := by
  intro m ⟨hh, hp, hk⟩
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

omit [XHost] in
/-- `testb $127`: not at a group's end. -/
theorem group_on {r : BitVec 64} {q : Nat} (hr : r.toNat = 8 * q) (h : (BitVec.setWidth 8 r &&& 127#8 == 0#8) = false) : q % 16 ≠ 0 := fun h0 => by
  rw [(Path.low7 hr).mpr h0, beq_self_eq_true] at h; cases h

omit [XHost] in
/-- The 72 bytes below the return cell, as the call of `kr_far_t1m` uses them. -/
theorem room72 (r : BitVec 64) : memRegion (r - 72#64) 72 = memRegion (r - 72#64) 56 ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8) := by
  rw [show (72 : Nat) = 56 + 16 from rfl, memRegion_split (r - 72#64) 56 16 (by decide), show r - 72#64 + BitVec.ofNat 64 56 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split (r - 16#64) 8 8 (by decide), show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

set_option maxHeartbeats 4000000 in
/-- **The probe head**: an empty place, the node's, or another node's: then the next place of the group, or behind its end the place that `kr_far_t1m` gives. -/
theorem r_probe {k : Nat} (hk : XInfixAt code k) (hfar : (KrFarX.farC 1536#64 1544#64).Meets 56 (Kraken.Labels.label! "kr_far_t1m")) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (p : Nat) (far : Bool) :
    (cuts x R ra t).Region (typeGetC.Outcome 72 x R ra t) (.probe p far) := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hxok, hlok, hsok, hdi, hh, hnb, he, hs, hrcx, hrax, hp, hw,
    ⟨hS, hB, hM, hRb, hL, hT, h2⟩, hrs, hstk, hal⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hfree := SP.free hsok.toSideOK
  have hn31 : (SX x.t1).n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hsok.lg_le
  have hstop : ¬ XImg.Other (SX x.t1) x.h p → (SX x.t1).stop x.h = p := fun h => by
    cases far with
    | false => exact XImg.front_stop hw h
    | true => exact hw.symm
  have hfr : XImg.Other (SX x.t1) x.h p → far = false ∧ XImg.Front (SX x.t1) x.h p := fun h => by
    cases far with
    | false => exact ⟨rfl, hw⟩
    | true => exact absurd h (by rw [hw]; exact XImg.stop_dec hfree _)
  have hfind := XImg.find_stop hfree x.h
  simp only [Cells, TowerCell, T1MCells, SideCells]
  rw [← hrcx]
  rw [← hrcx] at hT
  have hwl : p < x.t1.slots.length := by rw [hsok.len]; exact hp
  have hi : s.regs.rax.toBitVec.toNat / 8 = p := by lia
  have hsl : x.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = (SX x.t1).slot p := by rw [hi]; rfl
  have hr8 : (s.regs.rax.toBitVec + 8#64).toNat = 8 * (p + 1) := by rw [BitVec.toNat_add, hrax, BitVec.toNat_ofNat]; lia
  rw [room72]
  have hpr8 : RdOK (s.regs.rsp.toBitVec - 72#64) 80 := hstk.1
  xrun hk
  ·
    have hnz := XGet.XB.ne_of_beq0 (v := x.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) (by assumption)
    have hne := XGet.XB.lo32_of_ne hdi hh (by assumption)
    rw [hsl] at hnz hne
    obtain ⟨rfl, hf⟩ := hfr ⟨hnz, hne⟩
    have h16 := group_on hr8 (by assumption)
    have hf' := XImg.front_next hsok.ord hsok.lg_pos hf ⟨hnz, hne⟩ h16
    xcut (.probe (p + 1) false)
    · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hxok, hlok, hsok, hdi, hh, hnb, he, hs, hrcx, hr8, hf'.lt, hf', ⟨hS, hB, hM, hRb, hL, hrcx ▸ hT, h2⟩, hrs, hstk, hal⟩
    · simp only [Cells, TowerCell, T1MCells, SideCells]
      rw [room72]
      rw [hrcx] at hm
      xsep hm
    · show 2 + (16 - (p + 1) % 16) < 2 + (16 - p % 16)
      lia
  ·
    have hnz := XGet.XB.ne_of_beq0 (v := x.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) (by assumption)
    have hne := XGet.XB.lo32_of_ne hdi hh (by assumption)
    rw [hsl] at hnz hne
    obtain ⟨rfl, hf⟩ := hfr ⟨hnz, hne⟩
    have h7 : BitVec.setWidth 8 (s.regs.rax.toBitVec + 8#64) &&& 127#8 = 0#8 := by assumption
    have hbe := XImg.front_end hsok.ord hsok.lg_pos hf ⟨hnz, hne⟩ ((Path.low7 hr8).mp h7)
    xcallHe hfar with (⟨SX x.t1, x.h⟩ : KrFarX.FarArgs) (frame := F)
    case hd => decide
    case hmem =>
      simp only [KrFarX.farC, KrFarX.FarCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 56 = s.regs.rsp.toBitVec - 72#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show (SX x.t1).mbase = s.regs.rcx.toBitVec from hrcx.symm]
      show _ ⊢ _ ∗ (_ ∗ ((((s.regs.r14.toBitVec + 1544#64) ↦₆₄ BitVec.ofNat 64 ((x.t1.n - 1) * 8)) ∗ ((s.regs.r14.toBitVec + 1536#64) ↦₆₄ s.regs.rcx.toBitVec) ∗ (s.regs.rcx.toBitVec ↦₆₄* x.t1.slots)) ∗ _))
      xent
    case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; have := hal; unfold Kraken.X64.Stack.EntryAligned at this; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hacc => exact ⟨hS, by show RdOK x.t1.base _; rw [← hrcx]; exact hT⟩
    case hstk =>
      show StackAt 56 (s.regs.rsp.toBitVec - 8#64 - 8)
      rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact ⟨hstk.1.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hstk.2.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
    case hargs => exact ⟨hdi, hh, hsok.far, hbe⟩
    case hend => intro ra' a' s' hends hm'; exact hends.elim
    case hret =>
      intro s' _
      refine wpS_fact (fun hφ => ?_)
      obtain ⟨hrax', hkr⟩ := hφ
      have hcx' : s'.regs.rcx = s.regs.rcx := hkr.rcx
      have hdi' : s'.regs.rdi = s.regs.rdi := hkr.rdi
      have hrax' : s'.regs.rax.toBitVec.toNat = 8 * (SX x.t1).stop x.h := hrax'
      have hsn : (SX x.t1).stop x.h < (SX x.t1).n := by
        obtain ⟨ds, -, h1, -, -⟩ := XImg.stop_path hfree x.h
        rw [h1]; exact (SX x.t1).place_lt _ _
      xrun hk
      xcut (.probe ((SX x.t1).stop x.h) true)
      · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, rfl, hkept, hxok, hlok, hsok, by show s'.regs.rdi.toBitVec.toNat = x.h; rw [hdi']; exact hdi, hh, hnb, he, hs,
          (congrArg UInt64.toBitVec hcx').trans hrcx, hrax', hsn, rfl, ⟨hS, hB, hM, hRb, hL, hrcx ▸ hT, h2⟩, hrs, hstk, hal⟩
      · simp only [Cells, TowerCell, T1MCells, SideCells]
        rw [room72]
        refine Satisfies.mono ?_ hm
        rw [show KrFarX.FarCells 1536#64 1544#64 s.regs.r14.toBitVec (SX x.t1) = (((s.regs.r14.toBitVec + 1544#64) ↦₆₄ BitVec.ofNat 64 ((x.t1.n - 1) * 8)) ∗
          ((s.regs.r14.toBitVec + 1536#64) ↦₆₄ x.t1.base) ∗ (x.t1.base ↦₆₄* x.t1.slots)) from rfl]
        xent
      · show 1 < 2 + (16 - p % 16)
        lia
  ·
    have hz : (SX x.t1).slot p = 0#64 := by rw [← hsl]; assumption
    have hnone : (SX x.t1).find x.h = none := by rw [hfind, hstop (XImg.not_other.mpr (.inl hz)), ite_eq_left hz]
    xcut .miss
    · refine ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hlok, hdi, hh, hnb, he, ?_, ?_,
        ⟨hS, hB, hM, hRb, hL, hrcx ▸ hT, h2⟩, hrs, hstk, hal⟩
      · rw [plain_small hs, SideGet.get_none hnone]
      · rfl
    · simp only [Cells, TowerCell, T1MCells, SideCells]
      rw [room72]
      rw [hrcx] at hm
      xsep hm
    · show 0 < if far then 1 else 2 + (16 - p % 16)
      split <;> lia
  ·
    have hnz := XGet.XB.ne_of_beq0 (v := x.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) (by assumption)
    have hl := XGet.XB.lo32_of_eq hdi hh (by assumption)
    rw [hsl] at hnz hl
    have hsome : (SX x.t1).find x.h = some p := by rw [hfind, hstop (XImg.not_other.mpr (.inr hl)), ite_eq_right hnz]
    have hv := SideGet.get_some hsome
    have hz0 : x.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32 = 0#64 := by assumption
    xcut .miss
    · refine ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hlok, hdi, hh, hnb, he, ?_, ?_,
        ⟨hS, hB, hM, hRb, hL, hrcx ▸ hT, h2⟩, hrs, hstk, hal⟩
      · rw [plain_small hs, hv, ← SideGet.hi32_val, ← hsl]
        have := congrArg BitVec.toNat hz0
        rw [BitVec.toNat_ushiftRight] at this
        simpa [Nat.shiftRight_eq_div_pow] using this
      · show (x.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat = 0
        rw [hz0]; rfl
    · simp only [Cells, TowerCell, T1MCells, SideCells]
      rw [room72]
      rw [hrcx] at hm
      xsep hm
    · show 0 < if far then 1 else 2 + (16 - p % 16)
      split <;> lia
  ·
    have hnz := XGet.XB.ne_of_beq0 (v := x.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) (by assumption)
    have hl := XGet.XB.lo32_of_eq hdi hh (by assumption)
    rw [hsl] at hnz hl
    have hsome : (SX x.t1).find x.h = some p := by rw [hfind, hstop (XImg.not_other.mpr (.inr hl)), ite_eq_right hnz]
    have hv := SideGet.get_some hsome
    have hnz0 := XGet.XB.ne_of_beq0 (v := x.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32) (by assumption)
    have hval : (x.t1.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat = plain x := by
      rw [plain_small hs, hv, ← SideGet.hi32_val, ← hsl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hne : plain x ≠ 0 := by
      rw [← hval]; intro h0; exact hnz0 (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
    xend
    refine tg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
    · rw [res_hit he hne]; exact hval
    · rw [hsp, h14, h15, hrcx] at hm
      simp only [Cells, TowerCell, T1MCells, SideCells]
      rw [room72]
      xsep hm

set_option maxHeartbeats 2000000 in
/-- The miss head `kr_type_get__miss`: outside a phase the answer is `0`; inside one `r9d` = 6 and the routine
TAIL JUMPS to `lm_get` (premise `hl`), so the answer is the phase memo's. -/
theorem r_miss {k : Nat} (hk : XInfixAt code k)
    (hl : ConLecheX86.Prove.Kept.LmGet.lmGetC.Meets 72 (Kraken.Labels.label! "lm_get")) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (typeGetC.Outcome 72 x R ra t) .miss := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hlok, hdi, hh, hnb, he, hp0, hrax, ⟨hS, hB, hM, hRb, hL, hT, h2⟩, hrs, hstk,
    hal⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hdi32 : s.regs.rdi.toBitVec.toNat % 2 ^ 32 = x.h := by rw [hdi]; exact Nat.mod_eq_of_lt hh
  simp only [Cells, TowerCell, T1MCells, SideCells]
  xrun hk
  ·
    have hN : BitVec.ofNat 64 x.n = 0#64 := by assumption
    xend
    refine tg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ?_ ?_
    · rw [res_zero he hp0 (ConLecheX86.Prove.Kept.TypeGet.n_eq hN (Nat.lt_trans hnb (by decide)))]; exact hrax
    · rw [hsp, h14, h15] at hm
      simp only [Cells, TowerCell, T1MCells, SideCells]
      xsep hm
  ·
    have hN : (BitVec.ofNat 64 x.n == 0#64) = false := by assumption
    have hres : res x = x.l.get 6 x.h := res_phase he hp0 (ConLecheX86.Prove.Kept.TypeGet.n_ne hN)
    refine exit_runs (fun m hm => ?_)
    refine hl.use (x := ⟨x.l, x.h, 6⟩)
      (R := ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us ∗
        (XCells s.regs.r14.toBitVec x.xt ∗ ((s.regs.r14.toBitVec + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗
        (((s.regs.r14.toBitVec + 536#64) ↦₆₄ BitVec.ofNat 64 x.n) ∗ ((s.regs.r14.toBitVec + 3888#64) ↦₃₂ BitVec.ofNat 32 x.n))) ∗ T1MCells s.regs.r14.toBitVec x.t1) ∗ R)
      (ra := ra) ?_ ?_ ?_ ?_ (fun st hst => Eventually.done _ (Or.inl ?_))
    · refine ConLecheX86.Prove.Kept.Tail.call_of_heap hal hdf (by decide) ?_
      simp only [ConLecheX86.Prove.Kept.LmGet.lmGetC_pre, T1MCells, SideCells]
      xsep hm
    · exact ⟨hlok, hdi32, rfl, show (6 : Nat) < 8 by decide⟩
    · exact ⟨hS, hL⟩
    · exact hstk
    · refine ConLecheX86.Prove.Kept.Tail.outcome_tail hst hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_
        (fun _ _ => trivial) (fun _ _ h => False.elim h)
      intro s''
      simp only [ConLecheX86.Prove.Kept.LmGet.lmGetC, typeGetC, Cells, TowerCell, T1MCells, SideCells]
      rw [← h14, ← h15, SepProp.sepConj_assoc]
      refine SepProp.pure_elim fun hr => ?_
      refine entails_trans ?_ (SepProp.pure_intro (hr.trans hres.symm))
      xent

theorem typeGet_meets_code {k : Nat} (hk : XInfixAt code k)
    (hx : XGet.xGetC.Meets 72 (Kraken.Labels.label! "kr_x_get"))
    (hl : ConLecheX86.Prove.Kept.LmGet.lmGetC.Meets 72 (Kraken.Labels.label! "lm_get"))
    (hfar : (KrFarX.farC 1536#64 1544#64).Meets 56 (Kraken.Labels.label! "kr_far_t1m")) :
    typeGetC.Meets 72 (Kraken.Labels.label! "kr_type_get") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk hx x R ra t | .probe p far => r_probe hk hfar x R ra t p far | .miss => r_miss hk hl x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk, hal⟩
    hmem

end ConLecheX86.F2.Prove.Kept.TypeGet
