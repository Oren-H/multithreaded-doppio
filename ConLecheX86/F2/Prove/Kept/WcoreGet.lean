import ConLecheX86.F2.Prove.Kept.TypeGet
import X86WP.Mech.Conseq

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.F2.Prove.Kept (SX smallU)

namespace ConLecheX86.F2.Prove.Kept.WcoreGet

def b0 : Program := ⸨prog|
kr_wcore_get:
  cmpb $0, 1240(%r14)
  jne kr_wcore_get__eager
  movzbl 0(%r15,%rdi,4), %eax
  subl $5, %eax
  cmpl $2, %eax
  jbe kr_wcore_get__t2m
  movl 20(%r15,%rdi,4), %eax
  testl %eax, %eax
  je kr_wcore_get__miss
  retq⸩

def b1 : Program := ⸨prog|
kr_wcore_get__miss:
  cmpq $0, 536(%r14)
  jne kr_wcore_get__phase
  retq⸩

def b2 : Program := ⸨prog|
kr_wcore_get__phase:
  movl $7, %r9d
  jmp lm_get⸩

def b3 : Program := ⸨prog|
kr_wcore_get__eager:
  movl $2, %esi
  jmp kr_x_get⸩

def b4 : Program := ⸨prog|
kr_wcore_get__t2m:
  pushq %rcx
  pushq %rdx
  movabsq $11400714819323198485, %rax
  imulq %rdi, %rax
  movzbl 1512(%r14), %ecx
  shrq %cl, %rax
  andq $-8, %rax
  movq 1496(%r14), %rcx⸩

def b5 : Program := ⸨prog|
kr_wcore_get__probe:
  movq (%rcx,%rax), %rdx
  testq %rdx, %rdx
  je kr_wcore_get__t2miss
  cmpl %edi, %edx
  je kr_wcore_get__hit
  addq $8, %rax
  andq 1504(%r14), %rax
  jmp kr_wcore_get__probe⸩

def b6 : Program := ⸨prog|
kr_wcore_get__hit:
  shrq $32, %rdx
  movl %edx, %eax
  popq %rdx
  popq %rcx
  testl %eax, %eax
  je kr_wcore_get__miss
  retq⸩

def b7 : Program := ⸨prog|
kr_wcore_get__t2miss:
  popq %rdx
  popq %rcx
  xorl %eax, %eax
  jmp kr_wcore_get__miss⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.kr_wcore_get := by rfl

/-- The ghost values of a call: the arena units, T2M's image, the X-map image, the tower, the key, the overlay
count `S_OVL_N`, and the T15 image. -/
structure Args where
  us : List (BitVec 32)
  t2 : SideImg
  xt : XImg
  e : Bool
  h : Nat
  n : Nat
  l : LImg

/-- **The plain tower's read**: T2M's answer for a 12-byte node, unit `h + 5` for any other (`0` = miss). -/
def plain (x : Args) : Nat := if smallU x.us x.h then x.t2.get x.h else (x.us.getD (x.h + 5) 0#32).toNat

def res (x : Args) : Nat :=
  if x.e then XGet.ans ⟨x.xt, true, 2, x.h, x.n, x.l⟩
  else if plain x ≠ 0 then plain x
  else if x.n = 0 then 0 else x.l.get 7 x.h

/-- The cells of a call: the arena units, the X-map's cells and the tower flag, the `S_OVL_N` word, T15's cells
and the generation cell, and T2M's cells. -/
def Cells (S B : BitVec 64) (x : Args) : SepProp :=
  X86WP.Heap.pointsToWords32 B x.us ∗ (XCells S x.xt ∗ TowerCell S x.e) ∗ ((S + 536#64) ↦₆₄ BitVec.ofNat 64 x.n) ∗
    (LCells S x.l ∗ ((S + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)) ∗ T2MCells S x.t2

variable [XHost]

def wcoreGetC : Contract Args where
  pre x t := Cells t.regs.r14.toBitVec t.regs.r15.toBitVec x
  args x t := t.regs.rdi.toBitVec.toNat = x.h ∧ x.h + 2 < x.us.length ∧
    (smallU x.us x.h = false → x.h + 5 < x.us.length) ∧ x.us.length ≤ 2 ^ 32 ∧ XOK x.xt ∧
    x.n < 2 ^ 64 ∧ LOK x.l ∧ SideOK x.t2
  post x t s := ⌜s.regs.rax.toBitVec.toNat = res x⌝ ∗ Cells t.regs.r14.toBitVec t.regs.r15.toBitVec x
  acc x t := RdOK t.regs.r14.toBitVec 4096 ∧ RdOK t.regs.r15.toBitVec (4 * x.us.length) ∧
    RdOK x.xt.mbase (8 * x.xt.slots.length) ∧ RdOK x.xt.rbase (8 * x.xt.recs.length) ∧
    RdOK x.l.base (8 * x.l.ws.length) ∧ RdOK x.t2.base (8 * x.t2.slots.length)

theorem wcoreGetC_pre (x : Args) (t : MachineData) :
    wcoreGetC.pre x t = Cells t.regs.r14.toBitVec t.regs.r15.toBitVec x := rfl

/-! ## The answer on each path -/

omit [XHost] in
theorem res_eager {x : Args} (he : x.e = true) : res x = XGet.ans ⟨x.xt, true, 2, x.h, x.n, x.l⟩ := by
  simp only [res, he, ↓reduceIte]

omit [XHost] in
theorem res_hit {x : Args} (he : x.e = false) (hv : plain x ≠ 0) : res x = plain x := by
  simp only [res, he, Bool.false_eq_true, ↓reduceIte, ne_eq, hv, not_false_eq_true]

omit [XHost] in
theorem res_zero {x : Args} (he : x.e = false) (hv : plain x = 0) (hn : x.n = 0) : res x = 0 := by
  simp only [res, he, Bool.false_eq_true, ↓reduceIte, hv, ne_eq, not_true_eq_false, hn]

omit [XHost] in
theorem res_phase {x : Args} (he : x.e = false) (hv : plain x = 0) (hn : x.n ≠ 0) : res x = x.l.get 7 x.h := by
  simp only [res, he, Bool.false_eq_true, ↓reduceIte, hv, ne_eq, not_true_eq_false, hn]

omit [XHost] in
theorem plain_big {x : Args} (hs : smallU x.us x.h = false) : plain x = (x.us.getD (x.h + 5) 0#32).toNat := by
  simp only [plain, hs, Bool.false_eq_true, ↓reduceIte]

omit [XHost] in
theorem plain_small {x : Args} (hs : smallU x.us x.h = true) : plain x = x.t2.get x.h := by
  simp only [plain, hs, ↓reduceIte]

/-! ## The stack -/

omit [XHost] in
/-- The two pushed cells are the reservation's 16 bytes. -/
theorem cells16 (a v w : BitVec 64) : (a ↦₆₄ v) ∗ ((a + 8#64) ↦₆₄ w) ⊢ memRegion a 16 := by
  rw [show (16 : Nat) = 8 + 8 from rfl, memRegion_split a 8 8 (by decide)]
  exact SepProp.sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _)

omit [XHost] in
theorem region16 (r : BitVec 64) :
    memRegion (r - BitVec.ofNat 64 16) 16 = memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
  rw [show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide),
    show r - BitVec.ofNat 64 (8 + 8) + BitVec.ofNat 64 8 = r - 8#64 by bv_omega]

omit [XHost] in
theorem rsp_eq {a r : UInt64} (h : a.toBitVec = r.toBitVec) : a = r := by
  first | exact UInt64.toBitVec_inj.mp h | exact UInt64.toBitVec.inj h

omit [XHost] in
/-- The memo as `shrq $32, %rdx; movl %edx, %eax` leaves it: the high half of the slot. -/
theorem hi_val (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32))).toNat = w.toNat / 2 ^ 32 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := w.isLt
  omega

/-! ## The region -/

inductive Cut | entry | probe (d : Nat) (c dx : BitVec 64) | miss

/-- What holds at the probe head after `d` probes of T2M: `rsp` 16 below the entry's, the entry's stack facts. -/
def ProbeRegs (x : Args) (t : MachineData) (d : Nat) (s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 16#64 ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  XOK x.xt ∧ LOK x.l ∧ SideOK x.t2 ∧ s.regs.rdi.toBitVec.toNat = x.h ∧ x.h < 2 ^ 32 ∧ x.n < 2 ^ 64 ∧
  x.e = false ∧ smallU x.us x.h = true ∧
  s.regs.rcx.toBitVec = x.t2.base ∧
  s.regs.rax.toBitVec.toNat = 8 * (SX x.t2).walk ((SX x.t2).home x.h) d ∧ d < (SX x.t2).n ∧
  (SX x.t2).findAux x.h ((SX x.t2).n - d) d = (SX x.t2).find x.h ∧
  (∀ e, e < d → (SX x.t2).slot ((SX x.t2).walk ((SX x.t2).home x.h) e) ≠ 0#64) ∧
  wcoreGetC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8 ∧ RdOK (s.regs.rsp.toBitVec + 8#64) 8 ∧
  RdOK (s.regs.rsp.toBitVec + 16#64) 8 ∧ StackAt 16 t.regs.rsp.toBitVec ∧ t.regs.rsp.toBitVec.toNat % 16 = 8

/-- What holds at the miss head (`kr_wcore_get__miss`): the plain read is `0`, and so is `rax`. -/
def MissRegs (x : Args) (t : MachineData) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  LOK x.l ∧ s.regs.rdi.toBitVec.toNat = x.h ∧ x.h < 2 ^ 32 ∧ x.n < 2 ^ 64 ∧
  x.e = false ∧ plain x = 0 ∧ s.regs.rax.toBitVec.toNat = 0 ∧
  wcoreGetC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8 ∧ StackOK 16 s ∧ Kraken.X64.Stack.EntryAligned s

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "kr_wcore_get" | .probe _ _ _ => "kr_wcore_get__probe" | .miss => "kr_wcore_get__miss"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        wcoreGetC.args x s ∧ wcoreGetC.acc x s ∧ StackOK 16 s ∧ Kraken.X64.Stack.EntryAligned s
    | .probe d _ _ => ProbeRegs x t d
    | .miss => MissRegs x t
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 16) 16 ∗ (wcoreGetC.pre x t.noMem ∗ R))
    | .probe _ c dx => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 16#64) ↦₆₄ ra.toBitVec) ∗
        (((s.regs.rsp.toBitVec + 8#64) ↦₆₄ c) ∗ (s.regs.rsp.toBitVec ↦₆₄ dx)) ∗
        (Cells s.regs.r14.toBitVec s.regs.r15.toBitVec x ∗ R))
    | .miss => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 16) 16 ∗
        (Cells s.regs.r14.toBitVec s.regs.r15.toBitVec x ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .probe d _ _ => fun _ => (SX x.t2).n - d
    | .miss => fun _ => 0

/-- A return: what the contract's outcome asks, from the result and the memory. -/
theorem wg_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec.toNat = res x)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 16 ∗
      (Cells t.regs.r14.toBitVec t.regs.r15.toBitVec x ∗ R)) :
    wcoreGetC.Outcome 16 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by decide)
  simp only [wcoreGetC]
  refine SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono_left ?_))) hm
  exact SepProp.pure_intro hres

/-- `wg_ret` with the reservation as the two cells `pushq %rcx; pushq %rdx` left. -/
theorem wg_ret2 {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {a b : BitVec 64}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec.toNat = res x)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (((t.regs.rsp.toBitVec - 16#64) ↦₆₄ a) ∗ ((t.regs.rsp.toBitVec - 16#64 + 8#64) ↦₆₄ b)) ∗
      (Cells t.regs.r14.toBitVec t.regs.r15.toBitVec x ∗ R)) :
    wcoreGetC.Outcome 16 x R ra t ⟨st, ra⟩ :=
  wg_ret hrsp hdf hsaved hkept hres
    (SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left (cells16 _ _ _))) hm)

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k)
    (hx : XGet.xGetC.Meets 0 (Kraken.Labels.label! "kr_x_get"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (wcoreGetC.Outcome 16 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hlen, hbig, hcap, hxok, hn, hlok, hsok⟩, ⟨hS, hB, hM, hRb, hL, hT⟩,
    hstk, hal⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [wcoreGetC_pre]
  simp only [Cells, TowerCell, T2MCells, SideCells]
  rw [← h14, ← h15, region16]
  have hrs : RdOK s.regs.rsp.toBitVec 8 := hstk.ret (by decide)
  have hstk0 := hstk
  obtain ⟨hsr, hsw⟩ := hstk
  have hj0 : s.regs.rdi.toBitVec.toNat < x.us.length := by omega
  have hpow : (SX x.t2).n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hsok.lg_le
  rcases Bool.eq_false_or_eq_true (smallU x.us x.h) with hs0 | hs0
  · have htag : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32)) -
        5#32) = false := by rw [ConLecheX86.F2.Prove.Kept.TypeGet.tag_ult, hdi, hs0]; rfl
    xrun hk
    ·
      simp only [htag, Bool.false_eq_true] at *
    ·
      have he := XGet.XB.e_true (by assumption)
      have hres : res x = XGet.ans ⟨x.xt, x.e, 2, x.h, x.n, x.l⟩ := by rw [res_eager he, he]
      have hx16 := Contract.Meets.mono_room hx (d' := 16) (by decide) (by decide)
      refine exit_runs (fun m hm => ?_)
      refine hx16.use (x := ⟨x.xt, x.e, 2, x.h, x.n, x.l⟩)
        (R := (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us ∗ T2MCells s.regs.r14.toBitVec x.t2) ∗ R)
        (ra := ra) ?_ ?_ ?_ ?_ (fun st hst => Eventually.done _ (Or.inl ?_))
      · refine ConLecheX86.Prove.Kept.Tail.call_of_heap hal hdf (by decide) ?_
        simp only [XGet.xGetC_pre, XGet.cells, XGet.OvlNCell, TowerCell, T2MCells, SideCells, region16]
        xsep hm
      · exact ⟨hxok, hlok, hdi, by show x.h < 2 ^ 32; omega, rfl, hn⟩
      · exact ⟨hS, hM, hRb, hL⟩
      · exact hstk0
      · refine ConLecheX86.Prove.Kept.Tail.outcome_tail hst hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_
          (fun _ _ => trivial) (fun _ _ h => False.elim h)
        intro s''
        simp only [XGet.xGetC, XGet.cells, XGet.OvlNCell, wcoreGetC, Cells, TowerCell, T2MCells, SideCells]
        rw [← h14, ← h15, SepProp.sepConj_assoc]
        refine SepProp.pure_elim fun hr => ?_
        refine entails_trans ?_ (SepProp.pure_intro (hr.trans hres.symm))
        xent
    ·
      have he := XGet.XB.e_false (by assumption)
      have hu : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32)) -
        5#32) = false := by assumption
      rw [ConLecheX86.F2.Prove.Kept.TypeGet.tag_ult, hdi] at hu
      have hs : smallU x.us x.h = true := by simpa using hu
      have hr0 := XGet.XB.rax0 (SX x.t2) hdi hsok.lg_pos hsok.lg_le
      have hf0 : (SX x.t2).findAux x.h ((SX x.t2).n - 0) 0 = (SX x.t2).find x.h := by rw [Nat.sub_zero]; rfl
      have hq16 : RdOK (s.regs.rsp.toBitVec - 16#64) 8 := hstk0.rd (by decide) (j := 16) (by decide) (by decide)
      have hq8 : RdOK (s.regs.rsp.toBitVec - 16#64 + 8#64) 8 := by
        rw [show s.regs.rsp.toBitVec - 16#64 + 8#64 = s.regs.rsp.toBitVec - BitVec.ofNat 64 8 by bv_omega]
        exact hstk0.rd (by decide) (j := 8) (by decide) (by decide)
      have hq0 : RdOK (s.regs.rsp.toBitVec - 16#64 + 16#64) 8 := by rw [BitVec.sub_add_cancel]; exact hrs
      xcut (.probe 0 s.regs.rcx.toBitVec s.regs.rdx.toBitVec)
      · exact ⟨by show s.regs.rsp.toBitVec - 16#64 = _; rw [hsp], ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hxok,
          hlok, hsok, hdi, by omega, hn, he, hs, rfl, hr0, Nat.two_pow_pos _, hf0,
          fun e he => absurd he (Nat.not_lt_zero e), ⟨hS, hB, hM, hRb, hL, hT⟩, hq16, hq8, hq0,
          by rw [← hsp]; exact hstk0, by rw [← hsp]; exact hal⟩
      · simp only [Cells, TowerCell, T2MCells, SideCells]
        xsep hm
      · show (SX x.t2).n - 0 < 2 ^ 64
        omega
  have hj5 : s.regs.rdi.toBitVec.toNat + 5 < x.us.length := by have := hbig hs0; omega
  xrun hk
  ·
    have he := XGet.XB.e_false (by assumption)
    have hu : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32)) -
      5#32) = true := by assumption
    rw [ConLecheX86.F2.Prove.Kept.TypeGet.tag_ult, hdi] at hu
    have hs : smallU x.us x.h = false := by simpa using hu
    have hz : x.us.getD (s.regs.rdi.toBitVec.toNat + 5) 0#32 = 0#32 := by assumption
    rw [hdi] at hz
    xcut .miss
    · refine ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hlok, hdi, by omega, hn, he, ?_, ?_,
        ⟨hS, hB, hM, hRb, hL, hT⟩, hrs, hstk0, hal⟩
      · rw [plain_big hs, hz]; rfl
      · show (BitVec.setWidth 64 (x.us.getD (s.regs.rdi.toBitVec.toNat + 5) 0#32)).toNat = 0
        rw [hdi, hz]; rfl
    · simp only [Cells, TowerCell, T2MCells, SideCells, region16]; xsep hm
  ·
    have he := XGet.XB.e_false (by assumption)
    have hu : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32)) -
      5#32) = true := by assumption
    rw [ConLecheX86.F2.Prove.Kept.TypeGet.tag_ult, hdi] at hu
    have hs : smallU x.us x.h = false := by simpa using hu
    have hnz : (x.us.getD (s.regs.rdi.toBitVec.toNat + 5) 0#32 == 0#32) = false := by assumption
    rw [hdi] at hnz
    have hne : plain x ≠ 0 := by
      rw [plain_big hs]; intro h0
      have : x.us.getD (x.h + 5) 0#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
      rw [this] at hnz; exact absurd hnz (by decide)
    xend
    refine wg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ?_ ?_
    · rw [res_hit he hne, plain_big hs]
      show (BitVec.setWidth 64 (x.us.getD (s.regs.rdi.toBitVec.toNat + 5) 0#32)).toNat = _
      rw [hdi, BitVec.toNat_setWidth]
      have := (x.us.getD (x.h + 5) 0#32).isLt
      omega
    · rw [hsp, h14, h15] at hm; simp only [Cells, TowerCell, T2MCells, SideCells, region16]; xsep hm
  ·
    have he := XGet.XB.e_true (by assumption)
    have hres : res x = XGet.ans ⟨x.xt, x.e, 2, x.h, x.n, x.l⟩ := by rw [res_eager he, he]
    have hx16 := Contract.Meets.mono_room hx (d' := 16) (by decide) (by decide)
    refine exit_runs (fun m hm => ?_)
    refine hx16.use (x := ⟨x.xt, x.e, 2, x.h, x.n, x.l⟩)
      (R := (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us ∗ T2MCells s.regs.r14.toBitVec x.t2) ∗ R)
      (ra := ra) ?_ ?_ ?_ ?_ (fun st hst => Eventually.done _ (Or.inl ?_))
    · refine ConLecheX86.Prove.Kept.Tail.call_of_heap hal hdf (by decide) ?_
      simp only [XGet.xGetC_pre, XGet.cells, XGet.OvlNCell, TowerCell, T2MCells, SideCells, region16]
      xsep hm
    · exact ⟨hxok, hlok, hdi, by show x.h < 2 ^ 32; omega, rfl, hn⟩
    · exact ⟨hS, hM, hRb, hL⟩
    · exact hstk0
    · refine ConLecheX86.Prove.Kept.Tail.outcome_tail hst hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_
        (fun _ _ => trivial) (fun _ _ h => False.elim h)
      intro s''
      simp only [XGet.xGetC, XGet.cells, XGet.OvlNCell, wcoreGetC, Cells, TowerCell, T2MCells, SideCells]
      rw [← h14, ← h15, SepProp.sepConj_assoc]
      refine SepProp.pure_elim fun hr => ?_
      refine entails_trans ?_ (SepProp.pure_intro (hr.trans hres.symm))
      xent
  ·
    have hu : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32)) -
      5#32) = false := by assumption
    rw [ConLecheX86.F2.Prove.Kept.TypeGet.tag_ult, hdi, hs0] at hu
    exact absurd hu (by decide)

set_option maxHeartbeats 4000000 in
theorem r_probe {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) (c dx : BitVec 64) :
    (cuts x R ra t).Region (wcoreGetC.Outcome 16 x R ra t) (.probe d c dx) := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hxok, hlok, hsok, hdi, hh, hnb, he, hs, hrcx, hrax, hd, hfind, hprev,
    ⟨hS, hB, hM, hRb, hL, hT⟩, hq16, hq8, hq0, hstkT, halT⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [Cells, TowerCell, T2MCells, SideCells]
  rw [← hrcx]
  rw [← hrcx] at hT
  have hwl' : (SX x.t2).walk ((SX x.t2).home x.h) d < (SX x.t2).n := XGet.XL.walk_lt _ _ _
  have hwl : (SX x.t2).walk ((SX x.t2).home x.h) d < x.t2.slots.length := by rw [hsok.len]; exact hwl'
  have hi : s.regs.rax.toBitVec.toNat / 8 = (SX x.t2).walk ((SX x.t2).home x.h) d := by omega
  have hnd : (SX x.t2).n - d = ((SX x.t2).n - (d + 1)) + 1 := by omega
  have hsl : x.t2.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 =
      (SX x.t2).slot ((SX x.t2).walk ((SX x.t2).home x.h) d) := by
    rw [hi]; rfl
  have hpow : (SX x.t2).n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hsok.lg_le
  xrun hk
  ·
    have hnz := XGet.XB.ne_of_beq0 (v := x.t2.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) (by assumption)
    have hne := XGet.XB.lo32_of_ne hdi hh (by assumption)
    rw [hsl] at hnz hne
    have hd1 : d + 1 < (SX x.t2).n := by
      refine Nat.lt_of_not_le fun hc => ?_
      obtain ⟨de, hde, hz⟩ := SP.exists_empty hsok ((SX x.t2).home x.h)
      rcases Nat.lt_or_ge de d with h | h
      · exact hprev de h hz
      · have : de = d := by omega
        subst this; exact hnz hz
    xcut (.probe (d + 1) c dx)
    · refine ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hxok, hlok, hsok, hdi, hh, hnb, he, hs, hrcx, ?_,
        hd1, ?_, ?_, ⟨hS, hB, hM, hRb, hL, hrcx ▸ hT⟩, hq16, hq8, hq0, hstkT, halT⟩
      · show ((s.regs.rax.toBitVec + 8#64) &&& BitVec.ofNat 64 (((SX x.t2).n - 1) * 8)).toNat =
          8 * (SX x.t2).walk ((SX x.t2).home x.h) (d + 1)
        rw [XGet.XB.wrap8 (SX x.t2) hrax hwl' hsok.lg_le, XGet.XL.walk_succ]
      · rw [← hfind, hnd, XGet.XL.findAux_next (SX x.t2) hnz hne]
      · intro e he
        rcases Nat.lt_or_ge e d with h | h
        · exact hprev e h
        · have : e = d := by omega
          subst this; exact hnz
    · simp only [Cells, TowerCell, T2MCells, SideCells]
      rw [hrcx] at hm
      xsep hm
    · show (SX x.t2).n - (d + 1) < (SX x.t2).n - d
      omega
  ·
    have hz : (SX x.t2).slot ((SX x.t2).walk ((SX x.t2).home x.h) d) = 0#64 := by rw [← hsl]; assumption
    have hnone : (SX x.t2).find x.h = none := by rw [← hfind, hnd, XGet.XL.findAux_miss (SX x.t2) hz]
    xcut .miss
    · refine ⟨?_, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hlok,
        hdi, hh, hnb, he, ?_, rfl, ⟨hS, hB, hM, hRb, hL, hrcx ▸ hT⟩, hq0, ?_, ?_⟩
      · apply rsp_eq
        show s.regs.rsp.toBitVec + 16#64 = _
        rw [hsp, BitVec.sub_add_cancel]
      · rw [plain_small hs, SideGet.get_none hnone]
      · show StackAt 16 (s.regs.rsp.toBitVec + 16#64)
        rw [hsp, BitVec.sub_add_cancel]; exact hstkT
      · show (s.regs.rsp.toBitVec + 16#64).toNat % 16 = 8
        rw [hsp, BitVec.sub_add_cancel]; exact halT
    · simp only [Cells, TowerCell, T2MCells, SideCells]
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left (cells16 _ dx c))) ?_
      rw [hrcx] at hm
      xsep hm
    · show 0 < (SX x.t2).n - d
      omega
  ·
    have hnz := XGet.XB.ne_of_beq0 (v := x.t2.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) (by assumption)
    have hl := XGet.XB.lo32_of_eq hdi hh (by assumption)
    rw [hsl] at hnz hl
    have hsome : (SX x.t2).find x.h = some ((SX x.t2).walk ((SX x.t2).home x.h) d) := by
      rw [← hfind, hnd, XGet.XL.findAux_hit (SX x.t2) hnz hl]
    have hv := SideGet.get_some hsome
    have hz0 : BitVec.setWidth 32 (x.t2.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32) = 0#32 := by
      assumption
    have hval : (BitVec.setWidth 64 (BitVec.setWidth 32
        (x.t2.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32))).toNat = plain x := by
      rw [plain_small hs, hv, ← SideGet.hi32_val, ← hsl, hi_val]
    xcut .miss
    · refine ⟨?_, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hlok,
        hdi, hh, hnb, he, ?_, ?_, ⟨hS, hB, hM, hRb, hL, hrcx ▸ hT⟩, hq0, ?_, ?_⟩
      · apply rsp_eq
        show s.regs.rsp.toBitVec + 16#64 = _
        rw [hsp, BitVec.sub_add_cancel]
      · rw [← hval, hz0]; rfl
      · show (BitVec.setWidth 64 (BitVec.setWidth 32
          (x.t2.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32))).toNat = 0
        rw [hz0]; rfl
      · show StackAt 16 (s.regs.rsp.toBitVec + 16#64)
        rw [hsp, BitVec.sub_add_cancel]; exact hstkT
      · show (s.regs.rsp.toBitVec + 16#64).toNat % 16 = 8
        rw [hsp, BitVec.sub_add_cancel]; exact halT
    · simp only [Cells, TowerCell, T2MCells, SideCells]
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left (cells16 _ dx c))) ?_
      rw [hrcx] at hm
      xsep hm
    · show 0 < (SX x.t2).n - d
      omega
  ·
    have hnz := XGet.XB.ne_of_beq0 (v := x.t2.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) (by assumption)
    have hl := XGet.XB.lo32_of_eq hdi hh (by assumption)
    rw [hsl] at hnz hl
    have hsome : (SX x.t2).find x.h = some ((SX x.t2).walk ((SX x.t2).home x.h) d) := by
      rw [← hfind, hnd, XGet.XL.findAux_hit (SX x.t2) hnz hl]
    have hv := SideGet.get_some hsome
    have hnz0 : (BitVec.setWidth 32 (x.t2.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32) == 0#32) =
      false := by assumption
    have hval : (BitVec.setWidth 64 (BitVec.setWidth 32
        (x.t2.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32))).toNat = plain x := by
      rw [plain_small hs, hv, ← SideGet.hi32_val, ← hsl, hi_val]
    have hne : plain x ≠ 0 := by
      rw [← hval]; intro h0
      have : BitVec.setWidth 32 (x.t2.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32) = 0#32 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth] at h0
        rw [BitVec.toNat_zero]
        have := (BitVec.setWidth 32 (x.t2.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32)).isLt
        omega
      rw [this] at hnz0; exact absurd hnz0 (by decide)
    xend
    refine wg_ret2 (a := dx) (b := c)
      (by show s.regs.rsp.toBitVec + 24#64 = _; rw [hsp]; bv_omega) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ?_ ?_
    · rw [res_hit he hne]; exact hval
    · rw [hsp, h14, h15, hrcx, BitVec.sub_add_cancel] at hm
      simp only [Cells, TowerCell, T2MCells, SideCells]
      xsep hm

set_option maxHeartbeats 2000000 in
/-- The miss head `kr_wcore_get__miss`: outside a phase the answer is `0`; inside one `r9d` = 7 and the routine
TAIL JUMPS to `lm_get` (premise `hl`, raised to the reservation 16), so the answer is the phase memo's. -/
theorem r_miss {k : Nat} (hk : XInfixAt code k)
    (hl : ConLecheX86.Prove.Kept.LmGet.lmGetC.Meets 0 (Kraken.Labels.label! "lm_get")) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (wcoreGetC.Outcome 16 x R ra t) .miss := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hlok, hdi, hh, hnb, he, hp0, hrax, ⟨hS, hB, hM, hRb, hL, hT⟩, hrs, hstk,
    hal⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hdi32 : s.regs.rdi.toBitVec.toNat % 2 ^ 32 = x.h := by rw [hdi]; exact Nat.mod_eq_of_lt hh
  simp only [Cells, TowerCell, T2MCells, SideCells]
  xrun hk
  ·
    have hN : BitVec.ofNat 64 x.n = 0#64 := by assumption
    xend
    refine wg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ?_ ?_
    · rw [res_zero he hp0 (ConLecheX86.Prove.Kept.TypeGet.n_eq hN hnb)]; exact hrax
    · rw [hsp, h14, h15] at hm
      simp only [Cells, TowerCell, T2MCells, SideCells]
      xsep hm
  ·
    have hN : (BitVec.ofNat 64 x.n == 0#64) = false := by assumption
    have hres : res x = x.l.get 7 x.h := res_phase he hp0 (ConLecheX86.Prove.Kept.TypeGet.n_ne hN)
    have hl16 := Contract.Meets.mono_room hl (d' := 16) (by decide) (by decide)
    refine exit_runs (fun m hm => ?_)
    refine hl16.use (x := ⟨x.l, x.h, 7⟩)
      (R := ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us ∗
        (XCells s.regs.r14.toBitVec x.xt ∗ ((s.regs.r14.toBitVec + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗
        ((s.regs.r14.toBitVec + 536#64) ↦₆₄ BitVec.ofNat 64 x.n)) ∗ T2MCells s.regs.r14.toBitVec x.t2) ∗ R)
      (ra := ra) ?_ ?_ ?_ ?_ (fun st hst => Eventually.done _ (Or.inl ?_))
    · refine ConLecheX86.Prove.Kept.Tail.call_of_heap hal hdf (by decide) ?_
      simp only [ConLecheX86.Prove.Kept.LmGet.lmGetC_pre, T2MCells, SideCells]
      xsep hm
    · exact ⟨hlok, hdi32, rfl, show (7 : Nat) < 8 by decide⟩
    · exact ⟨hS, hL⟩
    · exact hstk
    · refine ConLecheX86.Prove.Kept.Tail.outcome_tail hst hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_
        (fun _ _ => trivial) (fun _ _ h => False.elim h)
      intro s''
      simp only [ConLecheX86.Prove.Kept.LmGet.lmGetC, wcoreGetC, Cells, TowerCell, T2MCells, SideCells]
      rw [← h14, ← h15, SepProp.sepConj_assoc]
      refine SepProp.pure_elim fun hr => ?_
      refine entails_trans ?_ (SepProp.pure_intro (hr.trans hres.symm))
      xent

theorem wcoreGet_meets_code {k : Nat} (hk : XInfixAt code k)
    (hx : XGet.xGetC.Meets 0 (Kraken.Labels.label! "kr_x_get"))
    (hl : ConLecheX86.Prove.Kept.LmGet.lmGetC.Meets 0 (Kraken.Labels.label! "lm_get")) :
    wcoreGetC.Meets 16 (Kraken.Labels.label! "kr_wcore_get") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk hx x R ra t | .probe d c dx => r_probe hk x R ra t d c dx
         | .miss => r_miss hk hl x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk, hal⟩
    hmem

theorem kr_wcore_get_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.kr_wcore_get k)
    (hx : XGet.xGetC.Meets 0 (Kraken.Labels.label! "kr_x_get"))
    (hl : ConLecheX86.Prove.Kept.LmGet.lmGetC.Meets 0 (Kraken.Labels.label! "lm_get")) :
    wcoreGetC.Meets 16 (Kraken.Labels.label! "kr_wcore_get") :=
  wcoreGet_meets_code (code_eq_text ▸ hk) hx hl

end ConLecheX86.F2.Prove.Kept.WcoreGet
