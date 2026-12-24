import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser
import ConLecheX86.Prove.F9.PinsB.Iface
import ConLecheX86.Prove.F9.PinCrecSpec
import ConLecheX86.Prove.F9.PinCvLink
import ConLecheX86.Prove.F9.PinsB.Forms

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.F9.Decl (giveUpAt_of any_frame any_absorb wpS_open1)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.Prove.F9.PinsB.StdAxiom

def b0 : Program := ⸨prog|
std_axiom_ok:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp
  movq %rdx, %r12
  cmpl 8376(%r14), %ebx
  je std_axiom_ok__propext
  cmpl 8380(%r14), %ebx
  je std_axiom_ok__choice
  jmp std_axiom_ok__no⸩

def b1 : Program := ⸨prog|
std_axiom_ok__propext:
  movl 8192(%r14), %edi
  callq env_find
  testq %rax, %rax
  je std_axiom_ok__no
  movl 8384(%r14), %edi
  leaq 12288(%r14), %rsi
  movl $4, %edx
  xorl %ecx, %ecx
  callq pin_crec_ok
  testl %eax, %eax
  je std_axiom_ok__no
  movl 8388(%r14), %edi
  leaq 12416(%r14), %rsi
  movl $5, %edx
  movabsq $8589934594, %rcx
  callq pin_crec_ok
  testl %eax, %eax
  je std_axiom_ok__no
  movl 8392(%r14), %edi
  leaq 12544(%r14), %rsi
  movl $6, %edx
  movabsq $17179869188, %rcx
  callq pin_crec_ok
  testl %eax, %eax
  je std_axiom_ok__no
  leaq 12672(%r14), %rcx
  jmp std_axiom_ok__cv⸩

def b2 : Program := ⸨prog|
std_axiom_ok__choice:
  movl 8396(%r14), %edi
  leaq 12800(%r14), %rsi
  movl $4, %edx
  xorl %ecx, %ecx
  callq pin_crec_ok
  testl %eax, %eax
  je std_axiom_ok__no
  movl 8400(%r14), %edi
  leaq 12928(%r14), %rsi
  movl $5, %edx
  movabsq $4294967297, %rcx
  callq pin_crec_ok
  testl %eax, %eax
  je std_axiom_ok__no
  movl 8404(%r14), %edi
  leaq 13056(%r14), %rsi
  movl $6, %edx
  movabsq $12884901891, %rcx
  callq pin_crec_ok
  testl %eax, %eax
  je std_axiom_ok__no
  leaq 13184(%r14), %rcx⸩

def b3 : Program := ⸨prog|
std_axiom_ok__cv:
  movq %rbx, %rdi
  movq %rbp, %rsi
  movq %r12, %rdx
  popq %r12
  popq %rbp
  popq %rbx
  jmp pin_cv_ok⸩

def b4 : Program := ⸨prog|
std_axiom_ok__no:
  xorl %eax, %eax
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

/-! ## The pinned records the code passes (M6's ghost table, read by the kernel) -/

/-- The common slots of a pinned record on values (`PinRecAt` before the store): the name at `b + 1`, the type at
`b + 2`, the count of level-parameter names at `b + 3`, the names from `b + 4`. -/
def PinG (b : Nat) (cv : ConstantVal) : Prop :=
  gN gH (b + 1) = some cv.name ∧ gE gH (b + 2) = some cv.type ∧ gR gH (b + 3) = some cv.levelParams.length ∧
    (List.range cv.levelParams.length).map (fun j => gN gH (b + 4 + j)) = cv.levelParams.map some

instance (b : Nat) (cv : ConstantVal) : Decidable (PinG b cv) := by unfold PinG; infer_instance

/-- **The eight pin records of `std_axiom_ok`** (R0 `S_BIH` + 4 · slot: records 28 .. 35 at slots 1024 .. 1248):
`Iff`, `Iff.intro`, `Iff.rec`, the axiom `propext`, `Nonempty`, `Nonempty.intro`, `Nonempty.rec`, the axiom
`Classical.choice`. The six inductive-family records read as constants (M6's `recG`) whose value is the pin's; the
two axiom records (kind 5, which `recG` does not read) hold the pin's common slots. One kernel evaluation of the
ghost run of the pinned table. -/
theorem std_pins :
    (recG gH 1024).map ConstantInfo.toConstantVal = some iffA.toConstantVal ∧
    (recG gH 1056).map ConstantInfo.toConstantVal = some iffIntroA.toConstantVal ∧
    (recG gH 1088).map ConstantInfo.toConstantVal = some iffRecA.toConstantVal ∧
    PinG 1120 propextA ∧
    (recG gH 1152).map ConstantInfo.toConstantVal = some nonemptyA.toConstantVal ∧
    (recG gH 1184).map ConstantInfo.toConstantVal = some nonemptyIntroA.toConstantVal ∧
    (recG gH 1216).map ConstantInfo.toConstantVal = some nonemptyRecA.toConstantVal ∧
    PinG 1248 choiceA := by
  decide +kernel

/-- The constant a pinned record reads as (M6's `recG`; a dummy where it reads none). -/
@[irreducible] def ciAt (b : Nat) : ConstantInfo := (recG gH b).getD (.axiomInfo ⟨.anonymous, [], .bvar 0⟩)

/-- A record that reads as a constant with the value `v` reads as `ciAt b`. -/
theorem ciAt_of {b : Nat} {v : ConstantVal} (h : (recG gH b).map ConstantInfo.toConstantVal = some v) :
    recG gH b = some (ciAt b) ∧ (ciAt b).toConstantVal = v := by
  unfold ciAt
  revert h
  cases recG gH b with
  | none => intro h; cases h
  | some c => intro h; exact ⟨rfl, Option.some.inj h⟩

/-- The record reads, and its type holds no variable. -/
theorem ciAt_closed {b : Nat} {v : ConstantVal} (h : (recG gH b).map ConstantInfo.toConstantVal = some v)
    (hv : v.type.hasFvar = false := by rfl) : recG gH b = some (ciAt b) ∧ (ciAt b).toConstantVal.type.hasFvar = false :=
  ⟨(ciAt_of h).1, by rw [(ciAt_of h).2]; exact hv⟩

/-- Under the pin view, a record whose common slots are the pin's is in the H area. -/
theorem PinG.recAt {st : Store} {hs : List (BitVec 32)} (h : PinsOK st hs) {b : Nat} {cv : ConstantVal}
    (hg : PinG b cv) (hv : cv.type.hasFvar = false := by rfl) : PinRecAt st hs b cv := by
  obtain ⟨h1, h2, h3, h4⟩ := hg
  refine ⟨h.name h1, h.expr h2 hv, h.raw h3, fun j x hx => h.name ?_⟩
  have hj : j < cv.levelParams.length := (List.getElem?_eq_some_iff.mp hx).1
  have := congrArg (·[j]?) h4
  simpa [List.getElem?_map, List.getElem?_range hj, hx] using this

/-! ## The contract -/

/-- The state's ghost values with the fuel word `f` (after a callee lowered it). -/
abbrev xf (x : PArgs) (f : Nat) : PArgs := { x with f := f }

variable [XHost]

inductive Cut | entry

omit [XHost] in
/-- The frame of three pushes and a return cell, given back to the stack area. -/
theorem frame_close (lo r : BitVec 64) (h : lo.toNat + 32 ≤ r.toNat) (v1 v2 v3 : BitVec 64) :
    ((r - 24#64) ↦₆₄ v1) ∗ ((r - 16#64) ↦₆₄ v2) ∗ ((r - 8#64) ↦₆₄ v3) ∗ memRegion (r - 32#64) 8 ∗
      memRegion lo ((r - 32#64).toNat - lo.toNat) ⊢ memRegion lo (r.toNat - lo.toNat) := by
  rw [stack_split lo r 32 h, region32]
  refine entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (pointsTo64_memRegion _ _)))) ?_
  xent

/-- **A return with `rax = 0`** (the block `std_axiom_ok__no`) where the model's answer is `false`: the cells (fuel
`f' ≤ f`), the list, the frame given back. -/
theorem sa_ret {x : CArgs CvA} {R : SepProp} {ra : Int64} {t st : MachineData} {f' : Nat}
    (hf : f' ≤ x.x.f) (hlo : x.x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec = 0#64) (hb : stdAxiomOkH x.x.st x.x.V x.a.cv = false)
    {v1 v2 v3 : BitVec 64}
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((((t.regs.rsp.toBitVec - 24#64) ↦₆₄ v1) ∗
      ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ v2) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ v3) ∗
      memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
      memRegion x.x.lo ((t.regs.rsp.toBitVec - 32#64).toNat - x.x.lo.toNat)) ∗ (PCells x.x f' ∗ x.a.L.cells) ∗ R)) :
    stdAxiomC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨false, by simp only [hb], by simpa [resB] using hres⟩⟩
  apply sysv_ret_mem (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 0 = t.regs.rsp.toBitVec by simp, memRegion_zero, emp_sepConj]
  simp only [stdAxiomC, pC, cvSig, MachineData.noMem]
  have hm2 : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
      ((PCells x.x f' ∗ x.a.L.cells ∗ memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat)) ∗ R) := by
    have h3 := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (frame_close _ _ hlo v1 v2 v3))) hm
    simp only [PCells] at h3 ⊢
    xsep h3
  refine Satisfies.mono ?_ hm2
  refine sepConj_mono_right (sepConj_mono_left ?_)
  refine entails_trans ?_ (sepExists_intro f')
  exact pure_intro hf

/-- The access facts of a call of `pin_crec_ok` 32 bytes below the entry `r`. -/
theorem crec_acc {x : PArgs} {a : PinCrec.CrecA} {s' : MachineData} {f1 : Nat} {r : BitVec 64}
    (hpacc : PAcc x) (hsa : StackArea x.lo r) (hlo : x.lo.toNat + 64 ≤ r.toNat)
    (hrsp : s'.regs.rsp.toBitVec = r - 32#64) :
    PinCrec.pinCrecC.acc ⟨xf x f1, a⟩ s' := by
  refine ⟨hpacc, trivial, ?_⟩
  show StackArea x.lo s'.regs.rsp.toBitVec
  rw [hrsp]
  exact hsa.below (n := 32) (by lia)

omit [XHost] in
/-- The name test that hits: the low word of the name register is the well-known name's handle. -/
theorem name_hit {st : Store} {hs : List (BitVec 32)} {r : BitVec 64} {n : Handle} {j : Nat} {N : Name}
    (hr : r.toNat = n) (hn : n < 2 ^ 32) (hd : st.decodeN (hs.getD j 0#32).toNat = some N)
    (h : BitVec.setWidth 32 r = hs.getD j 0#32) : st.pinEqN n N = true := by
  have e : n = (hs.getD j 0#32).toNat := by
    rw [← h, BitVec.toNat_setWidth, hr, Nat.mod_eq_of_lt hn]
  rw [e, pinEqN_eq hd, beq_self_eq_true]

omit [XHost] in
/-- The name test that misses: under `WF`, a name that decodes to the well-known name is its handle. -/
theorem name_miss {st : Store} (hwf : st.WF) {hs : List (BitVec 32)} {r : BitVec 64} {n : Handle} {j : Nat}
    {N v : Name} (hr : r.toNat = n) (hn : n < 2 ^ 32) (hv : st.decodeN n = some v)
    (hd : st.decodeN (hs.getD j 0#32).toNat = some N)
    (h : (BitVec.setWidth 32 r == hs.getD j 0#32) = false) : st.pinEqN n N = false := by
  rw [pinEqN_eq hv]
  cases hc : (v == N) with
  | false => rfl
  | true =>
    exfalso
    have hvN : v = N := beq_iff_eq.mp hc
    subst hvN
    have e := decodeN_inj hwf hv hd
    have : BitVec.setWidth 32 r = hs.getD j 0#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, hr, Nat.mod_eq_of_lt hn, e]
    simp [this] at h

omit [XHost] in
/-- `testl %eax, %eax; je` taken on a check's answer `rax = if c then 1 else 0`: the answer is `false`. -/
theorem bit_false {c : Bool} {r : BitVec 64} (h : r = if c then 1#64 else 0#64)
    (hz : BitVec.setWidth 32 r = 0#32) : c = false := by
  cases c
  · rfl
  · rw [h] at hz; exact absurd hz (by decide)

omit [XHost] in
/-- `testl %eax, %eax; je` not taken: the answer is `true`. -/
theorem bit_true {c : Bool} {r : BitVec 64} (h : r = if c then 1#64 else 0#64)
    (hz : (BitVec.setWidth 32 r == 0#32) = false) : c = true := by
  cases c
  · rw [h] at hz; exact absurd hz (by decide)
  · rfl

omit [XHost] in
/-- The model when the name is neither `propext` nor `Classical.choice`. -/
theorem model_none {st : Store} {V : EnvV} {cv : CValH} (hP : st.pinEqN cv.name propextName = false)
    (hC : st.pinEqN cv.name choiceName = false) : stdAxiomOkH st V cv = false := by
  simp only [stdAxiomOkH, hP, hC, Bool.false_eq_true, ↓reduceIte]

omit [XHost] in
/-- The model when the name is `Classical.choice`. -/
theorem model_choice {st : Store} {V : EnvV} {cv : CValH} (hP : st.pinEqN cv.name propextName = false)
    (hC : st.pinEqN cv.name choiceName = true) : stdAxiomOkH st V cv =
      (indPinH st (findN st V nonemptyName) nonemptyA.toConstantVal &&
        ctorPinH st 1 1 (findN st V nonemptyIntroName) nonemptyIntroA.toConstantVal &&
        recPinH st 3 3 (findN st V nonemptyRecName) nonemptyRecA.toConstantVal &&
        matchesPinH st cv choiceA) := by
  simp only [stdAxiomOkH, hP, hC, Bool.false_eq_true, ↓reduceIte]

omit [XHost] in
/-- The model when the name is `propext`. -/
theorem model_propext {st : Store} {V : EnvV} {cv : CValH} (hP : st.pinEqN cv.name propextName = true) :
    stdAxiomOkH st V cv =
      ((findN st V eqName).isSome &&
        indPinH st (findN st V iffName) iffA.toConstantVal &&
        ctorPinH st 2 2 (findN st V iffIntroName) iffIntroA.toConstantVal &&
        recPinH st 4 4 (findN st V iffRecName) iffRecA.toConstantVal &&
        matchesPinH st cv propextA) := by
  simp only [stdAxiomOkH, hP, ↓reduceIte]

omit [XHost] in
/-- A level-parameter list as u32 halves: the count at half `2 o`, the handles after it. -/
theorem lps_halves {ws : List (BitVec 64)} {o : Nat} {l : List Handle}
    (h : ConLecheX86.Prove.F1.Decl.LpsAt ws ws.length o l) :
    ((halves ws).getD (2 * o) 0#32).toNat = l.length ∧
      (∀ i (hi : i < l.length), ((halves ws).getD (2 * o + 1 + i) 0#32).toNat = l[i]) ∧
      2 * o + 1 + l.length ≤ (halves ws).length := by
  obtain ⟨hw, h0, hi⟩ := h
  refine ⟨?_, fun i hi' => ?_, ?_⟩
  · have e := halves_getD ws o 0
    rw [Nat.add_zero] at e
    rw [e]; exact h0
  · rw [show 2 * o + 1 + i = 2 * o + (i + 1) by lia, halves_getD]
    exact hi i hi'
  · rw [halves_length]
    unfold ConLecheX86.Prove.F1.Decl.lpsWords at hw
    lia

omit [XHost] in
/-- `env_find`'s answer register is 0: the model's `findN` finds nothing. -/
theorem find_none {st : Store} {V : EnvV} {env : Env} {n : Handle} {N : Name} {rax : BitVec 64}
    (hz : (rax = 0#64) ↔ (V.findV st n).isSome = false) (hok : EnvOKV st V env) (hd : st.decodeN n = some N)
    (h : rax = 0#64) : (findN st V N).isSome = false := by
  rw [← findV_isSome_findN hok hd]; exact hz.mp h

omit [XHost] in
/-- `env_find`'s answer register is not 0: the model's `findN` finds a record. -/
theorem find_some {st : Store} {V : EnvV} {env : Env} {n : Handle} {N : Name} {rax : BitVec 64}
    (hz : (rax = 0#64) ↔ (V.findV st n).isSome = false) (hok : EnvOKV st V env) (hd : st.decodeN n = some N)
    (h : (rax == 0#64) = false) : (findN st V N).isSome = true := by
  rw [← findV_isSome_findN hok hd]
  cases hc : (V.findV st n).isSome
  · have := hz.mpr hc; simp [this] at h
  · rfl

/-- The return cell of the tail jump (`rsp` of the entry) inside the frame's span. -/
theorem stk0 {r : BitVec 64} (h : WrOK (r - 32#64) (32 + 8)) : StackAt 0 r := by
  have e : r - BitVec.ofNat 64 0 = r := by simp
  refine ⟨?_, ?_⟩ <;> rw [e]
  · exact RdOK.of_wr (h.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)))
  · exact h.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))

set_option hygiene false in
/-- The side goals of a call of `pin_crec_ok` from `std_axiom_ok`'s frame (three pushes; the call at `rsp - 24`): the
grant, the memory split (the checks' cells and the stack area below `rsp - 32` to the callee, the rest framed), the
alignment, DF, the access facts, the callee's stack, the give-up ends. -/
macro "crec_side" : tactic => `(tactic| (
    case hd => decide
    case hmem =>
      simp only [PinCrec.pinCrecC, pC, PCells, HCells, PinCrec.sig, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64]
      rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by bv_omega, memRegion_zero, h14, h15]
      xnormt
      xent
    case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; bv_omega
    case hdf => first | exact hdf | rfl
    case hacc => exact crec_acc hpacc hsa hneed (by show s.regs.rsp.toBitVec - 24#64 - 8 = _; bv_omega)
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8)
      rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by bv_omega]
      refine ⟨?_, ?_⟩ <;> simp only [BitVec.ofNat_eq_ofNat, BitVec.sub_zero, Nat.zero_add]
      · exact RdOK.of_wr hw32
      · exact hw32
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))))

set_option hygiene false in
/-- After a call of `pin_crec_ok`: the returned state `sv`, the fuel word `f ≤` the one before (`hf`), the answer
`c` (`hc`: it is the model's; `hr`: `rax` holds it); the cells unfolded, `S`, `B` as the registers; then on. -/
macro "crec_ret " sv:ident f:ident hf:ident c:ident hc:ident hr:ident : tactic => `(tactic| (
    intro $sv:ident hres
    simp only [PinCrec.pinCrecC, pC]
    refine wpS_open1 (fun $f:ident $hf:ident => ?_)
    obtain ⟨$c:ident, $hc:ident, $hr:ident⟩ := hres
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, PCells, HCells, PinCrec.sig, xf,
      memRegion_zero, emp_sepConj]
    rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by bv_omega, ← h14, ← h15]
    xrun hk))

set_option hygiene false in
/-- A return through `std_axiom_ok__no` (`rax = 0`) with fuel `f` (`hf : f ≤ x.x.f`) where the model is `false`
(`hb`). -/
macro "no_exit " f:term:max hf:term:max hb:term:max : tactic => `(tactic| (
    xend
    rw [hsp, h14, h15] at hm
    exact sa_ret (f' := $f) (v1 := s.regs.r12.toBitVec) (v2 := s.regs.rbp.toBitVec) (v3 := s.regs.rbx.toBitVec)
      $hf (by rw [← hsp]; omega) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) (by first | rfl | exact hdf) hsaved hkept rfl $hb
      (by simp only [PCells, HCells, LList.cells]; xsep hm)))

end ConLecheX86.Prove.F9.PinsB.StdAxiom
