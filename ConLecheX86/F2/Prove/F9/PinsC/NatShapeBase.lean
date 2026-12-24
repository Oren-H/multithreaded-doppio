import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (stack_split frame32 wpS_open1 giveUpAt_of)

namespace ConLecheX86.F2.Prove.F9.PinsC.NatShape
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC

open_if_ns ConLecheX86.F2.Prove.F9.PinsC

def b0 : Program := ⸨prog|
nat_shape:
  pushq %rbx
  pushq %r12
  pushq %r13
  movl %esi, %ebx
  movl %edx, %r12d
  movl %ecx, %r13d
  call env_find
  testq %rax, %rax
  jz nat_shape__no
  testl %ebx, %ebx
  jz nat_shape__kind_ok
  movzbl (%rax), %ecx
  cmpl %ebx, %ecx
  jnz nat_shape__no⸩

def b1 : Program := ⸨prog|
nat_shape__kind_ok:
  cmpl 16(%rax), %r12d
  jnz nat_shape__no
  testl %r13d, %r13d
  jz nat_shape__yes
  movl 12(%rax), %ecx
  shlq $3, %rcx
  addq %rdx, %rcx
  cmpl $0, (%rcx)
  jnz nat_shape__no⸩

def b2 : Program := ⸨prog|
nat_shape__yes:
  movl $1, %eax
  jmp nat_shape__out⸩

def b3 : Program := ⸨prog|
nat_shape__no:
  xorl %eax, %eax⸩

def b4 : Program := ⸨prog|
nat_shape__out:
  popq %r13
  popq %r12
  popq %rbx
  ret⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

inductive Cut | entry | out

variable [XHost]

/-- The memory at `nat_shape__out`, in the entry's terms: `env_find`'s 8 bytes below, the cells with some
fuel `f'`, the three saved registers and the return cell, the area below and the frame. -/
def OutMem (T : Tables2) (x : QArgs T NSArgs) (R : SepProp) (ra : Int64) (t : MachineData) (f' : Nat) : SepProp :=
  memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.x.img ∗ EnvCells t.regs.r14.toBitVec x.x.e ∗
        FuelCell t.regs.r14.toBitVec f') ∗
      ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
          ((T.cells t.regs.r14.toBitVec x.x.tv ∗ LimitCell t.regs.r14.toBitVec x.x.lim ∗
              HCells t.regs.r14.toBitVec x.x.hs ∗ WalkArea t.regs.r14.toBitVec x.x.gen x.x.wb x.x.ws ∗
              ConLecheX86.Prove.Store.LitCell t.regs.r14.toBitVec x.x.lr ∗ ConLecheX86.F2.Prove.F9.PinsC.MemoCells t.regs.r14.toBitVec x.x.num) ∗
            memRegion x.x.lo ((t.regs.rsp.toBitVec - 32#64).toNat - x.x.lo.toNat)) ∗ R)

/-- `OutMem` with the stack cells named from the state `s` at `nat_shape__out` (`rsp` 24 below the entry's). -/
def OutMemS (T : Tables2) (x : QArgs T NSArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (f' : Nat) : SepProp :=
  memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.x.img ∗ EnvCells t.regs.r14.toBitVec x.x.e ∗
        FuelCell t.regs.r14.toBitVec f') ∗
      (s.regs.rsp.toBitVec ↦₆₄ t.regs.r13.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
          ((T.cells t.regs.r14.toBitVec x.x.tv ∗ LimitCell t.regs.r14.toBitVec x.x.lim ∗
              HCells t.regs.r14.toBitVec x.x.hs ∗ WalkArea t.regs.r14.toBitVec x.x.gen x.x.wb x.x.ws ∗
              ConLecheX86.Prove.Store.LitCell t.regs.r14.toBitVec x.x.lr ∗ ConLecheX86.F2.Prove.F9.PinsC.MemoCells t.regs.r14.toBitVec x.x.num) ∗
            memRegion x.x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.x.lo.toNat)) ∗ R)

/-- The memory fact of the cut `nat_shape__out`: `OutMem` for some fuel `f'` not above the entry's. -/
def OutMemP (T : Tables2) (x : QArgs T NSArgs) (R : SepProp) (ra : Int64) (t : MachineData) (m : DataMem) : Prop :=
  ∃ f', f' ≤ x.x.f ∧ SepProp.Satisfies (OutMem T x R ra t f') m

/-- The register facts of the cut `nat_shape__out`: the stack 24 below the entry's, the callee-saved registers
that `nat_shape` does not push unchanged, the answer in `rax`, and the entry's facts the return needs. -/
def OutPre (T : Tables2) (x : QArgs T NSArgs) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.df = false ∧
    s.regs.rbp = t.regs.rbp ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ Kept t s ∧
    resB (natShapeM x.x x.a.n x.a.kd x.a.t x.a.lp) s ∧
    t.regs.r14.toBitVec = x.x.S ∧ t.regs.r15.toBitVec = x.x.B ∧ x.x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat ∧
    QRep x.x ∧ X86WP.RdOK (t.regs.rsp.toBitVec - 32#64) (32 + 8)

def cuts (T : Tables2) (x : QArgs T NSArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "nat_shape" | .out => "nat_shape__out"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        (natShapeC T).args x s ∧ (natShapeC T).acc x s ∧ Kraken.X64.Stack.EntryAligned s
    | .out => fun s => OutPre T x t s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((natShapeC T).pre x t.noMem ∗ R))
    | .out => fun _ => OutMemP T x R ra t
  meas
    | .entry => fun _ => 2 ^ 64
    | .out => fun _ => 0

theorem pre_eq (T : Tables2) (x : QArgs T NSArgs) (t : MachineData) :
    (natShapeC T).pre x t = QCells x.x ∗ emp ∗ memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat) := rfl

theorem args_eq (T : Tables2) (x : QArgs T NSArgs) (t : MachineData) :
    (natShapeC T).args x t = (t.regs.r14.toBitVec = x.x.S ∧ t.regs.r15.toBitVec = x.x.B ∧
      (sigNS T).regs x.x x.a t ∧ QRep x.x ∧ x.x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat) := rfl

theorem acc_eq (T : Tables2) (x : QArgs T NSArgs) (t : MachineData) :
    (natShapeC T).acc x t = (QAcc x.x ∧ True ∧ StackArea x.x.lo t.regs.rsp.toBitVec) := rfl

theorem ef_pre_eq (y : ConLecheX86.F2.Prove.Env.FindArgs) (t : MachineData) :
    ConLecheX86.F2.Prove.Env.envFindC.pre y t = StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.img ∗ EnvCells t.regs.r14.toBitVec y.e ∗
      FuelCell t.regs.r14.toBitVec y.f := rfl

theorem post_eq (T : Tables2) (x : QArgs T NSArgs) (t s : MachineData) :
    (natShapeC T).post x t s = ∃∗ x' : QX T, ⌜CheckStep x.x x' ∧ QRep x'⌝ ∗
      (QCells x' ∗ emp ∗ memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat)) := rfl

theorem res_eq (T : Tables2) (x : QArgs T NSArgs) (t s : MachineData) :
    (natShapeC T).res x t s = ∃ b, some (natShapeM x.x x.a.n x.a.kd x.a.t x.a.lp) = some b ∧ resB b s := rfl

omit [XHost] in
theorem qrep_f {T : Tables2} {x : QX T} {f' : Nat} (h : QRep x) (hf : f' ≤ x.f) : QRep { x with f := f' } :=
  ⟨h.img, h.tab, h.env, h.okv, h.pins, Nat.lt_of_le_of_lt hf h.fuel, h.slack, h.wlen, h.wfit, h.stamps, h.lit, h.closed, h.res⟩

omit [XHost] in
theorem step_f {T : Tables2} {x : QX T} {f' : Nat} (hf : f' ≤ x.f) : CheckStep x { x with f := f' } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hf, rfl, rfl, rfl, rfl⟩

/-- **A return of `nat_shape`**: the registers of the return, the model's answer `b` in `rax`, the memory at the
`ret` (the cells with the fuel at `f'`, the three saved words, the return cell, the rest of the area). -/
theorem ns_ret {T : Tables2} {x : QArgs T NSArgs} {R : SepProp} {ra : Int64} {t s st : MachineData} {f' : Nat}
    {b : Bool} {v13 v12 v3 : BitVec 64}
    (hsp : s.regs.rsp = t.regs.rsp) (h14 : s.regs.r14.toBitVec = x.x.S) (h15 : s.regs.r15.toBitVec = x.x.B)
    (hroom : x.x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat) (hf' : f' ≤ x.x.f) (hrep : QRep x.x)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hb : natShapeM x.x x.a.n x.a.kd x.a.t x.a.lp = b) (hrax : resB b st)
    (hm : st.dmem ⊨ memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
        ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.x.img ∗ EnvCells s.regs.r14.toBitVec x.x.e ∗
            FuelCell s.regs.r14.toBitVec f') ∗
          ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ v13) ∗ ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ v12) ∗
            ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ v3) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
              ((T.cells s.regs.r14.toBitVec x.x.tv ∗ LimitCell s.regs.r14.toBitVec x.x.lim ∗
                  HCells s.regs.r14.toBitVec x.x.hs ∗ WalkArea s.regs.r14.toBitVec x.x.gen x.x.wb x.x.ws ∗
                  ConLecheX86.Prove.Store.LitCell s.regs.r14.toBitVec x.x.lr ∗ ConLecheX86.F2.Prove.F9.PinsC.MemoCells s.regs.r14.toBitVec x.x.num) ∗
                memRegion x.x.lo ((s.regs.rsp.toBitVec - 32#64).toNat - x.x.lo.toNat)) ∗ R)) :
    (natShapeC T).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨by show st.regs.rsp.toBitVec = _; rw [hrsp, hsp]; rfl, hdf, hsaved, ?_⟩, hkept, ?_⟩
  · apply sysv_ret_mem (by lia)
    rw [post_eq]
    refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (fun m' hm' => ⟨{ x.x with f := f' }, pure_intro ⟨step_f hf', qrep_f hrep hf'⟩ m' hm'⟩)))) ?_
    simp only [MachineData.noMem]
    rw [← hsp, stack_split hroom, frame32, memRegion_zero]
    simp only [QCells]
    rw [← h14, ← h15]
    have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono_left (pointsTo64_memRegion _ _))))))) hm
    xsep hm'
  · rw [res_eq]; exact ⟨b, by rw [hb], hrax⟩

omit [XHost] in
/-- `OutMem` to `OutMemS` at the state of the cut. -/
theorem out_conv {T : Tables2} {x : QArgs T NSArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {f' : Nat}
    {m : DataMem} (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64)
    (hm : SepProp.Satisfies (OutMem T x R ra t f') m) : SepProp.Satisfies (OutMemS T x R ra t s f') m := by
  have e32 : t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec - 8#64 := by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  unfold OutMem at hm
  unfold OutMemS
  rw [e32, ← hrsp, e16, e8, e0] at hm
  exact hm

omit [XHost] in
/-- `OutMemS` back to `OutMem`. -/
theorem out_back {T : Tables2} {x : QArgs T NSArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {f' : Nat}
    {m : DataMem} (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64)
    (hm : SepProp.Satisfies (OutMemS T x R ra t s f') m) : SepProp.Satisfies (OutMem T x R ra t f') m := by
  have e32 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 32#64 := by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e16 : s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec - 16#64 := by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : s.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec - 8#64 := by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e0 : s.regs.rsp.toBitVec + 24#64 = t.regs.rsp.toBitVec := by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  unfold OutMemS at hm
  unfold OutMem
  rw [e32, e16, e8, e0, hrsp] at hm
  exact hm

/-- The memory of the cut `nat_shape__out` opened, in the state's terms. -/
theorem wpS_out {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {T : Tables2} {x : QArgs T NSArgs} {R : SepProp} {ra : Int64} {t : MachineData}
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64)
    (h : ∀ f', f' ≤ x.x.f → X86WP.wpS p Q E s (SepProp.Satisfies (OutMemS T x R ra t s f'))) :
    X86WP.wpS p Q E s (OutMemP T x R ra t) := by
  intro m hm
  obtain ⟨f', hf', hm⟩ := hm
  exact h f' hf' m (out_conv hrsp hm)

omit [XHost] in
/-- The memory of the cut `nat_shape__out` from the memory after `env_find` (the entry's state `s`). -/
theorem out_obl {T : Tables2} {x : QArgs T NSArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {f' : Nat}
    {m : DataMem} (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hf' : f' ≤ x.x.f)
    (hm : m ⊨ memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
        ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.x.img ∗ EnvCells s.regs.r14.toBitVec x.x.e ∗
            FuelCell s.regs.r14.toBitVec f') ∗
          ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r13.toBitVec) ∗ ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.r12.toBitVec) ∗
            ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
              ((T.cells s.regs.r14.toBitVec x.x.tv ∗ LimitCell s.regs.r14.toBitVec x.x.lim ∗
                  HCells s.regs.r14.toBitVec x.x.hs ∗ WalkArea s.regs.r14.toBitVec x.x.gen x.x.wb x.x.ws ∗
                  ConLecheX86.Prove.Store.LitCell s.regs.r14.toBitVec x.x.lr ∗ ConLecheX86.F2.Prove.F9.PinsC.MemoCells s.regs.r14.toBitVec x.x.num) ∗
                memRegion x.x.lo ((s.regs.rsp.toBitVec - 32#64).toNat - x.x.lo.toNat)) ∗ R)) :
    OutMemP T x R ra t m := by
  refine ⟨f', hf', ?_⟩
  obtain ⟨h3, -, h12, h13, h14', h15'⟩ := hsaved
  unfold OutMem
  rw [← hsp, ← h14', ← h15', ← h3, ← h12, ← h13]
  exact hm

/-- The register facts of the cut `nat_shape__out` from the entry's facts (`s`) and the state `s'`. -/
theorem out_pre_of {T : Tables2} {x : QArgs T NSArgs} {t s s' : MachineData} {b : Bool}
    (hsp : s.regs.rsp = t.regs.rsp) (hr : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 24#64)
    (hdf : s'.df = false) (hbp : s'.regs.rbp = t.regs.rbp) (h14s : s'.regs.r14 = t.regs.r14)
    (h15s : s'.regs.r15 = t.regs.r15) (hk : Kept t s') (hb : natShapeM x.x x.a.n x.a.kd x.a.t x.a.lp = b)
    (hrax : resB b s') (h14 : s.regs.r14.toBitVec = x.x.S) (h15 : s.regs.r15.toBitVec = x.x.B)
    (h14' : s.regs.r14 = t.regs.r14) (h15' : s.regs.r15 = t.regs.r15)
    (hroom : x.x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat) (hrep : QRep x.x)
    (hsr : X86WP.RdOK (s.regs.rsp.toBitVec - 32#64) (32 + 8)) : OutPre T x t s' := by
  rw [hsp] at hr hroom hsr
  rw [h14'] at h14
  rw [h15'] at h15
  rw [← hb] at hrax
  exact ⟨hr, hdf, hbp, h14s, h15s, hk, hrax, h14, h15, hroom, hrep, hsr⟩

/-- A read check at a known offset inside a read fact. -/
theorem rd_off {base ea : BitVec 64} {N n off : Nat} (h : X86WP.RdOK base N)
    (he : ea - base = BitVec.ofNat 64 off) (hle : off + n ≤ N) (hlt : off < 2 ^ 64) : X86WP.RdOK ea n :=
  h.within (by rw [he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hle)

omit [XHost] in
theorem sw32_ofNat {k : Nat} (h : k < 2 ^ 32) : (BitVec.setWidth 32 (BitVec.ofNat 64 k)).toNat = k := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia

omit [XHost] in
/-- `testl` of a zero-extended u32 argument: zero iff the argument is 0. -/
theorem iff_zero {r : BitVec 64} {k : Nat} (hr : r = BitVec.ofNat 64 k) (hk : k < 2 ^ 32) :
    (BitVec.setWidth 32 r = 0#32) ↔ k = 0 := by
  subst hr
  constructor
  · intro h; have := congrArg BitVec.toNat h; rw [sw32_ofNat hk] at this; simpa using this
  · intro h; subst h; decide

omit [XHost] in
/-- The kind compare (`movzbl`, `cmpl %ebx, %ecx`): the low byte of the word against the u32 argument. -/
theorem iff_kind {r w : BitVec 64} {k n : Nat} (hr : r = BitVec.ofNat 64 k) (hk : k < 2 ^ 32)
    (hw : w.toNat % 256 = n) : (BitVec.setWidth 32 (BitVec.setWidth 8 w) = BitVec.setWidth 32 r) ↔ n = k := by
  subst hr
  have e : (BitVec.setWidth 32 (BitVec.setWidth 8 w)).toNat = w.toNat % 256 := by
    simp only [BitVec.toNat_setWidth]; lia
  constructor
  · intro h; have := congrArg BitVec.toNat h; rw [sw32_ofNat hk, e] at this; lia
  · intro h; apply BitVec.eq_of_toNat_eq; rw [sw32_ofNat hk, e]; lia

omit [XHost] in
/-- The type compare (`cmpl 16(%rax), %r12d`): the low half of the word against the u32 argument. -/
theorem iff_type {r w : BitVec 64} {k n : Nat} (hr : r = BitVec.ofNat 64 k) (hk : k < 2 ^ 32)
    (hw : w.toNat % 2 ^ 32 = n) : (BitVec.setWidth 32 r = BitVec.setWidth 32 w) ↔ n = k := by
  subst hr
  have e : (BitVec.setWidth 32 w).toNat = w.toNat % 2 ^ 32 := by simp only [BitVec.toNat_setWidth]
  constructor
  · intro h; have := congrArg BitVec.toNat h; rw [sw32_ofNat hk, e] at this; lia
  · intro h; apply BitVec.eq_of_toNat_eq; rw [sw32_ofNat hk, e]; lia

omit [XHost] in
/-- The count compare (`cmpl $0, (%rcx)`): the low half of the list's first word is its length. -/
theorem iff_count {w : BitVec 64} {l : List Nat} (hw : w.toNat % 2 ^ 32 = l.length) :
    (BitVec.setWidth 32 w = 0#32) ↔ l.length = 0 := by
  have e : (BitVec.setWidth 32 w).toNat = w.toNat % 2 ^ 32 := by simp only [BitVec.toNat_setWidth]
  constructor
  · intro h; have := congrArg BitVec.toNat h; rw [e] at this; simp only [BitVec.toNat_ofNat] at this; lia
  · intro h; apply BitVec.eq_of_toNat_eq; rw [e]; simp only [BitVec.toNat_ofNat]; lia

omit [XHost] in
/-- A read at the start of word `i` of a word list. -/
theorem rd_lo {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {i : Nat} {w : Width}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hk : (ea - a).toNat = 8 * i) (hi : i < ws.length) :
    X86WP.MemRd (Satisfies P) ea w ((ws.getD i 0#64).setWidth w.bits) := by
  have r := ConLecheX86.Prove.Store.MemRd.of_words64_in_low (w := w) h hk (by lia) (by lia)
  rwa [Nat.mul_div_cancel_left _ (by decide : 0 < 8)] at r

omit [XHost] in
/-- A 32-bit read of the high half of word `i` of a word list. -/
theorem rd_hi {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {i : Nat}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hk : (ea - a).toNat = 8 * i + 4) (hi : i < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W32 ((ws.getD i 0#64 >>> (8 * 4)).setWidth 32) := by
  have r := ConLecheX86.Prove.Store.MemRd.of_words64_in_at (w := .W32) h hk (by lia)
    (by have : (8 * i + 4) % 8 = 4 := by lia
        rw [this]; decide) (by lia)
  rwa [show (8 * i + 4) / 8 = i by lia, show (8 * i + 4) % 8 = 4 by lia] at r

omit [XHost] in
theorem off3 {b r : BitVec 64} {o len : Nat} (hr : r = b + BitVec.ofNat 64 (8 * o))
    (hg : b.toNat + 8 * len ≤ 2 ^ 64) (ho : o + 6 ≤ len) :
    (r - b).toNat = 8 * o ∧ (r + 16#64 - b).toNat = 8 * o + 16 ∧ (r + 12#64 - b).toNat = 8 * o + 12 := by
  subst hr
  have hb := b.isLt
  refine ⟨?_, ?_, ?_⟩ <;> simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] <;> lia

omit [XHost] in
/-- The list's address `rdx + 8 * (c1 high)` (`movl 12(%rax)`, `shlq $3`, `addq %rdx`), as an offset in the area. -/
theorem off_count {b r w : BitVec 64} (hr : r = b) :
    (r + BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> (8 * 4))) <<< 3 - b).toNat = 8 * fld w 32 32 := by
  subst hr
  have hb := r.isLt
  have hw := w.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, fld]
  lia

omit [XHost] in
theorem u32At_zero (ws : List (BitVec 64)) (p : Nat) : u32At ws p 0 = (ws.getD p 0#64).toNat % 2 ^ 32 := by
  simp [u32At, fld]

omit [XHost] in
theorem crec_fields {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c) :
    (ws.getD o 0#64).toNat % 256 = ckOf c ∧ (ws.getD (o + 2) 0#64).toNat % 2 ^ 32 = c.cv.type ∧
      (ws.getD (fld (ws.getD (o + 1) 0#64) 32 32) 0#64).toNat % 2 ^ 32 = c.cv.lps.length ∧
      fld (ws.getD (o + 1) 0#64) 32 32 + listWords c.cv.lps.length ≤ lim := by
  have hk := hc.kind
  have ht := hc.2.2.2.1
  have hl := hc.2.2.1
  unfold kindOf fld at hk
  unfold fld at ht
  refine ⟨by simpa using hk, by simpa using ht, ?_, hl.1⟩
  have h0 := hl.2.1
  rw [u32At_zero] at h0
  exact h0

omit [XHost] in
theorem nsm_some {T : Tables2} {x : QX T} {n kd t lp : Nat} {c : CInfoH} (h : EnvV.findV x.st x.V n = some c) :
    natShapeM x n kd t lp = decide ((kd = 0 ∨ ckOf c = kd) ∧ c.cv.type = t ∧ (lp = 0 ∨ c.cv.lps.length = 0)) := by
  unfold natShapeM; rw [h]; simp only [List.length_eq_zero_iff]

/-- A load fact stated by the proof (the list count's load, at an address the search does not decompose): the
stepping goes on with it in the context (`xstep` takes a `MemRd` of the context by assumption). -/
theorem wpS_rd {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {ea : BitVec 64} {w : Width} {v : w.type} (hrd : X86WP.MemRd (Satisfies P) ea w v)
    (h : X86WP.MemRd (Satisfies P) ea w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := h hrd

omit [XHost] in
/-- The model's answer on the found record, from the branch facts: the type differs. -/
theorem nb_ty {kd ck ty t lp len : Nat} (h : ¬ ty = t) :
    decide ((kd = 0 ∨ ck = kd) ∧ ty = t ∧ (lp = 0 ∨ len = 0)) = false :=
  decide_eq_false (fun ⟨_, h2, _⟩ => h h2)

omit [XHost] in
/-- The kind is asked for and differs. -/
theorem nb_kd {kd ck ty t lp len : Nat} (h1 : ¬ kd = 0) (h2 : ¬ ck = kd) :
    decide ((kd = 0 ∨ ck = kd) ∧ ty = t ∧ (lp = 0 ∨ len = 0)) = false :=
  decide_eq_false (fun ⟨h, _, _⟩ => h.elim h1 h2)

omit [XHost] in
theorem nb_lp {kd ck ty t lp len : Nat} (h1 : ¬ lp = 0) (h2 : ¬ len = 0) :
    decide ((kd = 0 ∨ ck = kd) ∧ ty = t ∧ (lp = 0 ∨ len = 0)) = false :=
  decide_eq_false (fun ⟨_, _, h⟩ => h.elim h1 h2)

omit [XHost] in
/-- Every test passes. -/
theorem nb_true {kd ck ty t lp len : Nat} (h1 : kd = 0 ∨ ck = kd) (h2 : ty = t) (h3 : lp = 0 ∨ len = 0) :
    decide ((kd = 0 ∨ ck = kd) ∧ ty = t ∧ (lp = 0 ∨ len = 0)) = true :=
  decide_eq_true ⟨h1, h2, h3⟩

def FoundGoal (k : Nat) (T : Tables2) (x : QArgs T NSArgs) (R : SepProp) (ra : Int64) (t s s1 : MachineData)
    (f' : Nat) : Prop :=
  wpS
      (⸨prog|
        testq %rax, %rax
        jz nat_shape__no
        testl %ebx, %ebx
        jz nat_shape__kind_ok
        movzbl (%rax), %ecx
        cmpl %ebx, %ecx
        jnz nat_shape__no⸩)
      (fun s' =>
        Runs (Host.addrOf (k + List.length b0)) s' ((cuts T x R ra t).Tgt ((natShapeC T).Outcome 0 x R ra t) (2 ^ 64)))
      (fun a s' => Runs a s' ((cuts T x R ra t).Tgt ((natShapeC T).Outcome 0 x R ra t) (2 ^ 64)))
      (afterCall
        {
          regs :=
            { rax := s.regs.rax, rbx := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) },
              rcx := s.regs.rcx, rdx := s.regs.rdx, rsi := s.regs.rsi, rdi := s.regs.rdi,
              rsp := { toBitVec := s.regs.rsp.toBitVec - 24#64 }, rbp := s.regs.rbp, r8 := s.regs.r8, r9 := s.regs.r9,
              r10 := s.regs.r10, r11 := s.regs.r11,
              r12 := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec) },
              r13 := { toBitVec := BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec) }, r14 := s.regs.r14,
              r15 := s.regs.r15 },
          zmms := s.zmms, status := s.status, df := s.df, dmem := s.dmem }
        s1)
      (memRegion (s.regs.rsp.toBitVec - 24#64 - 8) 8 ∗
          emp ∗
            (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.x.img ∗
                ((s.regs.r14.toBitVec + 1248#64) ↦₆₄ x.x.e.eb ∗
                    (s.regs.r14.toBitVec + 1256#64) ↦₆₄ (x.x.e.eb + BitVec.ofNat 64 (8 * x.x.e.et)) ∗
                      (s.regs.r14.toBitVec + 1264#64) ↦₆₄ (x.x.e.eb + BitVec.ofNat 64 (8 * x.x.e.ews.length)) ∗
                        (s.regs.r14.toBitVec + 536#64) ↦₆₄ BitVec.ofNat 64 x.x.e.n ∗
                          (s.regs.r14.toBitVec + 544#64) ↦₆₄ (x.x.e.rb + BitVec.ofNat 64 (8 * x.x.e.rt)) ∗
                            (s.regs.r14.toBitVec + 1392#64) ↦₆₄ x.x.e.rb ∗
                              (s.regs.r14.toBitVec + 1400#64) ↦₆₄ x.x.e.ob ∗
                                (s.regs.r14.toBitVec + 1448#64) ↦₆₄ x.x.e.mb ∗
                                  x.x.e.eb ↦₆₄* x.x.e.ews ∗
                                    x.x.e.ob ↦₆₄* x.x.e.ows ∗ x.x.e.mb ↦₆₄* x.x.e.mws ∗ x.x.e.rb ↦₆₄* x.x.e.rws) ∗
                  FuelCell s.regs.r14.toBitVec f') ∗
              (s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r13.toBitVec ∗
                (s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.r12.toBitVec ∗
                  (s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec ∗
                    s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
                      ((T.cells s.regs.r14.toBitVec x.x.tv ∗
                            LimitCell s.regs.r14.toBitVec x.x.lim ∗
                              HCells s.regs.r14.toBitVec x.x.hs ∗ WalkArea s.regs.r14.toBitVec x.x.gen x.x.wb x.x.ws ∗
                  ConLecheX86.Prove.Store.LitCell s.regs.r14.toBitVec x.x.lr ∗ ConLecheX86.F2.Prove.F9.PinsC.MemoCells s.regs.r14.toBitVec x.x.num) ∗
                          memRegion x.x.lo ((s.regs.rsp.toBitVec - 32#64).toNat - x.x.lo.toNat)) ∗
                        R).Satisfies

end ConLecheX86.F2.Prove.F9.PinsC.NatShape
