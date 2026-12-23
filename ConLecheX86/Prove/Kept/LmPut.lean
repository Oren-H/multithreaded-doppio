import ConLecheX86.Prove.Kept.LmPutC
import ConLecheX86.Prove.Kept.PmGet
import ConLecheX86.Prove.Kept.Ret
import X86WP.Loop.Tactic
import X86WP.Mech.Conseq
import Kraken.X64.Parser
import ConLecheX86Text.Checker5
import ConLecheX86Text.F8Tower1

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Kept

namespace LmPut

/-- The text of `lm_put`. -/
def lmPutCode : Program := ⸨prog|
lm_put:
  movl %edi, %r8d
  movl %r9d, %eax
  shlq $32, %rax
  orq %rax, %r8
  movl 528(%r14), %eax
  shlq $35, %rax
  orq %rax, %r8
  movabsq $11400714819323198485, %rax
  imulq %r8, %rax
  movzbl 664(%r14), %ecx
  shrq %cl, %rax
  andq $-32, %rax
  addq 1480(%r14), %rax
  movq 0(%rax), %rcx
  movq 8(%rax), %r10
  movq %rcx, 16(%rax)
  movq %r10, 24(%rax)
  movq %r8, 0(%rax)
  movq %rdx, 8(%rax)
  retq⸩

/-- **The whole key**, the one step of this proof that the PAIR's does not already have: `movl %edi, %r8d`,
`%r9d` shifted by 32 and the generation `u32` shifted by 35, or-ed together, is `LImg.key`.

The three fields do not overlap (`h < 2 ^ 32` in bits 0-31, `sid < 8` in bits 32-34, the generation from bit 35),
so each `or` is a sum. A generation of `2 ^ 29` or more is cut by `shlq $35` exactly as `BitVec.ofNat 64` cuts
the model's sum, so both sides are `h + 2 ^ 32 * sid + 2 ^ 35 * (gen % 2 ^ 29)`: the contract needs only
`gen < 2 ^ 32` (`LOK.gen_lt`), which is what the `u32` read gives. -/
theorem lkey_eq {rdi r9 : BitVec 64} {l : LImg} {h sid : Nat}
    (hdi : rdi.toNat % 2 ^ 32 = h) (h9 : r9.toNat % 2 ^ 32 = sid) (hsid : sid < 8)
    (hgen : l.gen < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 rdi) |||
        BitVec.setWidth 64 (BitVec.setWidth 32 r9) <<< 32) |||
      BitVec.setWidth 64 (BitVec.ofNat 32 l.gen) <<< 35 = l.key sid h := by
  apply BitVec.eq_of_toNat_eq
  have hh : h < 2 ^ 32 := hdi ▸ Nat.mod_lt _ (by decide)
  have e0 : (BitVec.setWidth 64 (BitVec.setWidth 32 rdi)).toNat = h := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hdi, Nat.mod_eq_of_lt (by omega)]
  have e1 : (BitVec.setWidth 64 (BitVec.setWidth 32 r9) <<< 32).toNat = 2 ^ 32 * sid := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth, h9,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  have e2 : (BitVec.setWidth 64 (BitVec.ofNat 32 l.gen) <<< 35).toNat = 2 ^ 35 * (l.gen % 2 ^ 29) := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show l.gen % 2 ^ 32 < 2 ^ 64 by omega), Nat.shiftLeft_eq, Nat.mul_comm,
      Nat.mod_eq_of_lt hgen, show (2 : Nat) ^ 64 = 2 ^ 35 * 2 ^ 29 by decide, Nat.mul_mod_mul_left]
  rw [BitVec.toNat_or, BitVec.toNat_or, e0, e1, e2, LImg.key, BitVec.toNat_ofNat]
  have o1 : h ||| 2 ^ 32 * sid = h + 2 ^ 32 * sid := by
    rw [Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt hh, Nat.add_comm]
  have hlt : h + 2 ^ 32 * sid < 2 ^ 35 := by omega
  have o2 : (h + 2 ^ 32 * sid) ||| 2 ^ 35 * (l.gen % 2 ^ 29)
      = h + 2 ^ 32 * sid + 2 ^ 35 * (l.gen % 2 ^ 29) := by
    rw [Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt hlt, Nat.add_comm]
  rw [o1, o2]
  have hcut : 2 ^ 35 * l.gen % 2 ^ 64 = 2 ^ 35 * (l.gen % 2 ^ 29) := by
    rw [show (2 : Nat) ^ 64 = 2 ^ 35 * 2 ^ 29 by decide, Nat.mul_mod_mul_left]
  have hlt29 : l.gen % 2 ^ 29 < 2 ^ 29 := Nat.mod_lt _ (by decide)
  have hb1 : 2 ^ 35 * (l.gen % 2 ^ 29) ≤ 2 ^ 35 * (2 ^ 29 - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have hb2 : 2 ^ 35 * (2 ^ 29 - 1) = 2 ^ 64 - 2 ^ 35 := by decide
  omega

/-- The key's set is one of the `2 ^ lg` (`PmGet.set_lt` is the same four steps over `PairImg`). -/
theorem lset_lt (l : LImg) (sid h : Nat) (hlg : l.lg ≤ 22) : l.set sid h < 2 ^ l.lg := by
  unfold LImg.set
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
    show l.lg + (64 - l.lg) = 64 by omega]
  exact (HC * l.key sid h).isLt

variable [XHost]

inductive LCut | entry

/-- The cut table: one cut at `lm_put`; `t` is the state the call starts in. -/
def lcuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts LCut where
  lab | .entry => "lm_put"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdx = t.regs.rdx ∧
        Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        lmPutC.args x s ∧ lmPutC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (lmPutC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

set_option maxHeartbeats 1000000 in
theorem r_lmPut {k : Nat} (hk : XInfixAt lmPutCode k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (lcuts x R ra t).Region (lmPutC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hdx, hsaved, hdf, hkept, ⟨hok, hdi, h9, hsid⟩, ⟨hS, hT⟩, hrs⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [lmPutC_pre]
  simp only [LCells]
  rw [← h14]
  have hlg := hok.lg_le
  have hlen := hok.len
  have hwrap := hok.wrap
  have hset := lset_lt x.l x.sid x.h hlg
  have hj : 4 * x.l.set x.sid x.h + 3 < x.l.ws.length := by
    rw [hlen]; omega
  have hTr : RdOK x.l.base (8 * x.l.ws.length) := RdOK.of_wr hT
  xrun hk
  rw [lkey_eq hdi h9 hsid hok.gen_lt, PmGet.cnt_eq (by omega)]
  generalize hR : x.l.base + ((11400714819323198485#64 * x.l.key x.sid x.h) >>> (59 - x.l.lg) &&&
    18446744073709551584#64) = rr
  have hr : rr.toNat = x.l.base.toNat + 32 * x.l.set x.sid x.h := by
    rw [← hR, BitVec.toNat_add, PmGet.off_eq (by omega)]
    show (x.l.base.toNat + 32 * ((HC * x.l.key x.sid x.h).toNat / 2 ^ (64 - x.l.lg))) % 2 ^ 64 = _
    unfold LImg.set
    rw [Nat.mod_eq_of_lt (by unfold LImg.set at hj; omega)]
  clear hR
  have hw32 : x.l.base.toNat + 32 * x.l.set x.sid x.h + 32 < 2 ^ 64 := by omega
  have i0 : (rr - x.l.base).toNat / 8 = 4 * x.l.set x.sid x.h := by
    rw [PmGet.idx0 hr hw32]; omega
  have i8 : (rr + 8#64 - x.l.base).toNat / 8 = 4 * x.l.set x.sid x.h + 1 := by
    rw [PmGet.idxc 8 (by decide) hr hw32]; omega
  have i16 : (rr + 16#64 - x.l.base).toNat / 8 = 4 * x.l.set x.sid x.h + 2 := by
    rw [PmGet.idxc 16 (by decide) hr hw32]; omega
  have i24 : (rr + 24#64 - x.l.base).toNat / 8 = 4 * x.l.set x.sid x.h + 3 := by
    rw [PmGet.idxc 24 (by decide) hr hw32]; omega
  xrun hk
  xend
  refine leaf_ret (P := LCells t.regs.r14.toBitVec (x.l.put x.sid x.h t.regs.rdx.toBitVec) ∗
      ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)) rfl ?_ hdf
    ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept trivial ?_
  · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
  · rw [i0, i8, i16, i24, hsp, h14, hdx] at hm
    simp only [LImg.put, LImg.word, LCells, memRegion_zero, SepProp.emp_sepConj]
    xsep hm

/-- **`lm_put` meets its contract** at the text it was read from. -/
theorem lmPut_meets_code {k : Nat} (hk : XInfixAt lmPutCode k) :
    lmPutC.Meets 0 (Kraken.Labels.label! "lm_put") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (lcuts x R ra t).runs_label (fun | .entry => r_lmPut hk x R ra t)
    .entry rfl ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc,
      hstk.ret (by decide)⟩ hmem

end LmPut

end ConLecheX86.Prove.Kept
