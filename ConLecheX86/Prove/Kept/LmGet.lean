import ConLecheX86.Prove.Kept.LmGetC
import X86WP.Heap.FldSimp
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86Text.Checker5
import ConLecheX86Text.F8Tower1

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Kept.LmGet

def b0 : Program := ⸨prog|
lm_get:
  movl %edi, %edx
  movl %r9d, %eax
  shlq $32, %rax
  orq %rax, %rdx
  movl 528(%r14), %eax
  shlq $35, %rax
  orq %rax, %rdx
  movabsq $11400714819323198485, %rax
  imulq %rdx, %rax
  movzbl 664(%r14), %ecx
  shrq %cl, %rax
  andq $-32, %rax
  addq 1480(%r14), %rax
  cmpq %rdx, 0(%rax)
  jne lm_get__way1
  movl 8(%rax), %eax
  retq⸩

def b1 : Program := ⸨prog|
lm_get__way1:
  cmpq %rdx, 16(%rax)
  jne lm_get__miss
  movl 24(%rax), %eax
  retq⸩

def b2 : Program := ⸨prog|
lm_get__miss:
  xorl %eax, %eax
  retq⸩

def code : Program := b0 ++ b1 ++ b2

variable [XHost]

inductive Cut | entry

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "lm_get"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        lmGetC.args x s ∧ lmGetC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (lmGetC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

/-- A return: what the contract's outcome asks, from the result and the memory. -/
theorem lg_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec.toNat = x.l.get x.sid x.h)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((LCells t.regs.r14.toBitVec x.l ∗
        ((t.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 x.l.gen)) ∗ R)) :
    lmGetC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [lmGetC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left ?_)) hm
  exact SepProp.pure_intro hres

omit [XHost] in
/-- A register's low half, zero-extended (`movl %r32, %r32`): `BitVec.ofNat 64` of its low 32 bits. -/
theorem zext32 {r : BitVec 64} {v : Nat} (h : r.toNat % 2 ^ 32 = v) :
    BitVec.setWidth 64 (BitVec.setWidth 32 r) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- The generation cell's value, zero-extended (`movl 528(%r14), %eax`). -/
theorem gen64 {g : Nat} (hg : g < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 g) = BitVec.ofNat 64 g := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- **The text's key is `LImg.key`**: `h | sid << 32 | gen << 35` with two `or`s is the sum, since `h < 2 ^ 32`
and `sid < 8` keep the three fields apart (the gen's bits above 2^64 are lost on both sides). -/
theorem key_eq (l : LImg) {h sid : Nat} (hh : h < 2 ^ 32) (hs : sid < 8) :
    (BitVec.ofNat 64 h ||| BitVec.ofNat 64 sid <<< 32 ||| BitVec.ofNat 64 l.gen <<< 35) = l.key sid h := by
  apply BitVec.eq_of_toNat_eq
  rw [LImg.key, BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.shiftLeft_eq]
  have e0 : h % 2 ^ 64 = h := Nat.mod_eq_of_lt (by omega)
  have e1 : sid % 2 ^ 64 * 2 ^ 32 % 2 ^ 64 = 2 ^ 32 * sid := by omega
  have e2 : l.gen % 2 ^ 64 * 2 ^ 35 % 2 ^ 64 = 2 ^ 35 * (l.gen % 2 ^ 29) := by
    have h64 : (2 : Nat) ^ 64 = 2 ^ 35 * 2 ^ 29 := Nat.pow_add 2 35 29
    rw [Nat.mul_comm (l.gen % 2 ^ 64), h64, Nat.mul_mod_mul_left,
      Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ _)]
  rw [e0, e1, e2, Nat.or_comm h, ← Nat.two_pow_add_eq_or_of_lt hh, Nat.or_comm,
    ← Nat.two_pow_add_eq_or_of_lt (by omega : 2 ^ 32 * sid + h < 2 ^ 35)]
  omega

omit [XHost] in
theorem cnt_eq {lg : Nat} (hlg : lg ≤ 26) :
    (BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.setWidth 8 (BitVec.ofNat 64 (59 - lg)))))).toNat &&& 63 = 59 - lg := by
  rw [show (63 : Nat) = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  omega

omit [XHost] in
theorem and_m32 (y : BitVec 64) : (y &&& 18446744073709551584#64).toNat = 32 * (y.toNat / 32) := by
  rw [show (18446744073709551584#64 : BitVec 64) = BitVec.allOnes 64 <<< 5 by decide,
    ← BitVec.shiftLeft_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have := y.isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

omit [XHost] in
theorem off_eq {lg : Nat} (hlg : lg ≤ 26) (y : BitVec 64) :
    ((y >>> (59 - lg)) &&& 18446744073709551584#64).toNat = 32 * (y.toNat / 2 ^ (64 - lg)) := by
  rw [and_m32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  rw [show 2 ^ (64 - lg) = 2 ^ (59 - lg) * 32 by
    rw [show (32 : Nat) = 2 ^ 5 by decide, ← Nat.pow_add]; congr 1; omega]

omit [XHost] in
theorem set_lt (l : LImg) (sid h : Nat) (hlg : l.lg ≤ 26) : l.set sid h < 2 ^ l.lg := by
  unfold LImg.set
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
    show l.lg + (64 - l.lg) = 64 by omega]
  exact (HC * l.key sid h).isLt

omit [XHost] in
theorem idxc {r base : BitVec 64} {j : Nat} (c : Nat) (hc : c < 32)
    (hr : r.toNat = base.toNat + 32 * j) (hw : base.toNat + 32 * j + 32 < 2 ^ 64) :
    (r + BitVec.ofNat 64 c - base).toNat = 32 * j + c := by
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hr]
  have := base.isLt
  omega

omit [XHost] in
theorem idx0 {r base : BitVec 64} {j : Nat}
    (hr : r.toNat = base.toNat + 32 * j) (hw : base.toNat + 32 * j + 32 < 2 ^ 64) :
    (r - base).toNat = 32 * j := by
  rw [BitVec.toNat_sub, hr]
  have := base.isLt
  omega

omit [XHost] in
theorem ne_of_beq {n : Nat} {w v : BitVec n} (h : (w == v) = false) : w ≠ v := fun h' => by
  rw [h', beq_self_eq_true] at h; exact Bool.noConfusion h

omit [XHost] in
theorem way_hit {l : LImg} {o sid h : Nat} (hk : l.ws.getD o 0#64 = l.key sid h) :
    l.wayRead o sid h = some ((l.ws.getD (o + 1) 0#64).toNat % 2 ^ 32) := by
  unfold LImg.wayRead LImg.word; rw [if_pos hk]

omit [XHost] in
theorem way_miss {l : LImg} {o sid h : Nat} (hk : l.ws.getD o 0#64 ≠ l.key sid h) :
    l.wayRead o sid h = none := by
  unfold LImg.wayRead LImg.word; rw [if_neg hk]

omit [XHost] in
theorem get_w0 {l : LImg} {sid h v : Nat} (h0 : l.wayRead (4 * l.set sid h) sid h = some v) :
    l.get sid h = v := by
  unfold LImg.get; rw [h0]

omit [XHost] in
theorem get_w1 {l : LImg} {sid h v : Nat} (h0 : l.wayRead (4 * l.set sid h) sid h = none)
    (h1 : l.wayRead (4 * l.set sid h + 2) sid h = some v) : l.get sid h = v := by
  unfold LImg.get; rw [h0, h1]

omit [XHost] in
theorem get_miss {l : LImg} {sid h : Nat} (h0 : l.wayRead (4 * l.set sid h) sid h = none)
    (h1 : l.wayRead (4 * l.set sid h + 2) sid h = none) : l.get sid h = 0 := by
  unfold LImg.get; rw [h0, h1]

set_option maxHeartbeats 1000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (lmGetC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, hdi, hr9, hs8⟩, ⟨hS, hB⟩, hrs⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [lmGetC_pre]
  simp only [LCells]
  rw [← h14]
  have hlg : x.l.lg ≤ 26 := by have := hok.lg_le; omega
  have hlen := hok.len
  have hwrap := hok.wrap
  have hgen := hok.gen_lt
  have hh : x.h < 2 ^ 32 := by omega
  have hset := set_lt x.l x.sid x.h hlg
  have hj : 4 * x.l.set x.sid x.h + 3 < x.l.ws.length := by
    rw [hlen]; omega
  xrun hk
  rw [zext32 hdi, zext32 hr9, gen64 hgen, key_eq x.l hh hs8, cnt_eq hlg]
  generalize hR : x.l.base + ((11400714819323198485#64 * x.l.key x.sid x.h) >>> (59 - x.l.lg) &&&
    18446744073709551584#64) = r
  have hr : r.toNat = x.l.base.toNat + 32 * x.l.set x.sid x.h := by
    rw [← hR, BitVec.toNat_add, off_eq hlg]
    show (x.l.base.toNat + 32 * ((HC * x.l.key x.sid x.h).toNat / 2 ^ (64 - x.l.lg))) % 2 ^ 64 = _
    show (x.l.base.toNat + 32 * x.l.set x.sid x.h) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega)]
  clear hR
  have hw32 : x.l.base.toNat + 32 * x.l.set x.sid x.h + 32 < 2 ^ 64 := by omega
  have i0 : (r - x.l.base).toNat / 8 = 4 * x.l.set x.sid x.h := by rw [idx0 hr hw32]; omega
  have i8 : (r + 8#64 - x.l.base).toNat / 8 = 4 * x.l.set x.sid x.h + 1 := by
    rw [idxc 8 (by decide) hr hw32]; omega
  have i8m : (r + 8#64 - x.l.base).toNat % 8 = 0 := by rw [idxc 8 (by decide) hr hw32]; omega
  have i16 : (r + 16#64 - x.l.base).toNat / 8 = 4 * x.l.set x.sid x.h + 2 := by
    rw [idxc 16 (by decide) hr hw32]; omega
  have i24 : (r + 24#64 - x.l.base).toNat / 8 = 4 * x.l.set x.sid x.h + 2 + 1 := by
    rw [idxc 24 (by decide) hr hw32]; omega
  have i24m : (r + 24#64 - x.l.base).toNat % 8 = 0 := by rw [idxc 24 (by decide) hr hw32]; omega
  xrun hk
  ·
    have hk0 : x.l.ws.getD ((r - x.l.base).toNat / 8) 0#64 = x.l.key x.sid x.h := by assumption
    rw [i0] at hk0
    xend
    refine lg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ?_ ?_
    · rw [get_w0 (way_hit hk0)]
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, i8, i8m, Nat.mul_zero, Nat.shiftRight_zero]
      omega
    · rw [hsp, h14] at hm; simp only [LCells]; xsep hm
  ·
    have hk0 : (x.l.ws.getD ((r - x.l.base).toNat / 8) 0#64 == x.l.key x.sid x.h) = false := by assumption
    have hk1 : x.l.ws.getD ((r + 16#64 - x.l.base).toNat / 8) 0#64 = x.l.key x.sid x.h := by assumption
    rw [i0] at hk0
    rw [i16] at hk1
    have h0 := way_miss (ne_of_beq hk0) (l := x.l)
    xend
    refine lg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ?_ ?_
    · rw [get_w1 h0 (way_hit hk1)]
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, i24, i24m, Nat.mul_zero, Nat.shiftRight_zero]
      omega
    · rw [hsp, h14] at hm; simp only [LCells]; xsep hm
  ·
    have hk0 : (x.l.ws.getD ((r - x.l.base).toNat / 8) 0#64 == x.l.key x.sid x.h) = false := by assumption
    have hk1 : (x.l.ws.getD ((r + 16#64 - x.l.base).toNat / 8) 0#64 == x.l.key x.sid x.h) = false := by
      assumption
    rw [i0] at hk0
    rw [i16] at hk1
    have h0 := way_miss (ne_of_beq hk0) (l := x.l)
    have h1 := way_miss (ne_of_beq hk1) (l := x.l)
    xend
    refine lg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ?_ ?_
    · show (0#64 : BitVec 64).toNat = _
      rw [get_miss h0 h1] <;> rfl
    · rw [hsp, h14] at hm; simp only [LCells]; xsep hm

end ConLecheX86.Prove.Kept.LmGet

namespace ConLecheX86.Prove.Kept.LmGet

variable [XHost]

/-- **`lm_get` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem lmGet_meets_code {k : Nat} (hk : XInfixAt code k) :
    lmGetC.Meets 0 (Kraken.Labels.label! "lm_get") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

end ConLecheX86.Prove.Kept.LmGet
