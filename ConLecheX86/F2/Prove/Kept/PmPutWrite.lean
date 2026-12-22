import ConLecheX86.F2.Prove.Kept.PmPut
import ConLecheX86.Prove.Kept.PutView
import ConLecheX86.Prove.Kept.PairView
import ConLecheX86.Prove.Kept.PmGetC
import ConLecheX86.Prove.Kept.PmGet
import X86WP.Heap.FldSimp
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.PmPut

open ConLecheX86.Prove.Kept

def b0 : Program := ⸨prog|
pm_put:
  testl $1024, 0(%r15,%rdi,4)
  jne pm_put__fresh
  testl $1024, 0(%r15,%rsi,4)
  jne pm_put__fresh⸩

def b1 : Program := ⸨prog|
pm_put__write:
  xorl %r11d, %r11d⸩

def b1s : Program := ⸨prog|
pm_put__store:
  movq %rsi, %r8
  shlq $32, %r8
  orq %rdi, %r8
  movabsq $11400714819323198485, %rax
  imulq %r8, %rax
  movzbl 600(%r14), %ecx
  shrq %cl, %rax
  andq $-32, %rax
  addq 896(%r14), %rax
  movzbl 1240(%r14), %ecx
  andl $1, %edx
  addl $1, %edx
  shll $8, %ecx
  orl %ecx, %edx
  orq %r11, %rdx
  movq 0(%rax), %r9
  movq 8(%rax), %r10
  movq %r9, 16(%rax)
  movq %r10, 24(%rax)
  movq %r8, 0(%rax)
  movq %rdx, 8(%rax)
  retq⸩

def b2 : Program := ⸨prog|
pm_put__fresh:
  pushq %rdi
  pushq %rsi
  pushq %rdx
  testl $1024, 0(%r15,%rdi,4)
  je pm_put__fresh_b
  callq kr_fresh
  movq 16(%rsp), %rdi
  testl $1024, 0(%r15,%rdi,4)
  jne pm_put__skip⸩

def b3 : Program := ⸨prog|
pm_put__fresh_b:
  movq 8(%rsp), %rdi
  testl $1024, 0(%r15,%rdi,4)
  je pm_put__fresh_ok
  callq kr_fresh
  movq 8(%rsp), %rdi
  testl $1024, 0(%r15,%rdi,4)
  jne pm_put__skip⸩

def b4 : Program := ⸨prog|
pm_put__fresh_ok:
  popq %rdx
  popq %rsi
  popq %rdi
  jmp pm_put__write⸩

def b5 : Program := ⸨prog|
pm_put__skip:
  popq %rdx
  popq %rsi
  popq %rdi
  cmpq $0, 536(%r14)
  je pm_put__ret
  movl 528(%r14), %r11d
  shlq $24, %r11
  orq $2, %r11
  shlq $8, %r11
  jmp pm_put__store⸩

def b6 : Program := ⸨prog|
pm_put__ret:
  retq⸩

def code : Program := b0 ++ b1 ++ b1s ++ b2 ++ b3 ++ b4 ++ b5 ++ b6

variable [XHost]

/-- The end of the piece: a return to `ra` from the state `s0` at `pm_put__write`, with `rsp` one cell above, the
callee-saved registers, DF and `Kept` as at `s0`, and the PAIR image `p'` in place of the one at `s0`. -/
def Done (s0 : MachineData) (ra : Int64) (p' : PairImg) (e : Bool) (F : SepProp) : MachineState → Prop :=
  fun st =>
  st.pc = ra ∧ st.data.regs.rsp.toBitVec = s0.regs.rsp.toBitVec + 8#64 ∧
    Kraken.X64.SysV.SavedRegs s0 st.data ∧ st.data.df = s0.df ∧ Kept s0 st.data ∧
    st.data.dmem ⊨ (s0.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((PairCells s0.regs.r14.toBitVec p' ∗ TowerCell s0.regs.r14.toBitVec e) ∗ F)

omit [XHost] in
/-- The value qword `pm_put__write` forms in `rdx`: `(rdx & 1) + 1 | tower << 8`, zero-extended. -/
theorem val_eq {rdx : BitVec 64} {e r : Bool} (hdx : rdx.toNat % 2 = r.toNat) :
    BitVec.setWidth 64 ((BitVec.setWidth 32 rdx &&& 1#32) + 1#32 |||
      BitVec.setWidth 32 (BitVec.setWidth 8 (BitVec.ofNat 64 e.toNat)) <<< 8) = PairImg.val e r := by
  have h1 : BitVec.setWidth 32 rdx &&& 1#32 = BitVec.ofNat 32 r.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.and_one_is_mod]
    have := Bool.toNat_le r
    omega
  rw [h1]
  cases e <;> cases r <;> decide

omit [XHost] in
/-- The tag that `pm_put__skip` forms: the phase bit in the tower byte, the generation in the upper half. -/
theorem tag_eq {g : Nat} (hg : g < 2 ^ 32) :
    ((BitVec.setWidth 64 (BitVec.ofNat 32 g) <<< 24 ||| 2#64) <<< 8).toNat = 512 + 2 ^ 32 * g := by
  have e1 : (BitVec.setWidth 64 (BitVec.ofNat 32 g)).toNat = g := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have e2 : (BitVec.setWidth 64 (BitVec.ofNat 32 g) <<< 24 ||| 2#64).toNat = 2 ^ 24 * g + 2 := by
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, e1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
      show (2#64 : BitVec 64).toNat = 2 from rfl, show g * 2 ^ 24 = 2 ^ 24 * g by omega,
      ← Nat.two_pow_add_eq_or_of_lt (by decide : 2 < 2 ^ 24)]
  rw [BitVec.toNat_shiftLeft, e2, Nat.shiftLeft_eq]
  omega

omit [XHost] in
/-- The value word of a phase entry is the lasting one with the tag. -/
theorem valP_eq (e r : Bool) {g : Nat} (hg : g < 2 ^ 32) :
    PairImg.val e r ||| ((BitVec.setWidth 64 (BitVec.ofNat 32 g) <<< 24 ||| 2#64) <<< 8) = PairImg.valP e r g := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, tag_eq hg, PairImg.valP_toNat e r hg]
  have hv : (PairImg.val e r).toNat = r.toNat + 1 + 256 * e.toNat := by cases e <;> cases r <;> rfl
  have hlt : (PairImg.val e r).toNat < 2 ^ 9 := by rw [hv]; have := Bool.toNat_le e; have := Bool.toNat_le r; omega
  rw [show 512 + 2 ^ 32 * g = 2 ^ 9 * (1 + 2 ^ 23 * g) by omega, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt hlt, hv]
  omega

def putV (p : PairImg) (a b : Nat) (v : BitVec 64) : PairImg :=
  let j := 4 * p.set a b
  { p with ws := (((p.ws.set (j + 2) (p.word j)).set (j + 3) (p.word (j + 1))).set j (PairImg.key a b)).set (j + 1) v }

/-- The labels at which the piece may be entered: the write of a lasting entry, the store with a value word `v`. -/
inductive WCut | write | store (v : BitVec 64)

/-- What holds at both: the registers of the write. -/
def WArgs (s0 : MachineData) (p : PairImg) (a b : Nat) (r : Bool) (s : MachineData) : Prop :=
  s.regs.rsp = s0.regs.rsp ∧ Kraken.X64.SysV.SavedRegs s0 s ∧ s.df = s0.df ∧ Kept s0 s ∧
    PairOK p ∧ s.regs.rdi.toBitVec.toNat = a ∧ a < 2 ^ 32 ∧ s.regs.rsi.toBitVec.toNat % 2 ^ 32 = b ∧
    s.regs.rdx.toBitVec.toNat % 2 = r.toNat ∧ RdOK s.regs.r14.toBitVec 4096 ∧
    WrOK p.base (8 * p.ws.length) ∧ RdOK s.regs.rsp.toBitVec 8

/-- The cut table of the piece; `s0` is the state the piece starts in, `p'` the PAIR at its end. -/
def wcuts (s0 : MachineData) (p p' : PairImg) (e : Bool) (a b : Nat) (r : Bool) (F : SepProp) (ra : Int64) :
    Cuts WCut where
  lab | .write => "pm_put__write" | .store _ => "pm_put__store"
  pre
    | .write => fun s => WArgs s0 p a b r s ∧ p' = putV p a b (PairImg.val e r)
    | .store v => fun s => WArgs s0 p a b r s ∧ p' = putV p a b v ∧ PairImg.val e r ||| s.regs.r11.toBitVec = v
  mem _ := fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((PairCells s0.regs.r14.toBitVec p ∗ TowerCell s0.regs.r14.toBitVec e) ∗ F))
  meas
    | .write => fun _ => 1
    | .store _ => fun _ => 0

theorem r_write {k : Nat} (hk : XInfixAt code k) (s0 : MachineData) (p p' : PairImg) (e : Bool) (a b : Nat)
    (r : Bool) (F : SepProp) (ra : Int64) :
    (wcuts s0 p p' e a b r F ra).Region (Done s0 ra p' e F) .write := by
  xenter hk
  obtain ⟨hw, hp'⟩ := hpre
  xrun hk
  xcut (.store (PairImg.val e r))
  · exact ⟨hw, hp', by simp⟩
  · exact hm

set_option maxHeartbeats 1000000 in
theorem r_store {k : Nat} (hk : XInfixAt code k) (s0 : MachineData) (p p' : PairImg) (e : Bool) (a b : Nat)
    (r : Bool) (F : SepProp) (ra : Int64) (v : BitVec 64) :
    (wcuts s0 p p' e a b r F ra).Region (Done s0 ra p' e F) (.store v) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hok, hdi, ha, hsi, hdx, hS, hP, hrs⟩, hp', hv⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [PairCells, TowerCell]
  rw [← h14]
  have hlg := hok.lg_le
  have hlen := hok.len
  have hwrap := hok.wrap
  have hset := PmGet.set_lt p a b hlg
  have hj : 4 * p.set a b + 3 < p.ws.length := by
    rw [hlen]; unfold PairImg.n; omega
  xrun hk
  rw [PmGet.key_eq hdi ha hsi, PmGet.cnt_eq hlg, val_eq hdx, hv]
  generalize hR : p.base + ((11400714819323198485#64 * PairImg.key a b) >>> (59 - p.lg) &&&
    18446744073709551584#64) = rr
  have hr : rr.toNat = p.base.toNat + 32 * p.set a b := by
    rw [← hR, BitVec.toNat_add, PmGet.off_eq hlg]
    show (p.base.toNat + 32 * ((HC * PairImg.key a b).toNat / 2 ^ (64 - p.lg))) % 2 ^ 64 = _
    unfold PairImg.set
    rw [Nat.mod_eq_of_lt (by unfold PairImg.set at hj; omega)]
  clear hR
  have hw32 : p.base.toNat + 32 * p.set a b + 32 < 2 ^ 64 := by omega
  have i0 : (rr - p.base).toNat / 8 = 4 * p.set a b := by rw [PmGet.idx0 hr hw32]; omega
  have i8 : (rr + 8#64 - p.base).toNat / 8 = 4 * p.set a b + 1 := by
    rw [PmGet.idxc 8 (by decide) hr hw32]; omega
  have i16 : (rr + 16#64 - p.base).toNat / 8 = 4 * p.set a b + 2 := by
    rw [PmGet.idxc 16 (by decide) hr hw32]; omega
  have i24 : (rr + 24#64 - p.base).toNat / 8 = 4 * p.set a b + 3 := by
    rw [PmGet.idxc 24 (by decide) hr hw32]; omega
  xrun hk
  xend
  dsimp only [Done]
  refine ⟨rfl, by rw [hsp], ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ?_⟩
  rw [i0, i8, i16, i24, hsp, h14] at hm
  subst hp'
  simp only [putV, PairImg.word, PairCells, TowerCell]
  xsep hm

/-- **The piece from `pm_put__write`**: with the key `a < 2^32` in `rdi`, `b` in `esi`, the verdict `r` in bit 0
of `edx`, the PAIR image `p` (`PairOK`), the tower cell, any frame `F`, the return cell holding `ra`, and the
access facts, every run returns to `ra` with the image `p.put e a b r`. -/
theorem write_runs {k : Nat} (hk : XInfixAt code k) {s : MachineData} {m : DataMem} {p : PairImg} {e : Bool}
    {a b : Nat} {r : Bool} {F : SepProp} {ra : Int64}
    (hok : PairOK p) (hdi : s.regs.rdi.toBitVec.toNat = a) (ha : a < 2 ^ 32)
    (hsi : s.regs.rsi.toBitVec.toNat % 2 ^ 32 = b) (hdx : s.regs.rdx.toBitVec.toNat % 2 = r.toNat)
    (hS : RdOK s.regs.r14.toBitVec 4096) (hP : WrOK p.base (8 * p.ws.length))
    (hrs : RdOK s.regs.rsp.toBitVec 8)
    (hm : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((PairCells s.regs.r14.toBitVec p ∗ TowerCell s.regs.r14.toBitVec e) ∗ F)) :
    Runs (Kraken.Labels.label! "pm_put__write") { s with dmem := m } (Done s ra (p.put e a b r) e F) :=
  (wcuts s p (p.put e a b r) e a b r F ra).runs_label (fun
      | .write => r_write hk s p _ e a b r F ra
      | .store v => r_store hk s p _ e a b r F ra v) .write rfl
    ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl, rfl⟩, hok, hdi, ha, hsi, hdx, hS, hP, hrs⟩, rfl⟩ hm

/-- **The piece from `pm_put__store`** with the phase tag of the generation `g` in `r11`: the image `p.putP e a b r g`. -/
theorem store_runs {k : Nat} (hk : XInfixAt code k) {s : MachineData} {m : DataMem} {p : PairImg} {e : Bool}
    {a b : Nat} {r : Bool} {g : Nat} {F : SepProp} {ra : Int64} (hg : g < 2 ^ 32)
    (h11 : s.regs.r11.toBitVec = (BitVec.setWidth 64 (BitVec.ofNat 32 g) <<< 24 ||| 2#64) <<< 8)
    (hok : PairOK p) (hdi : s.regs.rdi.toBitVec.toNat = a) (ha : a < 2 ^ 32)
    (hsi : s.regs.rsi.toBitVec.toNat % 2 ^ 32 = b) (hdx : s.regs.rdx.toBitVec.toNat % 2 = r.toNat)
    (hS : RdOK s.regs.r14.toBitVec 4096) (hP : WrOK p.base (8 * p.ws.length))
    (hrs : RdOK s.regs.rsp.toBitVec 8)
    (hm : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((PairCells s.regs.r14.toBitVec p ∗ TowerCell s.regs.r14.toBitVec e) ∗ F)) :
    Runs (Kraken.Labels.label! "pm_put__store") { s with dmem := m } (Done s ra (p.putP e a b r g) e F) :=
  (wcuts s p (p.putP e a b r g) e a b r F ra).runs_label (fun
      | .write => r_write hk s p _ e a b r F ra
      | .store v => r_store hk s p _ e a b r F ra v) (.store (PairImg.valP e r g)) rfl
    ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl, rfl⟩, hok, hdi, ha, hsi, hdx, hS, hP, hrs⟩, rfl,
      by show PairImg.val e r ||| s.regs.r11.toBitVec = _; rw [h11]; exact valP_eq e r hg⟩ hm

/-! ## From `pm_put__skip`: a key's bit stays set -/

inductive SCut | skip

/-- The memory beside the PAIR and the tower: the three pushed words, the two overlay words, the caller's frame. -/
def SFrame (S r a64 b64 c64 ovl : BitVec 64) (g : Nat) (F : SepProp) : SepProp :=
  ((r - 24#64) ↦₆₄ c64) ∗ ((r - 16#64) ↦₆₄ b64) ∗ ((r - 8#64) ↦₆₄ a64) ∗ GenCell S g ∗ ((S + 536#64) ↦₆₄ ovl) ∗ F

/-- The cut table of the piece; `s0` has the registers of the entry, `rsp` at the return cell. -/
def scuts (s0 : MachineData) (p : PairImg) (e : Bool) (a b : Nat) (r : Bool) (g : Nat) (a64 b64 c64 ovl : BitVec 64)
    (F : SepProp) (ra : Int64) : Cuts SCut where
  lab | .skip => "pm_put__skip"
  pre
    | .skip => fun s => s.regs.rsp = { toBitVec := s0.regs.rsp.toBitVec - 24#64 } ∧ Kraken.X64.SysV.SavedRegs s0 s ∧
        s.df = s0.df ∧ Kept s0 s ∧ PairOK p ∧ a64.toNat = a ∧ a < 2 ^ 32 ∧ b64.toNat % 2 ^ 32 = b ∧
        c64.toNat % 2 = r.toNat ∧ g < 2 ^ 32 ∧ RdOK s0.regs.r14.toBitVec 4096 ∧ WrOK p.base (8 * p.ws.length) ∧
        RdOK (s0.regs.rsp.toBitVec - 24#64) 32
  mem _ := fun _ => SepProp.Satisfies ((s0.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((PairCells s0.regs.r14.toBitVec p ∗ TowerCell s0.regs.r14.toBitVec e) ∗
          SFrame s0.regs.r14.toBitVec s0.regs.rsp.toBitVec a64 b64 c64 ovl g F))
  meas _ := fun _ => 0

set_option maxHeartbeats 1000000 in
theorem r_skip {k : Nat} (hk : XInfixAt code k) (s0 : MachineData) (p : PairImg) (e : Bool) (a b : Nat) (r : Bool)
    (g : Nat) (a64 b64 c64 ovl : BitVec 64) (F : SepProp) (ra : Int64) :
    (scuts s0 p e a b r g a64 b64 c64 ovl F ra).Region
      (Done s0 ra (if ovl = 0#64 then p else p.putP e a b r g) e
        (SFrame s0.regs.r14.toBitVec s0.regs.rsp.toBitVec a64 b64 c64 ovl g F)) .skip := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hok, ha64, ha, hb64, hc64, hg, hS, hP, hst⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hs : s0.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  have e1 : s0.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := by rw [hs]; bv_omega
  have e2 : s0.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hs]; bv_omega
  have e3 : s0.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hs]; bv_omega
  simp only [SFrame, GenCell, PairCells, TowerCell]
  rw [e1] at hst
  rw [← h14] at hS
  rw [e1, e2, e3, hs, ← h14]
  xrun hk stops ["pm_put__store"]
  ·
    have h0 : ¬ ovl = 0#64 := by have h : (ovl == 0#64) = false := by assumption
                                 simpa using h
    refine exit_runs (fun m hm => ?_)
    refine runs_trans (store_runs hk (F := (s.regs.rsp.toBitVec ↦₆₄ c64) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ b64) ∗
      ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ a64) ∗ ((s.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 g) ∗
        ((s.regs.r14.toBitVec + 536#64) ↦₆₄ ovl) ∗ F) (p := p) (e := e) (ra := ra) hg rfl hok ha64 ha hb64 hc64 hS hP
        (by simpa using hst.sub 24 8 (by decide)) ?_) (fun st hd => ?_)
    · simp only [PairCells, TowerCell]
      xsep hm
    · obtain ⟨hpc, hrsp, ⟨g1, g2, g3, g4, g5, g6⟩, hdf', ⟨j1, j2, j3, j4⟩, hm'⟩ := hd
      obtain ⟨k1, k2, k3, k4⟩ := hkept
      rw [hpc]
      refine Runs.done (Or.inl ?_)
      dsimp only [Done]
      rw [ite_eq_right h0, hs, ← h14]
      exact ⟨rfl, hrsp, ⟨g1.trans hbx, g2.trans hbp, g3.trans h12, g4.trans h13, g5.trans h14, g6.trans h15⟩,
        hdf'.trans hdf, ⟨j1.trans k1, j2.trans k2, j3.trans k3, j4.trans k4⟩, hm'⟩
  ·
    have h0 : ovl = 0#64 := by assumption
    xend
    dsimp only [Done]
    rw [ite_eq_left h0, hs, ← h14]
    refine ⟨rfl, by show s.regs.rsp.toBitVec + 32#64 = _; bv_omega, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ?_⟩
    simp only [PairCells, TowerCell]
    xsep hm

/-- **The piece from `pm_put__skip`**: the three pushed words come back; the image is unchanged where no overlay is in use
(`ovl = 0`), else it has the phase entry of the generation `g`. -/
theorem skip_runs {k : Nat} (hk : XInfixAt code k) {s0 s : MachineData} {m : DataMem} {p : PairImg} {e : Bool}
    {a b : Nat} {r : Bool} {g : Nat} {a64 b64 c64 ovl : BitVec 64} {F : SepProp} {ra : Int64}
    (hsp : s.regs.rsp = { toBitVec := s0.regs.rsp.toBitVec - 24#64 }) (hsaved : Kraken.X64.SysV.SavedRegs s0 s)
    (hdf : s.df = s0.df) (hkept : Kept s0 s) (hok : PairOK p) (ha64 : a64.toNat = a) (ha : a < 2 ^ 32)
    (hb64 : b64.toNat % 2 ^ 32 = b) (hc64 : c64.toNat % 2 = r.toNat) (hg : g < 2 ^ 32)
    (hS : RdOK s0.regs.r14.toBitVec 4096) (hP : WrOK p.base (8 * p.ws.length))
    (hst : RdOK (s0.regs.rsp.toBitVec - 24#64) 32)
    (hm : m ⊨ (s0.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((PairCells s0.regs.r14.toBitVec p ∗ TowerCell s0.regs.r14.toBitVec e) ∗
          SFrame s0.regs.r14.toBitVec s0.regs.rsp.toBitVec a64 b64 c64 ovl g F)) :
    Runs (Kraken.Labels.label! "pm_put__skip") { s with dmem := m }
      (Done s0 ra (if ovl = 0#64 then p else p.putP e a b r g) e
        (SFrame s0.regs.r14.toBitVec s0.regs.rsp.toBitVec a64 b64 c64 ovl g F)) :=
  (scuts s0 p e a b r g a64 b64 c64 ovl F ra).runs_label
    (fun | .skip => r_skip hk s0 p e a b r g a64 b64 c64 ovl F ra) .skip rfl
    ⟨hsp, hsaved, hdf, hkept, hok, ha64, ha, hb64, hc64, hg, hS, hP, hst⟩ hm

end ConLecheX86.F2.Prove.Kept.PmPut
