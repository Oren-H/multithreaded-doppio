import X86WP.Loop.Tactic
import Kraken.X64.Parser
import X86WP.Heap.Store
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Kept.Direct
import ConLecheX86Text.F8BMemo1
import ConLecheX86.Prove.Kept.Ret

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt RdOK WrOK)

namespace ConLecheX86.Prove.Kept

def leqvGetB0 : Program := ⸨prog|
leqv_get:
  movq %rsi, %rax
  shlq $32, %rax
  orq %rdi, %rax
  movabsq $11400714819323198485, %rdx
  imulq %rax, %rdx
  movzbl 632(%r14), %ecx
  shrq %cl, %rdx
  andq 624(%r14), %rdx
  addq 912(%r14), %rdx
  cmpq (%rdx), %rax
  jne leqv_get__miss
  movl 8(%rdx), %eax
  retq⸩

def leqvGetMiss : Program := ⸨prog|
leqv_get__miss:
  xorl %eax, %eax
  retq⸩

def leqvGetCode : Program := leqvGetB0 ++ leqvGetMiss

/-- The key word of a level pair. -/
def keyW (u v : Nat) : BitVec 64 := BitVec.ofNat 64 (u + v * 2 ^ 32)

/-- What `leqv_get` returns: the low half of the value word of the key's slot when its key word is the key. -/
def leqvRead (t : DImg) (u v : Nat) : Nat :=
  if t.w0 (t.slotOf (HCB * keyW u v)) = keyW u v then (t.w1 (t.slotOf (HCB * keyW u v))).toNat % 2 ^ 32 else 0

structure LArgs where
  tab : DImg
  u : Nat
  v : Nat

variable [XHost]

def leqvGetC : Contract LArgs where
  pre x t := DCells t.regs.r14.toBitVec 912#64 624#64 632#64 x.tab
  args x t := t.regs.rdi.toBitVec.toNat = x.u ∧ t.regs.rsi.toBitVec.toNat = x.v ∧ x.u < 2 ^ 32 ∧
    x.v < 2 ^ 32 ∧ DOK x.tab
  post x t _ := DCells t.regs.r14.toBitVec 912#64 624#64 632#64 x.tab
  res x _ s := s.regs.rax.toBitVec.toNat = leqvRead x.tab x.u x.v
  acc x t := RdOK t.regs.r14.toBitVec 4096 ∧ RdOK x.tab.base (16 * x.tab.cap)

theorem leqvGetC_pre (x : LArgs) (t : MachineData) :
    leqvGetC.pre x t.noMem = DCells t.regs.r14.toBitVec 912#64 624#64 632#64 x.tab := rfl

inductive LCut | entry

def lcuts (x : LArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts LCut where
  lab | .entry => "leqv_get"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        leqvGetC.args x s ∧ leqvGetC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (leqvGetC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

theorem r_leqvGet {k : Nat} (hk : XInfixAt leqvGetCode k) (x : LArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (lcuts x R ra t).Region (leqvGetC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hsi, hu, hv, hok⟩, ⟨hS, hT⟩, hrs⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [leqvGetC_pre]
  simp only [DCells]
  rw [← h14]
  have hkey : s.regs.rsi.toBitVec <<< 32 ||| s.regs.rdi.toBitVec = keyW x.u x.v := key_regs hdi hsi hu hv
  have hX : ((11400714819323198485#64 * (s.regs.rsi.toBitVec <<< 32 ||| s.regs.rdi.toBitVec)) >>>
      ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8
        (BitVec.ofNat 64 (60 - x.tab.lg)))))).toNat &&& 63) &&&
      BitVec.ofNat 64 ((2 ^ x.tab.lg - 1) * 16)).toNat = 16 * x.tab.slotOf (HCB * keyW x.u x.v) := by
    rw [shamt60 hok.lg_pos hok.lg_le, off_eq _ hok.lg_pos hok.lg_le, hkey]; rfl
  have hsl : x.tab.slotOf (HCB * keyW x.u x.v) < 2 ^ x.tab.lg := slotOf_lt _ _ (by have := hok.lg_le; omega)
  have hlen := hok.len
  have hT' : RdOK x.tab.base (16 * 2 ^ x.tab.lg) := hT
  xrun hk
  ·
    have heq : s.regs.rsi.toBitVec <<< 32 ||| s.regs.rdi.toBitVec =
        x.tab.ws.getD ((((11400714819323198485#64 * (s.regs.rsi.toBitVec <<< 32 ||| s.regs.rdi.toBitVec)) >>>
          ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8
            (BitVec.ofNat 64 (60 - x.tab.lg)))))).toNat &&& 63) &&&
          BitVec.ofNat 64 ((2 ^ x.tab.lg - 1) * 16)).toNat) / 8) 0#64 := by assumption
    rw [hX, hkey] at heq
    xend
    refine leaf_ret (P := DCells t.regs.r14.toBitVec 912#64 624#64 632#64 x.tab) rfl ?_ hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
    · show _ = leqvRead x.tab x.u x.v
      rw [hX]
      unfold leqvRead
      rw [if_pos]
      · simp only [DImg.w1, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
        rw [show (16 * x.tab.slotOf (HCB * keyW x.u x.v) + 8) / 8 = 2 * x.tab.slotOf (HCB * keyW x.u x.v) + 1 by
          omega, show (16 * x.tab.slotOf (HCB * keyW x.u x.v) + 8) % 8 = 0 by omega]
        simp only [Nat.mul_zero, Nat.shiftRight_zero]
        have := (x.tab.ws.getD (2 * x.tab.slotOf (HCB * keyW x.u x.v) + 1) 0#64).isLt
        omega
      · simp only [DImg.w0]
        rw [show 2 * x.tab.slotOf (HCB * keyW x.u x.v) = 16 * x.tab.slotOf (HCB * keyW x.u x.v) / 8 by omega]
        exact heq.symm
    · rw [hsp, h14] at hm
      simp only [DCells, memRegion_zero, SepProp.emp_sepConj]
      xsep hm

  ·
    have hne : (s.regs.rsi.toBitVec <<< 32 ||| s.regs.rdi.toBitVec ==
        x.tab.ws.getD ((((11400714819323198485#64 * (s.regs.rsi.toBitVec <<< 32 ||| s.regs.rdi.toBitVec)) >>>
          ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8
            (BitVec.ofNat 64 (60 - x.tab.lg)))))).toNat &&& 63) &&&
          BitVec.ofNat 64 ((2 ^ x.tab.lg - 1) * 16)).toNat) / 8) 0#64) = false := by assumption
    rw [hX, hkey] at hne
    xrun hk
    xend
    refine leaf_ret (P := DCells t.regs.r14.toBitVec 912#64 624#64 632#64 x.tab) rfl ?_ hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
    · show (0#64 : BitVec 64).toNat = leqvRead x.tab x.u x.v
      unfold leqvRead
      rw [if_neg]
      · rfl
      · intro h
        apply absurd hne
        simp only [DImg.w0] at h
        rw [show 16 * x.tab.slotOf (HCB * keyW x.u x.v) / 8 = 2 * x.tab.slotOf (HCB * keyW x.u x.v) by omega, h]
        simp
    · rw [hsp, h14] at hm
      simp only [DCells, memRegion_zero, SepProp.emp_sepConj]
      xsep hm

theorem leqvGet_meets_code {k : Nat} (hk : XInfixAt leqvGetCode k) :
    leqvGetC.Meets 0 (Kraken.Labels.label! "leqv_get") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (lcuts x R ra t).runs_label (fun | .entry => r_leqvGet hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

end ConLecheX86.Prove.Kept
