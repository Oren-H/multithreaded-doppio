import X86WP.Loop.Tactic
import Kraken.X64.Parser
import X86WP.Heap.Store
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Kept.LeqvGet
import ConLecheX86Text.F8BMemo1
import ConLecheX86.Prove.Kept.Ret

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt RdOK WrOK)

namespace ConLecheX86.Prove.Kept

def leqvPutCode : Program := ⸨prog|
leqv_put:
  movq %rsi, %rax
  shlq $32, %rax
  orq %rdi, %rax
  movabsq $11400714819323198485, %rsi
  imulq %rax, %rsi
  movzbl 632(%r14), %ecx
  shrq %cl, %rsi
  andq 624(%r14), %rsi
  addq 912(%r14), %rsi
  andl $1, %edx
  addl $1, %edx
  movq %rax, (%rsi)
  movq %rdx, 8(%rsi)
  retq⸩

/-- What `leqv_put` leaves: the key's slot holds the key and `1 + r`. -/
def leqvPut (t : DImg) (u v : Nat) (r : Bool) : DImg :=
  t.put (t.slotOf (HCB * keyW u v)) (keyW u v) (BitVec.ofNat 64 (1 + r.toNat))

/-- `andl $1, %edx; addl $1, %edx` leaves `1 + r` (zero-extended) for bit 0 of `rdx` = `r`. -/
theorem val_eq {r : BitVec 64} {b : Bool} (h : r.toNat % 2 = b.toNat) :
    BitVec.setWidth 64 ((BitVec.setWidth 32 r &&& 1#32) + 1#32) = BitVec.ofNat 64 (1 + b.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hb : b.toNat < 2 := by cases b <;> decide
  have e1 : (BitVec.setWidth 32 r &&& 1#32).toNat = b.toNat := by
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
    omega
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, e1]
  simp only [BitVec.toNat_ofNat]
  omega

structure LPArgs where
  tab : DImg
  u : Nat
  v : Nat
  r : Bool

variable [XHost]

def leqvPutC : Contract LPArgs where
  pre x t := DCells t.regs.r14.toBitVec 912#64 624#64 632#64 x.tab
  args x t := t.regs.rdi.toBitVec.toNat = x.u ∧ t.regs.rsi.toBitVec.toNat = x.v ∧ x.u < 2 ^ 32 ∧
    x.v < 2 ^ 32 ∧ t.regs.rdx.toBitVec.toNat % 2 = x.r.toNat ∧ DOK x.tab
  post x t _ := DCells t.regs.r14.toBitVec 912#64 624#64 632#64 (leqvPut x.tab x.u x.v x.r)
  acc x t := RdOK t.regs.r14.toBitVec 4096 ∧ WrOK x.tab.base (16 * x.tab.cap)

theorem leqvPutC_pre (x : LPArgs) (t : MachineData) :
    leqvPutC.pre x t.noMem = DCells t.regs.r14.toBitVec 912#64 624#64 632#64 x.tab := rfl

inductive LPCut | entry

def lpcuts (x : LPArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts LPCut where
  lab | .entry => "leqv_put"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        leqvPutC.args x s ∧ leqvPutC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (leqvPutC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

theorem r_leqvPut {k : Nat} (hk : XInfixAt leqvPutCode k) (x : LPArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (lpcuts x R ra t).Region (leqvPutC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hsi, hu, hv, hdx, hok⟩, ⟨hS, hT⟩, hrs⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [leqvPutC_pre]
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
  have hT' : WrOK x.tab.base (16 * 2 ^ x.tab.lg) := hT
  have hTr : RdOK x.tab.base (16 * 2 ^ x.tab.lg) := RdOK.of_wr hT
  have hval := val_eq (b := x.r) hdx
  xrun hk
  xend
  refine leaf_ret (P := DCells t.regs.r14.toBitVec 912#64 624#64 632#64 (leqvPut x.tab x.u x.v x.r)) rfl ?_ hdf
    ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept trivial ?_
  · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
  · rw [hX, hkey, show (16 * x.tab.slotOf (HCB * keyW x.u x.v) + 8) / 8 = 2 * x.tab.slotOf (HCB * keyW x.u x.v) + 1
      by omega, show (16 * x.tab.slotOf (HCB * keyW x.u x.v) + 8) % 8 = 0 by omega,
      show 16 * x.tab.slotOf (HCB * keyW x.u x.v) / 8 = 2 * x.tab.slotOf (HCB * keyW x.u x.v) by omega,
      putW_W64, hval, hsp, h14] at hm
    simp only [DCells, leqvPut, DImg.put, memRegion_zero, SepProp.emp_sepConj]
    xsep hm

theorem leqvPut_meets_code {k : Nat} (hk : XInfixAt leqvPutCode k) :
    leqvPutC.Meets 0 (Kraken.Labels.label! "leqv_put") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (lpcuts x R ra t).runs_label (fun | .entry => r_leqvPut hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

end ConLecheX86.Prove.Kept
