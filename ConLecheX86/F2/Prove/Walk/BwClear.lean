import ConLecheX86.F2.Prove.Walk.WkClear
import ConLecheX86.F2.Prove.Walk.KeyMemo
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Walk.Wn.Key

def code_bw_clear : Program := ⸨prog|
bw_clear:
  pushq %rax
  pushq %rcx
  pushq %rdx
  pushq %r8
  subq $8, %rsp
  callq wk_clear
  addq $8, %rsp
  popq %r8
  popq %rdx
  popq %rcx
  popq %rax
  retq⸩

variable [XHost]

def bwClearC : Contract NumSt where
  pre x t := NumCells t.regs.r14.toBitVec x
  args x t := x.wn.length = wnWords ∧ NumGeom t.regs.r14.toBitVec
  post x t s := ⌜s.regs.rax = t.regs.rax ∧ s.regs.rcx = t.regs.rcx ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9 ∧
      x.wk.turn.toNat + 1 < 2 ^ 32⌝ ∗ NumCells t.regs.r14.toBitVec x.cleared
  ends _ t a s := a = Kraken.Labels.label! "cl_exhausted" ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s
  acc _ t := WrOK t.regs.r14.toBitVec 4096 ∧ WrOK (t.regs.r14.toBitVec + oWn) (8 * wnWords)

/-- The one cut: the entry. -/
def bcuts (x : NumSt) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Unit where
  lab _ := "bw_clear"
  pre _ s := s = t
  mem _ _ := Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 64) 64 ∗ (NumCells t.regs.r14.toBitVec x ∗ R)))
  meas _ _ := 0

omit [XHost] in
theorem below64 (r : BitVec 64) : memRegion (r - BitVec.ofNat 64 64) 64 =
    memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 32#64) 8 ∗ memRegion (r - 40#64) 8 ∗ memRegion (r - 48#64) 8 ∗ memRegion (r - 64#64) 16 := by
  have h : ∀ (q : BitVec 64) (d : Nat), 8 ≤ d → d < 2 ^ 64 → memRegion (q - BitVec.ofNat 64 d) d = memRegion (q - 8#64) 8 ∗ memRegion (q - 8#64 - BitVec.ofNat 64 (d - 8)) (d - 8) := fun q d h1 h2 => by
    rw [memRegion_split_top (n := 8) h1 h2]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  rw [h r 64 (by decide) (by decide), h (r - 8#64) 56 (by decide) (by decide), h _ 48 (by decide) (by decide), h _ 40 (by decide) (by decide), h _ 32 (by decide) (by decide),
    h _ 24 (by decide) (by decide)]
  have e : ∀ a b c : Nat, a + b = c → r - BitVec.ofNat 64 a - BitVec.ofNat 64 b = r - BitVec.ofNat 64 c := fun a b c hc => by rw [BitVec.sub_sub, BitVec.ofNat_add_ofNat, hc]
  simp only [e 8 8 16 rfl, e 16 8 24 rfl, e 24 8 32 rfl, e 32 8 40 rfl, e 40 8 48 rfl]
  rw [show (24 - 8 : Nat) = 16 from rfl, e 48 16 64 rfl]

set_option maxHeartbeats 4000000 in
theorem r_bw {k : Nat} (hk : XInfixAt code_bw_clear k) (hcl : clearC.Meets 16 (Kraken.Labels.label! "wk_clear")) (x : NumSt) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : bwClearC.args x t.noMem) (hacc : bwClearC.acc x t.noMem) (hdf : t.df = false) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackOK 64 t) (i : Unit) :
    (bcuts x R ra t).Region (bwClearC.Outcome 64 x R ra t) i := by
  xenter hk
  subst hpre
  obtain ⟨hr1, hw1⟩ := id hstk
  rw [below64]
  xrun hk
  xcallHe hcl with x (frame := Fw)
  case Fw =>
    exact (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rax.toBitVec) ∗ ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rcx.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.rdx.toBitVec) ∗ ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r8.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗ R
  case hd => decide
  case hmem =>
    simp only [clearC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show s.regs.rsp.toBitVec - 48#64 - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xent
  case hal =>
    show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs => exact hargs
  case hacc => exact hacc
  case hstk =>
    show StackAt 16 (s.regs.rsp.toBitVec - 40#64 - 8)
    have h1 := hr1.sub 0 24 (by decide)
    have h2 := hw1.sub 0 24 (by decide)
    rw [show s.regs.rsp.toBitVec - 64#64 + BitVec.ofNat 64 0 = s.regs.rsp.toBitVec - 40#64 - 8 - BitVec.ofNat 64 16 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h1 h2
    exact ⟨h1, h2⟩
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨rfl, h14', h15', hdf', -⟩ := hends
    have hR : ∀ {P F : SepProp}, (P ⊢ R ∗ F) → (P ⊢ SepProp.anyHeap ∗ R) := fun h =>
      entails_trans h (entails_trans (Entails.of_eq (sepConj_comm _ _)) (sepConj_mono_left (SepProp.entails_anyHeap _)))
    exact Runs.done (Or.inl (Or.inr ⟨⟨rfl, h14', h15', hdf', Kept.intro⟩, SepProp.Satisfies.mono (hR (by xent)) hm'⟩))
  case hret =>
    intro s' _
    simp only [clearC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ConLecheX86.F2.Prove.Walk.Range.wpS_pure fun hφ => ?_
    rw [show s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show s.regs.rsp.toBitVec - 48#64 - 16#64 = s.regs.rsp.toBitVec - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    obtain ⟨hdi', hsi', -, h8', h9', htn⟩ := hφ
    xrun hk
    xend
    refine Or.inl ⟨rfl, ⟨?_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, Kept.intro, trivial⟩
    · show s.regs.rsp.toBitVec + 8#64 = s.regs.rsp.toBitVec + 8#64
      rfl
    · apply sysv_ret_mem (by decide)
      refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
      show _ ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 64) 64 ∗ (bwClearC.post x s.noMem _ ∗ R))
      simp only [bwClearC, MachineData.noMem]
      rw [below64]
      refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (SepProp.pure_intro ?hpure)))) ?_
      case hpure => exact ⟨trivial, trivial, trivial, hdi', hsi', trivial, h9', htn⟩
      xsep hm

theorem bw_clear_meets {k : Nat} (hk : XInfixAt code_bw_clear k) (hcl : clearC.Meets 16 (Kraken.Labels.label! "wk_clear")) : bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (bcuts x R ra t).runs_label (fun i => r_bw hk hcl x R ra t hargs hacc hdf hal hstk i) () rfl rfl hmem

end ConLecheX86.F2.Prove.Walk.Wn.Key
