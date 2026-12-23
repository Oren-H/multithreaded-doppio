import X86WP.Loop.Tactic
import Kraken.X64.Parser
import X86WP.Heap.Store
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Kept.Direct
import ConLecheX86.Prove.Kept.LeqvGet
import ConLecheX86.Prove.Kept.RuleGet
import ConLecheX86.F2.Prove.Kept.RulePutC
import ConLecheX86Text.F2
import ConLecheX86.Prove.Kept.Ret
import ConLecheX86.Prove.Kit.Atoms

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt RdOK WrOK)
open ConLecheX86.Prove.Kit
open ConLecheX86.Prove.Kept (DImg DCells DOK keyW ruleHash slotOf_lt key_regs bv_of_nat rule_off leaf_ret)

namespace ConLecheX86.F2.Prove.Kept

def rulePutB0 : Program := ⸨prog|
rule_put:
  cmpl $0, 16(%r15,%rdi,4)
  je rule_put__skip
  shlq $32, %rdx
  orq %rdi, %rdx
  movq %rcx, %r8
  shlq $32, %r8
  orq %rsi, %r8
  movabsq $11400714819323198485, %r9
  movq %rdx, %rax
  imulq %r9, %rax
  xorq %rsi, %rax
  imulq %r9, %rax
  movzbl 616(%r14), %ecx
  shrq %cl, %rax
  andq 608(%r14), %rax
  addq 904(%r14), %rax
  movq %rdx, (%rax)
  movq %r8, 8(%rax)⸩

def rulePutSkip : Program := ⸨prog|
rule_put__skip:
  retq⸩

def rulePutCode : Program := rulePutB0 ++ rulePutSkip

variable [XHost]

theorem wr_slot {base X : BitVec 64} {N i : Nat} (h : WrOK base N) (hX : X.toNat = 16 * i) (hi : 16 * i + 16 ≤ N)
    (c n : Nat) (hc : c + n ≤ 16) : WrOK (base + X + BitVec.ofNat 64 c) n := by
  refine WrOK.within h ?_
  have hXl := X.isLt
  have e : base + X + BitVec.ofNat 64 c - base = X + BitVec.ofNat 64 c := by
    rw [BitVec.add_assoc, X86WP.bv_add_sub_cancel_left]
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem wr_slot0 {base X : BitVec 64} {N i : Nat} (h : WrOK base N) (hX : X.toNat = 16 * i) (hi : 16 * i + 16 ≤ N)
    (n : Nat) (hn : n ≤ 16) : WrOK (base + X) n := by
  refine WrOK.within h ?_
  rw [X86WP.bv_add_sub_cancel_left]
  omega

inductive RPCut | entry | skip

def rpcuts (x : PArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts RPCut where
  lab | .entry => "rule_put" | .skip => "rule_put__skip"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        rulePutC.args x s ∧ rulePutC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .skip => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (rulePutC.pre x t.noMem ∗ R))
    | .skip => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((DCells t.regs.r14.toBitVec 904#64 608#64 616#64 (ruleNew x) ∗ X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.au) ∗ R))
  meas
    | .entry => fun _ => 1
    | .skip => fun _ => 0

/-- The return at `rule_put__skip`: the table is already `ruleNew x`. -/
theorem r_skip {k : Nat} (hk : XInfixAt rulePutCode k) (x : PArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (rpcuts x R ra t).Region (rulePutC.Outcome 0 x R ra t) .skip := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hrs⟩ := hpre
  xrun hk
  xend
  refine leaf_ret (P := DCells t.regs.r14.toBitVec 904#64 608#64 616#64 (ruleNew x) ∗
    X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.au) rfl ?_ hdf hsaved hkept trivial ?_
  · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
  · rw [hsp] at hm
    simp only [memRegion_zero, SepProp.emp_sepConj]
    xsep hm

theorem r_rulePut {k : Nat} (hk : XInfixAt rulePutCode k) (x : PArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (rpcuts x R ra t).Region (rulePutC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hsi, hdx, hcx, hc, hcj, hus, hbd, hok, hc2, hwl⟩, ⟨hS, hT, hB⟩, hrs⟩ :=
    hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [rulePutC_pre]
  simp only [DCells]
  rw [← h14, ← h15]
  have hkey : s.regs.rdx.toBitVec <<< 32 ||| s.regs.rdi.toBitVec = keyW x.c x.us := key_regs hdi hdx hc hus
  have hval : s.regs.rcx.toBitVec <<< 32 ||| s.regs.rsi.toBitVec = BitVec.ofNat 64 (x.cj + x.body * 2 ^ 32) :=
    key_regs hsi hcx hcj hbd
  have hsiB : s.regs.rsi.toBitVec = BitVec.ofNat 64 x.cj := bv_of_nat hsi hcj
  have hlen := hok.len
  have hT' : WrOK x.tab.base (16 * 2 ^ x.tab.lg) := hT
  have hB' : RdOK s.regs.r15.toBitVec (4 * x.au.length) := hB
  xstep 40
  all_goals first
    | (
      have hne : (x.au.getD (s.regs.rdi.toBitVec.toNat + 4) 0#32 == 0#32) = false := by
        assumption
      have hX := rule_off x.tab hok hkey hsiB
      have hsl : x.tab.slotOf (ruleHash x.c x.cj x.us) < 2 ^ x.tab.lg :=
        slotOf_lt _ _ (by have := hok.lg_le; omega)
      have hnew : ruleNew x = x.tab.put (x.tab.slotOf (ruleHash x.c x.cj x.us)) (keyW x.c x.us)
          (BitVec.ofNat 64 (x.cj + x.body * 2 ^ 32)) := by
        unfold ruleNew
        rw [if_neg]
        intro h
        apply absurd hne
        have e : x.au.getD (s.regs.rdi.toBitVec.toNat + 4) 0#32 = 0#32 := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_zero]
          rw [hdi]; exact h
        rw [e]; simp
      generalize hXg : ((((s.regs.rdx.toBitVec <<< 32 ||| s.regs.rdi.toBitVec) * 11400714819323198485#64 ^^^
          s.regs.rsi.toBitVec) * 11400714819323198485#64) >>>
          ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8
            (BitVec.ofNat 64 (60 - x.tab.lg)))))).toNat &&& 63) &&&
          BitVec.ofNat 64 ((2 ^ x.tab.lg - 1) * 16)) = X at hX ⊢
      generalize hi : x.tab.slotOf (ruleHash x.c x.cj x.us) = i at hX hsl hnew
      have hW0 : WrOK (x.tab.base + X) 8 := wr_slot0 hT' hX (by omega) 8 (by omega)
      have hW8 : WrOK (x.tab.base + X + 8#64) 8 := wr_slot hT' hX (by omega) 8 8 (by omega)
      clear hXg
      xstep 2
      rw [show (X.toNat + 8) % 8 = 0 by omega, show (X.toNat + 8) / 8 = 2 * i + 1 by omega,
        show X.toNat / 8 = 2 * i by omega, putW_W64]
      refine X86WP.Loop.nil_exit (X86WP.Loop.label_head
        (X86WP.Loop.infix_right_at (A := rulePutB0) (B := rulePutSkip) hk rfl) rfl) ?_
      xatoms
      xcut .skip
      · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hrs⟩
      · xunatom at hm
        rw [h14, h15, hkey, hval] at hm
        rw [hnew]
        simp only [DCells, DImg.put] at hm ⊢
        xsep hm)
    | (
      have heq : x.au.getD (s.regs.rdi.toBitVec.toNat + 4) 0#32 = 0#32 := by assumption
      have hnew : ruleNew x = x.tab := by
        unfold ruleNew
        rw [if_pos]
        have e := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_zero] at e
        rw [hdi] at e; exact e
      xcut .skip
      · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hrs⟩
      · rw [h14, h15] at hm
        rw [hnew]
        simp only [DCells] at hm ⊢
        xsep hm)

theorem rulePut_meets_code {k : Nat} (hk : XInfixAt rulePutCode k) :
    rulePutC.Meets 0 (Kraken.Labels.label! "rule_put") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (rpcuts x R ra t).runs_label (fun | .entry => r_rulePut hk x R ra t | .skip => r_skip hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

omit [XHost] in
/-- The blocks above are the reader's reading of the pinned text. -/
theorem rulePutCode_eq_text : rulePutCode = ConLecheX86.Text.F2.fn.rule_put := by rfl

/-- **`rule_put` meets its contract.** The code the reader reads from the pinned text of `rule_put`, placed
anywhere in any host program, meets `rulePutC`: for every direct-mapped table image `tab` (shape `DOK`, cells
`DCells` at `r14` + 904 / 608 / 616), every node arena `au` (4-byte units) at `r15` and every key `c` (`rdi`), `cj` (`rsi`),
`us` (`rdx`) and body `body` (`rcx`) below `2^32` (unit `c + 4` inside the arena), the call returns with the
System V registers kept, the arena and the caller's frame unchanged, and the table image `ruleNew`: unchanged
when unit `c + 4` is 0, else the key's slot set to the key word `c + 2^32 us` and the value word
`cj + 2^32 body`. -/
theorem rule_put_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.rule_put k) :
    rulePutC.Meets 0 (Kraken.Labels.label! "rule_put") :=
  rulePut_meets_code (rulePutCode_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Kept
