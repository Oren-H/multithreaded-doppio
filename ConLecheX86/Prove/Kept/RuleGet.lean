import X86WP.Loop.Tactic
import Kraken.X64.Parser
import X86WP.Heap.Store
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Kept.Direct
import ConLecheX86.Prove.Kept.LeqvGet
import ConLecheX86Text.F8BMemo1
import ConLecheX86.Prove.Kept.Ret

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt RdOK WrOK)

namespace ConLecheX86.Prove.Kept

def ruleGetB0 : Program := ⸨prog|
rule_get:
  movq %rdx, %rax
  shlq $32, %rax
  orq %rdi, %rax
  movabsq $11400714819323198485, %rcx
  movq %rax, %rdx
  imulq %rcx, %rdx
  xorq %rsi, %rdx
  imulq %rcx, %rdx
  movzbl 616(%r14), %ecx
  shrq %cl, %rdx
  andq 608(%r14), %rdx
  addq 904(%r14), %rdx
  cmpq (%rdx), %rax
  jne rule_get__miss
  movq 8(%rdx), %rax
  cmpl %esi, %eax
  jne rule_get__miss
  shrq $32, %rax
  retq⸩

def ruleGetMiss : Program := ⸨prog|
rule_get__miss:
  xorl %eax, %eax
  retq⸩

def ruleGetCode : Program := ruleGetB0 ++ ruleGetMiss

/-- The hash word of a rule key (the text's `((k0 * C) xor cj) * C`). -/
def ruleHash (c cj us : Nat) : BitVec 64 := ((keyW c us * HCB) ^^^ BitVec.ofNat 64 cj) * HCB

/-- What `rule_get` returns. -/
def ruleRead (t : DImg) (c cj us : Nat) : Nat :=
  if t.w0 (t.slotOf (ruleHash c cj us)) = keyW c us ∧ (t.w1 (t.slotOf (ruleHash c cj us))).toNat % 2 ^ 32 = cj
  then (t.w1 (t.slotOf (ruleHash c cj us))).toNat / 2 ^ 32 else 0

structure RArgs where
  tab : DImg
  c : Nat
  cj : Nat
  us : Nat

variable [XHost]

def ruleGetC : Contract RArgs where
  pre x t := DCells t.regs.r14.toBitVec 904#64 608#64 616#64 x.tab
  args x t := t.regs.rdi.toBitVec.toNat = x.c ∧ t.regs.rsi.toBitVec.toNat = x.cj ∧
    t.regs.rdx.toBitVec.toNat = x.us ∧ x.c < 2 ^ 32 ∧ x.cj < 2 ^ 32 ∧ x.us < 2 ^ 32 ∧ DOK x.tab
  post x t _ := DCells t.regs.r14.toBitVec 904#64 608#64 616#64 x.tab
  res x _ s := s.regs.rax.toBitVec.toNat = ruleRead x.tab x.c x.cj x.us
  acc x t := RdOK t.regs.r14.toBitVec 4096 ∧ RdOK x.tab.base (16 * x.tab.cap)

theorem ruleGetC_pre (x : RArgs) (t : MachineData) :
    ruleGetC.pre x t.noMem = DCells t.regs.r14.toBitVec 904#64 608#64 616#64 x.tab := rfl

omit [XHost] in
theorem bv_of_nat {r : BitVec 64} {n : Nat} (h : r.toNat = n) (hn : n < 2 ^ 32) : r = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])

omit [XHost] in
/-- The slot offset the text computes for a rule key. -/
theorem rule_off (t : DImg) (hok : DOK t) {k r : BitVec 64} {c cj us : Nat} (hk : k = keyW c us)
    (hr : r = BitVec.ofNat 64 cj) :
    (((k * 11400714819323198485#64 ^^^ r) * 11400714819323198485#64) >>>
      ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8
        (BitVec.ofNat 64 (60 - t.lg)))))).toNat &&& 63) &&&
      BitVec.ofNat 64 ((2 ^ t.lg - 1) * 16)).toNat = 16 * t.slotOf (ruleHash c cj us) := by
  rw [shamt60 hok.lg_pos hok.lg_le, off_eq _ hok.lg_pos hok.lg_le, hk, hr]; rfl

theorem rd_slot {base X : BitVec 64} {N i : Nat} (h : RdOK base N) (hX : X.toNat = 16 * i) (hi : 16 * i + 16 ≤ N)
    (c n : Nat) (hc : c + n ≤ 16) : RdOK (base + X + BitVec.ofNat 64 c) n := by
  refine RdOK.within h ?_
  have hXl := X.isLt
  have e : base + X + BitVec.ofNat 64 c - base = X + BitVec.ofNat 64 c := by
    rw [BitVec.add_assoc, X86WP.bv_add_sub_cancel_left]
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

inductive RGCut | entry

def rgcuts (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts RGCut where
  lab | .entry => "rule_get"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        ruleGetC.args x s ∧ ruleGetC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (ruleGetC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

theorem r_ruleGet {k : Nat} (hk : XInfixAt ruleGetCode k) (x : RArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (rgcuts x R ra t).Region (ruleGetC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hsi, hdx, hc, hcj, hus, hok⟩, ⟨hS, hT⟩, hrs⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [ruleGetC_pre]
  simp only [DCells]
  rw [← h14]
  have hkey : s.regs.rdx.toBitVec <<< 32 ||| s.regs.rdi.toBitVec = keyW x.c x.us := key_regs hdi hdx hc hus
  have hsiB : s.regs.rsi.toBitVec = BitVec.ofNat 64 x.cj := bv_of_nat hsi hcj
  have hlen := hok.len
  have hT' : RdOK x.tab.base (16 * 2 ^ x.tab.lg) := hT
  xrun hk
  have hX := rule_off x.tab hok hkey hsiB
  have hsl : x.tab.slotOf (ruleHash x.c x.cj x.us) < 2 ^ x.tab.lg := slotOf_lt _ _ (by have := hok.lg_le; omega)
  generalize hXg : ((((s.regs.rdx.toBitVec <<< 32 ||| s.regs.rdi.toBitVec) * 11400714819323198485#64 ^^^
      s.regs.rsi.toBitVec) * 11400714819323198485#64) >>>
      ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8
        (BitVec.ofNat 64 (60 - x.tab.lg)))))).toNat &&& 63) &&&
      BitVec.ofNat 64 ((2 ^ x.tab.lg - 1) * 16)) = X at hX ⊢
  generalize hi : x.tab.slotOf (ruleHash x.c x.cj x.us) = i at hX hsl
  have hR8 : RdOK (x.tab.base + X + 8#64) 8 := rd_slot hT' hX (by omega) 8 8 (by omega)
  clear hXg
  xstep 3
  ·
    xrun hk
    have hne : (s.regs.rdx.toBitVec <<< 32 ||| s.regs.rdi.toBitVec == x.tab.ws.getD (X.toNat / 8) 0#64) = false := by
      assumption
    rw [hX, hkey, show 16 * i / 8 = 2 * i by omega] at hne
    xend
    refine leaf_ret (P := DCells t.regs.r14.toBitVec 904#64 608#64 616#64 x.tab) rfl ?_ hdf
      ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
    · show (0#64 : BitVec 64).toNat = ruleRead x.tab x.c x.cj x.us
      unfold ruleRead
      rw [hi, if_neg]
      · rfl
      · intro ⟨h, _⟩
        apply absurd hne
        simp only [DImg.w0] at h
        rw [h]
        simp
    · rw [hsp, h14] at hm
      simp only [DCells, memRegion_zero, SepProp.emp_sepConj]
      xsep hm
  ·
    rw [show (X.toNat + 8) % 8 = 0 by omega, show (X.toNat + 8) / 8 = 2 * i + 1 by omega]
    xrun hk
    ·
      have heq : s.regs.rdx.toBitVec <<< 32 ||| s.regs.rdi.toBitVec = x.tab.ws.getD (X.toNat / 8) 0#64 := by
        assumption
      have hlo : BitVec.setWidth 32 (x.tab.ws.getD (2 * i + 1) 0#64 >>> 0) =
          BitVec.setWidth 32 s.regs.rsi.toBitVec := by assumption
      rw [hX, hkey, show 16 * i / 8 = 2 * i by omega] at heq
      have hlo' := congrArg BitVec.toNat hlo
      simp only [BitVec.ushiftRight_zero, BitVec.toNat_setWidth] at hlo'
      xend
      refine leaf_ret (P := DCells t.regs.r14.toBitVec 904#64 608#64 616#64 x.tab) rfl ?_ hdf
        ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
      · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
      · show (x.tab.ws.getD (2 * i + 1) 0#64 >>> 32).toNat = ruleRead x.tab x.c x.cj x.us
        unfold ruleRead
        rw [hi, if_pos]
        · simp only [DImg.w1, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        · refine ⟨?_, ?_⟩
          · simp only [DImg.w0]; exact heq.symm
          · simp only [DImg.w1]; rw [hlo', hsi]; exact Nat.mod_eq_of_lt (by omega)
      · rw [hsp, h14] at hm
        simp only [DCells, memRegion_zero, SepProp.emp_sepConj]
        xsep hm
    ·
      have hne : (BitVec.setWidth 32 (x.tab.ws.getD (2 * i + 1) 0#64 >>> 0) ==
          BitVec.setWidth 32 s.regs.rsi.toBitVec) = false := by assumption
      rw [BitVec.ushiftRight_zero] at hne
      xend
      refine leaf_ret (P := DCells t.regs.r14.toBitVec 904#64 608#64 616#64 x.tab) rfl ?_ hdf
        ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_ ?_
      · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
      · show (0#64 : BitVec 64).toNat = ruleRead x.tab x.c x.cj x.us
        unfold ruleRead
        rw [hi, if_neg]
        · rfl
        · intro ⟨_, h⟩
          apply absurd hne
          simp only [DImg.w1] at h
          have e : BitVec.setWidth 32 (x.tab.ws.getD (2 * i + 1) 0#64) =
              BitVec.setWidth 32 s.regs.rsi.toBitVec := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_setWidth]
            rw [h, hsi]; exact (Nat.mod_eq_of_lt (by omega)).symm
          rw [e]
          simp
      · rw [hsp, h14] at hm
        simp only [DCells, memRegion_zero, SepProp.emp_sepConj]
        xsep hm

theorem ruleGet_meets_code {k : Nat} (hk : XInfixAt ruleGetCode k) :
    ruleGetC.Meets 0 (Kraken.Labels.label! "rule_get") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (rgcuts x R ra t).runs_label (fun | .entry => r_ruleGet hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

omit [XHost] in
/-- The blocks above are the reader's reading of the pinned text. -/
theorem ruleGetCode_eq_text : ruleGetCode = ConLecheX86.Text.F8BMemo1.fn.rule_get := by rfl

/-- **`rule_get` meets its contract.** The code the reader reads from the pinned text of `rule_get`, placed
anywhere in any host program, meets `ruleGetC`: for every direct-mapped table image `tab` (shape `DOK`, cells
`DCells` at `r14` + 904 / 608 / 616) and every rule key `c` (`rdi`), `cj` (`rsi`), `us` (`rdx`) below `2^32`,
the call returns with the System V registers kept, `rax` = `ruleRead tab c cj us` (the high half of the value
word of the key's slot when the slot's key word is `c + 2^32 us` and the value word's low half is `cj`, else 0),
the table and the caller's frame unchanged. -/
theorem rule_get_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F8BMemo1.fn.rule_get k) :
    ruleGetC.Meets 0 (Kraken.Labels.label! "rule_get") :=
  ruleGet_meets_code (ruleGetCode_eq_text ▸ hk)

end ConLecheX86.Prove.Kept
