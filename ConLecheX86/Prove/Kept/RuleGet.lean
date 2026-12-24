import X86WP.Loop.Tactic
import Kraken.X64.Parser
import X86WP.Heap.Store
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Kept.Direct
import ConLecheX86.Prove.Kept.LeqvGet
import ConLecheX86.Prove.Kept.Ret
import ConLecheX86.F2.Prove.Kept.RuleSpareImg

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt RdOK WrOK)

namespace ConLecheX86.Prove.Kept

/-- The hash word of a rule key (the text's `((k0 * C) xor cj) * C`). -/
def ruleHash (c cj us : Nat) : BitVec 64 := ((keyW c us * HCB) ^^^ BitVec.ofNat 64 cj) * HCB

def ruleRead (t : DImg) (c cj us : Nat) : Nat :=
  if t.w0 (t.slotOf (ruleHash c cj us)) = keyW c us ∧ (t.w1 (t.slotOf (ruleHash c cj us))).toNat % 2 ^ 32 = cj
  then (t.w1 (t.slotOf (ruleHash c cj us))).toNat / 2 ^ 32
  else ConLecheX86.F2.Prove.Kept.Spare.spFind t.spares (keyW c us) cj 16 (ConLecheX86.Model.RuleSpare.start (t.slotOf (ruleHash c cj us)))

structure RArgs where
  tab : DImg
  c : Nat
  cj : Nat
  us : Nat

variable [XHost]

def ruleGetC : Contract RArgs where
  pre x t := DCells t.regs.r14.toBitVec 904#64 608#64 616#64 x.tab
  args x t := t.regs.rdi.toBitVec.toNat = x.c ∧ t.regs.rsi.toBitVec.toNat = x.cj ∧
    t.regs.rdx.toBitVec.toNat = x.us ∧ x.c < 2 ^ 32 ∧ x.cj < 2 ^ 32 ∧ x.us < 2 ^ 32 ∧ DOK x.tab ∧ x.tab.spare.length = 65536
  post x t _ := DCells t.regs.r14.toBitVec 904#64 608#64 616#64 x.tab
  res x _ s := s.regs.rax.toBitVec.toNat = ruleRead x.tab x.c x.cj x.us
  acc x t := RdOK t.regs.r14.toBitVec 4096 ∧ RdOK x.tab.base (16 * x.tab.cap) ∧ WrOK (t.regs.r14.toBitVec + 56098816#64) 524288

omit [XHost] in
theorem bv_of_nat {r : BitVec 64} {n : Nat} (h : r.toNat = n) (hn : n < 2 ^ 32) : r = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)])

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
  lia

end ConLecheX86.Prove.Kept
