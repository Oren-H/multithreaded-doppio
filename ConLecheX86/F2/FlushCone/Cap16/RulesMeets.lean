import ConLecheX86.F2.FlushCone.Cap16.PromoteArea
import ConLecheX86.F2.FlushCone.Cap16.PromoteCode2
import ConLecheX86.FlushCone.Cap16.PartCode648
import ConLecheX86.FlushCone.Cap16.PromoteLeafHelp
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.F2.Prove.Env.Base
import X86WP.Loop.Tactic
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoTable2
import ConLecheX86.F2.FlushCone.Cap16.PartPromoteGo2
import ConLecheX86.F2.Flush.TiledS2Flush
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.FlushCone.Cap16.PromoteLeafHelpCZ
import ConLecheX86.F2.FlushCone.Cap16.PartCarry
import ConLecheX86.F2.Gen.HideBV

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open X86WP.Loop (Cuts)

namespace ConLecheX86.F2.Prove.Cap16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16

namespace RulesProof

open ConLecheX86.Prove.F5c (StackFit)

variable [XHost]

def code : Program :=
  Code648.b_cap_promote_rules ++ Code648.b_cap_promote_rules__loop ++
    Code648.b_cap_promote_rules__fire ++ Code648.b_cap_promote_rules__out ++
    Code648.b_cap_promote_rules__ret

variable {V : Tables2}

/-- **The prologue's frame**: the four callee-saved words and the alignment pad, at `[t.rsp - 40, t.rsp)`.
The entry block pushes rbx, rbp, r12, r13 and then `subq $8, %rsp`; the fire block undoes exactly that. -/
def savedFrame (t : MachineData) (r : BitVec 64) : SepProp :=
  ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      memRegion r 8

omit [XHost] in
/-- The top eight bytes of a stack area. -/
theorem areaTop8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat)
      = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 8) h]
  have e : r.toNat - 8 - lo.toNat = (r - 8#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e]

omit [XHost] in
/-- The next eight bytes, below `r - k`. -/
theorem areaNext8 {lo r : BitVec 64} {k k' : Nat} (hk : k + 8 = k') (h : lo.toNat + k' ≤ r.toNat) :
    memRegion lo ((r - BitVec.ofNat 64 k).toNat - lo.toNat)
      = memRegion (r - BitVec.ofNat 64 k') 8
        ∗ memRegion lo ((r - BitVec.ofNat 64 k').toNat - lo.toNat) := by
  subst hk
  have hr := r.isLt
  have e1 : (r - BitVec.ofNat 64 k).toNat = r.toNat - k := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e2 : (r - BitVec.ofNat 64 (k + 8)).toNat = r.toNat - (k + 8) := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [memRegion_split_below (n := 8) (r := r - BitVec.ofNat 64 k) (by rw [e1]; lia)]
  have e3 : r - BitVec.ofNat 64 k - BitVec.ofNat 64 8 = r - BitVec.ofNat 64 (k + 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [e2]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e3, e1, e2, show r.toNat - k - 8 - lo.toNat = r.toNat - (k + 8) - lo.toNat by lia]

omit [XHost] in
/-- **The stack area at the frame** (`[r - 40, r)`: four pushes and the alignment word). -/
theorem frame5 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 32#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
          memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  rw [areaTop8 (by lia), areaNext8 (k := 8) (k' := 16) rfl (by lia),
    areaNext8 (k := 16) (k' := 24) rfl (by lia), areaNext8 (k := 24) (k' := 32) rfl (by lia),
    areaNext8 (k := 32) (k' := 40) rfl (by lia)]

/-- **A span inside a writable span, addressed by its offset.** Every word the routine reads out of a record
is a span inside the bytes the contract's `acc` makes writable; the stepping tactic's own offset arithmetic
stops at a nonzero displacement, so each read is handed to it as a fact of the context. -/
theorem recRd {a : BitVec 64} {N : Nat} (hwr : WrOK a N) {j n : Nat} (hj : j + n ≤ N)
    (hj64 : j < 2 ^ 64) : RdOK (a + BitVec.ofNat 64 j) n := by
  refine RdOK.within_wr hwr ?_
  rw [bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj64]
  lia

/-- The same for a write (the answer put back into the word it came from). -/
theorem recWr {a : BitVec 64} {N : Nat} (hwr : WrOK a N) {j n : Nat} (hj : j + n ≤ N)
    (hj64 : j < 2 ^ 64) : WrOK (a + BitVec.ofNat 64 j) n := by
  refine hwr.within ?_
  rw [bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj64]
  lia

omit [XHost] in
/-- Four words read back into registers and the pad are five owned regions again. -/
theorem fiveRegions {p q u v w : BitVec 64} {a b c d : BitVec 64} :
    ((p ↦₆₄ a) ∗ (q ↦₆₄ b) ∗ (u ↦₆₄ c) ∗ (v ↦₆₄ d) ∗ memRegion w 8)
      ⊢ memRegion p 8 ∗ memRegion q 8 ∗ memRegion u 8 ∗ memRegion v 8 ∗ memRegion w 8 :=
  SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
      (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
        (SepProp.sepConj_mono_left (pointsTo64_memRegion _ _))))

omit [XHost] in
/-- The stack pointer under the frame, as a number. -/
theorem sub40 {r : BitVec 64} {lo : Nat} (h : lo + 40 ≤ r.toNat) :
    (r - BitVec.ofNat 64 40).toNat = r.toNat - 40 := by
  have := r.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- The frame makes the entry's alignment the call's. -/
theorem rsp40 {r : BitVec 64} (h : r.toNat % 16 = 8) : (r - BitVec.ofNat 64 40).toNat % 16 = 0 := by
  have := r.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- A stack pointer `n` bytes down, as a number. -/
theorem subN {r : BitVec 64} {n : Nat} (h : n ≤ r.toNat) :
    (r - BitVec.ofNat 64 n).toNat = r.toNat - n := by
  have := r.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- The counter one up (`addq $1, %r12`). -/
theorem add1_ofNat (i : Nat) : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- `S_SCR_BASE`'s offset, as the text writes it. -/
theorem scr_off : BitVec.ofNat 64 O_SCR_BASE = 2048#64 := rfl

omit [XHost] in
/-- One word's promotion only grows the makers' store. -/
theorem PromotedW.ext {src st st' : Store} {sb h h' : Handle} (hw : PromotedW src st st' sb h h') :
    ConLecheX86.Model.Store.Ext st st' := by
  by_cases hl : h < sb
  · rw [(hw.1 hl).2]; exact ConLecheX86.Model.Store.Ext.refl st
  · exact (hw.2 (Nat.le_of_not_lt hl)).ext

omit [XHost] in
/-- One word's promotion keeps the store well formed. -/
theorem PromotedW.wf {src st st' : Store} {sb h h' : Handle} (hw : PromotedW src st st' sb h h')
    (hwf : st.WF2) : st'.WF2 := by
  by_cases hl : h < sb
  · rw [(hw.1 hl).2]; exact hwf
  · exact (hw.2 (Nat.le_of_not_lt hl)).wf

omit [XHost] in
theorem PromotedW.keeps {src st st' : Store} {sb h h' : Handle} (hw : PromotedW src st st' sb h h') :
    KeepsBelow st st' sb := by
  by_cases hl : h < sb
  · rw [(hw.1 hl).2]; exact fun _ _ _ => rfl
  · exact (hw.2 (Nat.le_of_not_lt hl)).keeps

omit [XHost] in
theorem PromotedList.keeps {sb : Nat} {src st st' : Store} {hs hs' : List Handle}
    (hl : PromotedList sb src st st' hs hs') : KeepsBelow st st' sb := by
  induction hl with
  | nil => exact fun _ _ _ => rfl
  | cons hw _ ih =>
    intro k hk1 hk2
    rw [ih k hk1 (Nat.lt_of_lt_of_le hk2 (PromotedW.ext hw).top), PromotedW.keeps hw k hk1 hk2]

omit [XHost] in
/-- A run's promotion only grows the makers' store. -/
theorem PromotedList.ext {sb : Nat} {src st st' : Store} {l l' : List Handle}
    (hl : PromotedList sb src st st' l l') : ConLecheX86.Model.Store.Ext st st' := by
  induction hl with
  | nil => exact ConLecheX86.Model.Store.Ext.refl _
  | cons hw _ ih => exact (PromotedW.ext hw).trans ih

omit [XHost] in
/-- The store's image only grows, twice. -/
theorem grow_trans {a b c : StoreImg2} (h1 : Grow2 a b) (h2 : Grow2 b c) : Grow2 a c := ConLecheX86.Prove.Store.Grow2.comp h1 h2

omit [XHost] in
theorem any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

omit [XHost] in
/-- A callee's give-up keeps only the caller's own frame. -/
theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

omit [XHost] in
/-- **The three stage witnesses of a callee's post**, out of a precondition with two factors in front. -/
theorem sat_open3 {α β γ : Type} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ B ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

/-- The same, as a step of the weakest precondition. -/
theorem wpS_open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {A B F : SepProp} {φ : α → β → γ → Prop}
    {C : α → β → γ → SepProp} (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3 hm; h a b c hφ m hm'

omit [XHost] in
theorem take_succ {α : Type} {l : List α} {i : Nat} {w : α} {rest : List α}
    (h : l.drop i = w :: rest) : l.take (i + 1) = l.take i ++ [w] := by
  have hw : l[i]? = some w := by rw [← List.head?_drop, h]; rfl
  rw [List.take_add_one, hw]
  rfl

omit [XHost] in
/-- The rules after the next one. -/
theorem drop_succ {α : Type} {l : List α} {i : Nat} {w : α} {rest : List α}
    (h : l.drop i = w :: rest) : l.drop (i + 1) = rest := by
  have := congrArg List.tail h
  rw [List.tail_drop] at this
  exact this

omit [XHost] in
/-- A rule left after the first `i < length` ones. -/
theorem drop_cons {α : Type} {l : List α} {i : Nat} (h : i < l.length) :
    ∃ w rest, l.drop i = w :: rest := by
  cases hd : l.drop i with
  | nil => rw [List.drop_eq_nil_iff] at hd; lia
  | cons w rest => exact ⟨w, rest, rfl⟩

omit [XHost] in
theorem ruleHs_snoc (l : List Rule) (r : Rule) :
    ruleHs (l ++ [r]) = ruleHs l ++ [r.ctor.toNat, r.rhs.toNat] := by
  simp only [ruleHs, List.flatMap_append]
  rfl

omit [XHost] in
theorem RuleCells_snoc : ∀ (l : List Rule) (a : BitVec 64) (r : Rule),
    RuleCells a (l ++ [r]) = RuleCells a l ∗ RuleCells (a + BitVec.ofNat 64 (16 * l.length)) [r] := by
  intro l
  induction l with
  | nil =>
    intro a r
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, RuleCells, SepProp.emp_sepConj]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  | cons r0 l ih =>
    intro a r
    have e : a + 16#64 + BitVec.ofNat 64 (16 * l.length)
        = a + BitVec.ofNat 64 (16 * (l.length + 1)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      lia
    simp only [List.cons_append, List.length_cons, RuleCells, ih, e, sepConj_assoc]

omit [XHost] in
/-- A word further up from a base, folded into one offset. -/
theorem addNat (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- The low half of a register that holds a number below `2 ^ 32`, zero-extended again
(`movl %edi, %edi`, `movl %esi, %ebp`). -/
theorem low32 {r : BitVec 64} {n : Nat} (h : r.toNat = n) (hn : n < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 r) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- The scaled index of `leaq (%rax,%rdi,8), %r13`, as a byte offset. -/
theorem lea8 {r : BitVec 64} {n : Nat} (h : r.toNat = n) (hn : n < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 r) * 8#64 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- A zero low half means a zero number, when the number is below `2 ^ 32` (`testl %edi, %edi`). -/
theorem low32_eq_zero {r : BitVec 64} (h : BitVec.setWidth 32 r = 0#32) : r.toNat % 2 ^ 32 = 0 := by
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h'
  lia

omit [XHost] in
/-- The frame and the callee's return cell, as one offset. The subtrahend is the plain numeral, which is
how `callEntry` writes the callee's stack pointer; `8#64` is the same value and a different term. -/
theorem sub40_8 (r : BitVec 64) : r - 40#64 - 8 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- The same offset with the other numeral: a statement written in this file carries `8#64`, a goal of the
call rule carries the plain `8`, and the cancellation and `rw` compare the two as written. -/
theorem sub40_8' (r : BitVec 64) : r - 40#64 - 8#64 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- **A callee's stack below this frame**: the entry asks for `needRules`, the frame takes 40 bytes and the
call's return cell 8 more, and what the contract promises the callee is what is left. -/
theorem fit_below {lo lim r : BitVec 64} {n m : Nat} (h : StackFit lo lim r n) (hnm : m + 48 ≤ n)
    (h48 : 48 ≤ r.toNat) : StackFit lo lim (r - 48#64) m := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  rw [subN (n := 48) h48]
  lia

omit [XHost] in
/-- A run promoted one word further: the chain grows at its right end. -/
theorem chainSnoc {sb : Nat} {src st0 st1 st2 : Store} {l l' : List Handle} {h h' : Handle}
    (hl : PromotedList sb src st0 st1 l l') (hw : PromotedW src st1 st2 sb h h') :
    PromotedList sb src st0 st2 (l ++ [h]) (l' ++ [h']) := by
  revert hw
  induction hl with
  | nil => intro hw; exact .cons hw .nil
  | cons hw0 _ ih => intro hw; exact .cons hw0 (ih hw)

omit [XHost] in
theorem chainAppend {sb : Nat} {src st0 st1 st2 : Store} {l l' m m' : List Handle}
    (h1 : PromotedList sb src st0 st1 l l') (h2 : PromotedList sb src st1 st2 m m') :
    PromotedList sb src st0 st2 (l ++ m) (l' ++ m') := by
  induction h1 with
  | nil => simpa using h2
  | cons hw _ ih => exact .cons hw (ih h2)

omit [XHost] in
/-- **The chain over one more rule**: the constructor word and then the right-hand side word, each promoted
by one call. -/
theorem chain_step {sb : Nat} {src st0 st1 st2 st3 : Store} {as bs : List Handle}
    {c1 c2 r1 r2 : Handle} (hl : PromotedList sb src st0 st1 as bs)
    (h1 : PromotedW src st1 st2 sb c1 c2) (h2 : PromotedW src st2 st3 sb r1 r2) :
    PromotedList sb src st0 st3 (as ++ [c1, r1]) (bs ++ [c2, r2]) := by
  have h := chainSnoc (chainSnoc hl h1) h2
  simpa using h

/-- The byte address of the rules area: the word offset `off` into the ENV area. -/
def base (x : RulesArgs V) : BitVec 64 := x.eb + BitVec.ofNat 64 (8 * x.off)

/-- The byte address of the fire record: it follows the `2 * nRules` rule words by position. -/
def fireAddr (x : RulesArgs V) : BitVec 64 :=
  x.eb + BitVec.ofNat 64 (8 * x.off + 16 * x.rs.length)

universe u

omit [XHost] in
theorem ifG_pos {α : Sort u} {x : RulesArgs V} (h : x.hasFire) (a b : α) :
    (if x.hasFire then a else b) = a := if_pos h

omit [XHost] in
/-- **The guard open, where it has none.** -/
theorem ifG_neg {α : Sort u} {x : RulesArgs V} (h : ¬ x.hasFire) (a b : α) :
    (if x.hasFire then a else b) = b := if_neg h

omit [XHost] in
theorem base_fire (x : RulesArgs V) :
    base x + BitVec.ofNat 64 (16 * x.rs.length) = fireAddr x := by
  simp only [base, fireAddr, ConLecheX86.F2.Prove.Cap16.RulesArgs.fireAt, addNat]

omit [XHost] in
/-- The ENV base cell's offset, as the stepper writes it. -/
theorem env_off : BitVec.ofNat 64 O_ENV_BASE = 1248#64 := rfl

/-- **What holds of the registers inside the frame**, at every cut from the loop head on: the stack pointer
40 bytes below the entry's, the state block and arena base where the contract put them, and the flags and
machine constants as the convention leaves them. `rbp`, `r12` and `r13` are the loop's own and each cut below
fixes them; `rbx` is saved and never used. -/
def frameRegs (x : RulesArgs V) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ s.regs.rbx.toBitVec = x.endA

/-- **The model half of the walk's invariant**: the store and images are sound and have only grown. -/
def cutModel (x : RulesArgs V) (t : MachineData) (st : Store) (img : StoreImg2) (vi : V.Img) : Prop :=
  StoreImgOK2 st img ∧ V.ok st img vi ∧ V.acc t.regs.r14.toBitVec vi ∧ Grow2 x.img img ∧
    LitResOK st x.lr ∧ st.WF2 ∧ ScratchOK x.src img.us x.sus.old ∧
    img.limit = x.img.limit ∧ SrcAgree x.src st x.sb ∧
    st.decl = x.st.decl ∧
    (∀ (hh : Handle) (v : NodeN), st.node? hh = some (.n v) → x.st.node? hh = none →
      F2.Prove.Env.nw img.us hh = 0) ∧
    ConLecheX86.F2.Flush.Promote.CacheZero2 st img.us x.st.top ∧
    ConLecheX86.Model.Store.PadsOK2 st img.us

def cutAcc (x : RulesArgs V) (t : MachineData) (img : StoreImg2) (vi : V.Img) : Prop :=
  StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img ∧ V.acc t.regs.r14.toBitVec vi ∧
    ScratchAcc t.regs.r15.toBitVec x.img.limit x.sus.old ∧
    WrOK (base x)
      (16 * x.rs.length + (if x.hasFire then x.fire.span else 0)) ∧
    StackArea x.lo t.regs.rsp.toBitVec ∧ StackFit x.lo x.lim t.regs.rsp.toBitVec needRules ∧
    (rulesC V).args x t.noMem

/-- **The memory at the loop head**: the return cell at the entry's `rsp`, the four saved words and the pad,
the callee-shared cells at the frame's `rsp`, the ENV base cell, the rules already rewritten, the rules left
from the walking address, the fire record, and the caller's frame. -/
def bodyMem (x : RulesArgs V) (t : MachineData) (img : StoreImg2) (vi : V.Img) (done : List Rule)
    (R : SepProp) (ra : Int64) (r : BitVec 64) : SepProp :=
  ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ savedFrame t r ∗
    ((x.toCallArgs.cells t.regs.r15.toBitVec t.regs.r14.toBitVec img vi r ∗
      (((t.regs.r14.toBitVec + BitVec.ofNat 64 O_ENV_BASE) ↦₆₄ x.eb) ∗
        (RuleCells (base x) done ∗
          RuleCells (base x + BitVec.ofNat 64 (16 * done.length)) (x.rs.drop done.length)) ∗
        (if x.hasFire then FireCells (fireAddr x) x.fire else SepProp.emp))) ∗ R)

/-- **The memory from the fire call on**: the rules are all rewritten, so their cells are one run again. -/
def tailMem (x : RulesArgs V) (t : MachineData) (img : StoreImg2) (vi : V.Img) (rs' : List Rule)
    (f' : Fire) (R : SepProp) (ra : Int64) (r : BitVec 64) : SepProp :=
  ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ savedFrame t r ∗
    ((x.toCallArgs.cells t.regs.r15.toBitVec t.regs.r14.toBitVec img vi r ∗
      (((t.regs.r14.toBitVec + BitVec.ofNat 64 O_ENV_BASE) ↦₆₄ x.eb) ∗
        RuleCells (base x) rs' ∗
        (if x.hasFire then FireCells (fireAddr x) f' else SepProp.emp))) ∗ R)

/-- **The cut points.** `entry` is the unmeasured head and the loop counts the rules left, with one step of
room below it for the fire call. `cap_promote_rules__ret` is NOT a cut: it is one `retq`, reached as a
fall-through, and `xrun` follows a fall-through whose label is not a cut, so that instruction is stepped
inside the block it is reached from. -/
inductive Cut (V : Tables2) (x : RulesArgs V)
  /-- `cap_promote_rules`: the offset test, nothing pushed yet. -/
  | entry
  | loop (st : Store) (img : StoreImg2) (vi : V.Img) (done : List Rule)
  /-- `cap_promote_rules__fire`: every rule rewritten; the fire record is still untouched. -/
  | fire (st : Store) (img : StoreImg2) (vi : V.Img) (rs' : List Rule)

/-- **The cut table.** -/
def cuts (x : RulesArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V x) where
  lab
    | .entry => "cap_promote_rules"
    | .loop .. => "cap_promote_rules__loop"
    | .fire .. => "cap_promote_rules__fire"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
        Kept t s ∧ (rulesC V).args x t.noMem ∧ (rulesC V).acc x t.noMem ∧
        X86WP.RdOK s.regs.rsp.toBitVec 8 ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
        s.regs.rdi.toBitVec.toNat = x.off ∧ s.regs.rsi.toBitVec.toNat = x.rs.length ∧
        s.regs.rdx.toBitVec = x.endA
    | .loop st img vi done => fun s => frameRegs x t s ∧
        s.regs.r12.toBitVec = BitVec.ofNat 64 done.length ∧
        s.regs.rbp.toBitVec = BitVec.ofNat 64 x.rs.length ∧
        s.regs.r13.toBitVec = base x + BitVec.ofNat 64 (16 * done.length) ∧
        done.length ≤ x.rs.length ∧
        done.map Rule.nfields = (x.rs.take done.length).map Rule.nfields ∧
        done.map Rule.fire = (x.rs.take done.length).map Rule.fire ∧
        PromotedList x.sb x.src x.st st (ruleHs (x.rs.take done.length)) (ruleHs done) ∧
        cutModel x t st img vi ∧ cutAcc x t img vi
    | .fire st img vi rs' => fun s => frameRegs x t s ∧
        s.regs.r13.toBitVec = fireAddr x ∧ rs'.length = x.rs.length ∧
        rs'.map Rule.nfields = x.rs.map Rule.nfields ∧ rs'.map Rule.fire = x.rs.map Rule.fire ∧
        PromotedList x.sb x.src x.st st (ruleHs x.rs) (ruleHs rs') ∧
        cutModel x t st img vi ∧ cutAcc x t img vi
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (((rulesC V).pre x s) ∗ R))
    | .loop _ img vi done => fun s =>
        SepProp.Satisfies (bodyMem x t img vi done R ra s.regs.rsp.toBitVec)
    | .fire _ img vi rs' => fun s =>
        SepProp.Satisfies (tailMem x t img vi rs' x.fire R ra s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop _ _ _ done => fun _ => (x.rs.length - done.length) + 1
    | .fire .. => fun _ => 0

/-- **Every word of the prologue's frame and the return cell above it may be read.** They lie inside the
stack area the contract's `acc` gives, and `StackFit … needRules` puts the frame's floor far above its
lowest byte, so no offset of the frame reaches below it. -/
theorem frameRd {x : RulesArgs V} {t s : MachineData}
    (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64)
    (harea : StackArea x.lo t.regs.rsp.toBitVec)
    (hfit : StackFit x.lo x.lim t.regs.rsp.toBitVec needRules) {j : Nat} (hj : j + 8 ≤ 48) :
    RdOK (s.regs.rsp.toBitVec + BitVec.ofNat 64 j) 8 := by
  have hfloor : x.lo.toNat + needRules ≤ t.regs.rsp.toBitVec.toNat := hfit.2
  simp only [needRules, needFire, needKid] at hfloor
  have hrd : RdOK (t.regs.rsp.toBitVec - BitVec.ofNat 64 40) (40 + 8) :=
    (harea.guard (slack := 40) (by lia)).1
  rw [hsp]
  refine hrd.within ?_
  have e : (t.regs.rsp.toBitVec - BitVec.ofNat 64 40 + BitVec.ofNat 64 j
      - (t.regs.rsp.toBitVec - BitVec.ofNat 64 40)) = BitVec.ofNat 64 j := by
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_ofNat]
  lia

omit [XHost] in
theorem outMemR {x : RulesArgs V} {img : StoreImg2} {vi : V.Img} {C R : SepProp}
    {B S ra v13 v12 vbp vbx r : BitVec 64} (hlo : x.lo.toNat + 40 ≤ r.toNat) :
    ((r ↦₆₄ ra) ∗ (((r - 32#64) ↦₆₄ v13) ∗ ((r - 24#64) ↦₆₄ v12) ∗ ((r - 16#64) ↦₆₄ vbp) ∗
        ((r - 8#64) ↦₆₄ vbx) ∗ memRegion (r - 40#64) 8) ∗
        ((x.toCallArgs.cells B S img vi (r - 40#64) ∗ C) ∗ R))
      ⊢ memRegion r 8 ∗ ((x.toCallArgs.cells B S img vi r ∗ C) ∗ R) := by
  refine Entails.trans (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono_left fiveRegions)) ?_
  simp only [ConLecheX86.F2.Prove.Cap16.CallArgs.cells]
  rw [frame5 (r := r) hlo]
  xentU

omit [XHost] in
theorem sat_open4 {α β γ δ : Type} {A B F : SepProp} {φ : α → β → γ → δ → Prop}
    {C : α → β → γ → δ → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d) ∗ F)) :
    ∃ a b c d, φ a b c d ∧ m ⊨ A ∗ B ∗ (C a b c d ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, d, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c d⌝), sepConj_pure_left_comm, sepConj_pure_left_comm,
    pure_sepConj] at hh
  exact ⟨a, b, c, d, hh.1, h, hh.2, hk⟩

theorem wpS_open4 {α β γ δ : Type} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {A B F : SepProp}
    {φ : α → β → γ → δ → Prop} {C : α → β → γ → δ → SepProp}
    (h : ∀ a b c d, φ a b c d → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c d ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ C a b c d) ∗ F))) :=
  fun m hm => let ⟨a, b, c, d, hφ, hm'⟩ := sat_open4 hm; h a b c d hφ m hm'

def fireGhost (x : RulesArgs V) (st : Store) (img : StoreImg2) (vi : V.Img) : FireArgs V where
  toCallArgs := { x.toCallArgs with st := st, img := img, vi := vi }
  a := fireAddr x
  fire := x.fire

/-- **The frame across the call to `cap_promote_fire`**: the return cell, the four saved words and the pad,
the ENV base cell, the rules (all rewritten by now) and the caller's own frame. It is given to the call
explicitly, so that the shape of the assertion at the `retq` -- where the saved words have to become stack
area again -- is written down here and not left to the cancellation tactic. -/
def fireFrame (x : RulesArgs V) (t : MachineData) (rs' : List Rule) (R : SepProp) (ra : Int64)
    (r : BitVec 64) : SepProp :=
  ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ savedFrame t r ∗
    (((t.regs.r14.toBitVec + 1248#64) ↦₆₄ x.eb) ∗ RuleCells (base x) rs') ∗ R

omit [XHost] in
theorem tailJoin {x : RulesArgs V} {img : StoreImg2} {vi : V.Img} {C D1 D2 R : SepProp}
    {B S ra v13 v12 vbp vbx r : BitVec 64} (hlo : x.lo.toNat + 48 ≤ r.toNat) :
    (memRegion (r - 48#64) 8 ∗ ((x.toCallArgs.cells B S img vi (r - 48#64) ∗ C) ∗
      ((r ↦₆₄ ra) ∗ (((r - 32#64) ↦₆₄ v13) ∗ ((r - 24#64) ↦₆₄ v12) ∗ ((r - 16#64) ↦₆₄ vbp) ∗
        ((r - 8#64) ↦₆₄ vbx) ∗ memRegion (r - 40#64) 8) ∗ ((D1 ∗ D2) ∗ R))))
      ⊢ memRegion r 8 ∗ ((x.toCallArgs.cells B S img vi r ∗ (D1 ∗ (D2 ∗ C))) ∗ R) := by
  refine Entails.trans (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
      (SepProp.sepConj_mono_left fiveRegions)))) ?_
  simp only [ConLecheX86.F2.Prove.Cap16.CallArgs.cells]
  rw [frame5 (r := r) (by lia), areaNext8 (k := 40) (k' := 48) rfl (by lia)]
  xentU

set_option maxRecDepth 8000 in
theorem r_fire {k : Nat} (hk : XInfixAt code k)
    (hfire : (fireC V).Meets 0 (Kraken.Labels.label! "cap_promote_fire"))
    (x : RulesArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (st : Store) (img : StoreImg2) (vi : V.Img) (rs' : List Rule) :
    (cuts x R ra t).Region ((rulesC V).Outcome 0 x R ra t) (Cut.fire st img vi rs') := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hal, hbxE⟩, h13, hlen, hnf, hfi, hchain, hmodel,
    haccc⟩ := hpre
  obtain ⟨himg, hvok, hva, hgr, hlit, hwf, hscr, hlim, hsrc, hdecl, hfresh, hcz, hpz⟩ := id hmodel
  obtain ⟨hsacc, hvacc, hscracc, hwr, harea, hfit, hargs⟩ := id haccc
  obtain ⟨hdi0, hoff0, hoff32, hsi0, hdx0, himg0, hvok0, hwf0, hsb, hlit0, hscr0, hsrc0,
    hlimsb,
    hlive0, hlen32, hlev32,
    hpins32, hfit0, hpz0⟩ := id hargs
  have hlo112 : x.lo.toNat + 112 ≤ t.regs.rsp.toBitVec.toNat := by
    have h := hfit.2
    simp only [needRules, needFire, needKid] at h
    lia
  have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; exact sub40 (lo := x.lo.toNat) (by lia)
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp]; exact rsp40 hal
  have h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hext : ConLecheX86.Model.Store.Ext x.st st := PromotedList.ext hchain
  simp only [tailMem, savedFrame, ConLecheX86.F2.Prove.Cap16.CallArgs.cells, env_off]
  rw [areaTop8 (r := s.regs.rsp.toBitVec) h8]
  xrunH hk
  ·
    have hb : s.regs.r13.toBitVec.ult s.regs.rbx.toBitVec = true := by assumption
    rw [h13, hbxE] at hb
    have hg : x.hasFire := by
      simpa only [ConLecheX86.F2.Prove.Cap16.RulesArgs.hasFire, ConLecheX86.F2.Prove.Cap16.RulesArgs.fireAt, fireAddr] using hb
    refine X86WP.wpS_callHe (x := fireGhost x st img vi)
      (F := fireFrame x t rs' R ra s.regs.rsp.toBitVec) (by xtgt) hfire (by lia)
      ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
    case hmem =>
      simp only [fireFrame, savedFrame, fireC, fireGhost, ConLecheX86.F2.Prove.Cap16.CallArgs.cells, env_off,
        scr_off, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, h15, hlim, ifG_pos hg,
        fireAddr, ConLecheX86.F2.Prove.Cap16.RulesArgs.fireAt]
      rw [memRegion_zero, SepProp.emp_sepConj]
      first | rw [show (8 : BitVec 64) = 8#64 from rfl] | skip
      xentU
    case hal => exact hal0
    case hdf => exact hdf
    case hargs =>
      simp only [fireC, fireGhost, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨h13, himg, hvok, hwf, hsb, hlit, hscr, hsrc, by rw [hlim]; exact hlimsb,
        ?_, hlev32, hpins32, ?_, hpz⟩
      · intro h hh hge
        exact hlive0 h (List.mem_append_right _ (by rw [ifG_pos hg]; exact hh)) hge
      · rw [hsp, sub40_8]
        exact fit_below hfit (by simp only [needRules]; lia) (by lia)
    case hacc =>
      simp only [fireC, fireGhost, ConLecheX86.F2.Prove.Cap16.CallArgs.cells, callEntry, MachineData.noMem, Reg64s.get64,
        Reg64s.set64, ifG_pos hg, fireAddr, ConLecheX86.F2.Prove.Cap16.RulesArgs.fireAt]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [h14, h15]; exact hsacc
      · rw [h14]; exact hvacc
      · show WrOK (fireAddr x) x.fire.span
        rw [← base_fire]
        rw [ifG_pos hg] at hwr
        exact recWr hwr (j := 16 * x.rs.length) (by lia) (by lia)
      · rw [hsp, sub40_8]
        exact harea.below (by lia)
      · rw [h15, hlim]; exact hscracc
    case hstk =>
      simp only [Reg64s.get64]
      rw [hsp, sub40_8]
      exact (harea.below (n := 48) (by lia)).guard
        (by rw [subN (n := 48) (by lia)]; lia)
    case hend =>
      intro ra' a' s'' hends hm'
      first
        | (refine Runs.done (Or.inl ?_); refine Or.inr ⟨?_, ?_⟩)
        | (refine Or.inl ?_; refine Or.inr ⟨?_, ?_⟩)
      · refine ⟨hends.1, ?_, ?_, hends.2.2.2.1, ?_⟩
        · show s''.regs.r14 = t.regs.r14
          rw [hends.2.1]; exact h14
        · show s''.regs.r15 = t.regs.r15
          rw [hends.2.2.1]; exact h15
        · exact ConLecheX86.Prove.Exit.kept_trans hkept hends.2.2.2.2
      · repeat (replace hm' := any_absorb hm')
        exact hm'
    case hret =>
      intro s' _hres
      refine wpS_open4 (fun st1 img1 vi1 f1 hφ => ?_)
      obtain ⟨hfchain, hfkind, hflev, hfpins, himg1, hvok1, hva1, hgr1, hlit1, hscr1, hsrc1,
        hdecl1, hfresh1, hfcz1, hfpz1⟩ := hφ
      have hva1' : V.acc t.regs.r14.toBitVec vi1 := by rw [← h14]; exact hva1
      simp only [ConLecheX86.F2.Prove.Cap16.CallArgs.cells, scr_off, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
        fireFrame, savedFrame]
      rw [memRegion_zero, SepProp.emp_sepConj]
      xnorm
      xrunH hk
      all_goals (try exact frameRd hsp harea hfit (by lia))
      xend
      refine Or.inl ⟨rfl, ⟨by rw [hsp] <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), ?_, ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩, ?_⟩,
        ?_, trivial⟩
      · first | rfl | exact hdf
      · exact h14
      · exact h15
      · apply sysv_ret_mem (by lia)
        first | rw [h14, h15] at hm | skip
        first | rw [show (8 : BitVec 64) = 8#64 from rfl] at hm | skip
        rw [hsp,
          show t.regs.rsp.toBitVec - 40#64 + 40#64 = t.regs.rsp.toBitVec from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show t.regs.rsp.toBitVec - 40#64 + 8#64 = t.regs.rsp.toBitVec - 32#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show t.regs.rsp.toBitVec - 40#64 + 16#64 = t.regs.rsp.toBitVec - 24#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show t.regs.rsp.toBitVec - 40#64 + 24#64 = t.regs.rsp.toBitVec - 16#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show t.regs.rsp.toBitVec - 40#64 + 32#64 = t.regs.rsp.toBitVec - 8#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hm
        first | rw [sub40_8] at hm | rw [sub40_8'] at hm
        first | rw [hlim] at hm | skip
        simp only [rulesC, ConLecheX86.F2.Prove.Cap16.CallArgs.cells, env_off, memRegion_zero,
          SepProp.emp_sepConj, sepExists_sepConj_left, sepExists_sepConj_right, ifG_pos hg]
        refine SepProp.Satisfies.mono ?_ hm
        refine Entails.sepExists_right st1 (Entails.sepExists_right img1
          (Entails.sepExists_right vi1 (Entails.sepExists_right rs'
            (Entails.sepExists_right f1 ?_))))
        rw [pure_sepConj_of_true ⟨chainAppend hchain hfchain, hnf, hfi,
          ⟨hfkind, hflev, hfpins⟩, hlen, himg1, hvok1, hva1', grow_trans hgr hgr1, hlit1, hscr1,
          hsrc1,
          hdecl1.trans hdecl,
          freshTrans himg (PromotedList.ext hfchain) hgr1 hfresh hfresh1,
          ConLecheX86.F2.Prove.Cap16.GoLeafArms.cz_trans hwf.toWF himg hgr1
            (ConLecheX86.F2.Prove.Cap16.LList120.PromotedList.wf hfchain hwf).toWF
            (PromotedList.keeps hfchain) hcz hfcz1,
          hfpz1⟩]
        simp only [fireGhost, base, fireAddr, ConLecheX86.F2.Prove.Cap16.RulesArgs.fireAt, scr_off, hlim]
        refine tailJoin (r := t.regs.rsp.toBitVec) ?_
        lia
      · exact hkept
  ·
    have hb : s.regs.r13.toBitVec.ult s.regs.rbx.toBitVec = false := by assumption
    rw [h13, hbxE] at hb
    simp only [fireAddr, ConLecheX86.F2.Prove.Cap16.RulesArgs.fireAt] at hb
    have hg : ¬ x.hasFire := by
      simp only [ConLecheX86.F2.Prove.Cap16.RulesArgs.hasFire, ConLecheX86.F2.Prove.Cap16.RulesArgs.fireAt]
      rw [hb]; simp
    simp only [ifG_neg hg, SepProp.sepConj_emp]
    xnorm
    xrunH hk
    all_goals (try (first
      | exact frameRd hsp harea hfit (by lia)
      | (simp only [Reg64s.get64]; exact frameRd hsp harea hfit (by lia))))
  all_goals (try (first
    | exact frameRd hsp harea hfit (by lia)
    | (simp only [Reg64s.get64]; exact frameRd hsp harea hfit (by lia))))
  all_goals (
    have hb : s.regs.r13.toBitVec.ult s.regs.rbx.toBitVec = false := by assumption
    rw [h13, hbxE] at hb
    simp only [fireAddr, ConLecheX86.F2.Prove.Cap16.RulesArgs.fireAt] at hb
    have hg : ¬ x.hasFire := by
      simp only [ConLecheX86.F2.Prove.Cap16.RulesArgs.hasFire, ConLecheX86.F2.Prove.Cap16.RulesArgs.fireAt]
      rw [hb]; simp
    xend
    refine Or.inl ⟨rfl, ⟨by rw [hsp] <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), ?_, ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩, ?_⟩,
      ?_, trivial⟩
    · first | rfl | exact hdf
    · exact h14
    · exact h15
    · apply sysv_ret_mem (by lia)
      first | rw [h14, h15] at hm | skip
      first | rw [show (8 : BitVec 64) = 8#64 from rfl] at hm | skip
      rw [hsp,
        show t.regs.rsp.toBitVec - 40#64 + 40#64 = t.regs.rsp.toBitVec from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show t.regs.rsp.toBitVec - 40#64 + 8#64 = t.regs.rsp.toBitVec - 32#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show t.regs.rsp.toBitVec - 40#64 + 16#64 = t.regs.rsp.toBitVec - 24#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show t.regs.rsp.toBitVec - 40#64 + 24#64 = t.regs.rsp.toBitVec - 16#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show t.regs.rsp.toBitVec - 40#64 + 32#64 = t.regs.rsp.toBitVec - 8#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hm
      simp only [ifG_neg hg, SepProp.sepConj_emp] at hm
      rw [← areaTop8 (r := t.regs.rsp.toBitVec - 40#64)
        (by first | (rw [← hsp]; exact h8) | lia)] at hm
      simp only [rulesC, ConLecheX86.F2.Prove.Cap16.CallArgs.cells, env_off, memRegion_zero, SepProp.emp_sepConj,
        sepExists_sepConj_left, sepExists_sepConj_right, ifG_neg hg, SepProp.sepConj_emp]
      refine SepProp.Satisfies.mono ?_ hm
      refine Entails.sepExists_right st (Entails.sepExists_right img
        (Entails.sepExists_right vi (Entails.sepExists_right rs'
          (Entails.sepExists_right x.fire ?_))))
      rw [pure_sepConj_of_true ⟨by simpa only [List.append_nil] using hchain, hnf, hfi, rfl,
        hlen, himg, hvok, hva, hgr, hlit, hscr, hsrc, hdecl, hfresh,
        hcz, hpz⟩]
      simp only [base, fireAddr, ConLecheX86.F2.Prove.Cap16.RulesArgs.fireAt, scr_off]
      exact outMemR (x := x) (r := t.regs.rsp.toBitVec) (by lia)
    · exact hkept)

set_option maxRecDepth 8000 in
/-- **The loop body** (`cap_promote_rules__loop`, eleven instructions): while the counter is below the rule
count, the rule at the walking address has its constructor word and then its right-hand side word promoted,
each by one call of `cap_promote_kid` whose answer is written back; the address steps on by sixteen bytes and
the counter by one. `nfields` and the fire offset are owned and never handed to a call, which is what the
cut's two `map` equations record. When the counter reaches the count, control leaves for the fire record. -/
theorem r_loop {k : Nat} (hk : XInfixAt code k)
    (hkid : (kidCallC V).Meets 0 (Kraken.Labels.label! "cap_promote_kid"))
    (x : RulesArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (st : Store) (img : StoreImg2) (vi : V.Img) (done : List Rule) :
    (cuts x R ra t).Region ((rulesC V).Outcome 0 x R ra t) (Cut.loop st img vi done) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hal, hbxE⟩, hi, hbp, h13, hle, hnf, hfi, hchain, hmodel,
    haccc⟩ := hpre
  obtain ⟨himg, hvok, hva, hgr, hlit, hwf, hscr, hlim, hsrc, hdecl, hfresh, hcz, hpz⟩ := id hmodel
  obtain ⟨hsacc, hvacc, hscracc, hwr, harea, hfit, hargs⟩ := id haccc
  obtain ⟨hdi0, hoff0, hoff32, hsi0, hdx0, himg0, hvok0, hwf0, hsb, hlit0, hscr0, hsrc0,
    hlimsb,
    hlive0, hlen32, hlev32,
    hpins32, hfit0, hpz0⟩ := id hargs
  have hlo112 : x.lo.toNat + 112 ≤ t.regs.rsp.toBitVec.toNat := by
    have h := hfit.2
    simp only [needRules, needFire, needKid] at h
    lia
  have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; exact sub40 (lo := x.lo.toNat) (by lia)
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp]; exact rsp40 hal
  have h8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hext : ConLecheX86.Model.Store.Ext x.st st := PromotedList.ext hchain
  have hfitk : StackFit x.lo x.lim (s.regs.rsp.toBitVec - 8#64) needKid := by
    rw [hsp]
    first | rw [sub40_8] | rw [sub40_8']
    exact fit_below hfit (by simp only [needRules, needFire, needKid]; lia) (by lia)
  have hstk0 : StackAt 0 (s.regs.rsp.toBitVec - 8#64) := by
    rw [hsp]
    first | rw [sub40_8] | rw [sub40_8']
    exact (harea.below (n := 48) (by lia)).guard
      (by rw [subN (n := 48) (by lia)]; lia)
  have hareak : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    rw [hsp]
    first | rw [sub40_8] | rw [sub40_8']
    exact harea.below (by lia)
  rcases Nat.lt_or_ge done.length x.rs.length with hlt | hge
  · obtain ⟨r0, rest, hdrop⟩ := drop_cons hlt
    have hr0 : r0 ∈ x.rs :=
      List.mem_of_mem_drop (show r0 ∈ x.rs.drop done.length by rw [hdrop]; simp)
    have hmc : r0.ctor.toNat ∈ ruleHs x.rs ++ (if x.hasFire then x.fire.hs else []) := by
      refine List.mem_append_left _ ?_
      simp only [ruleHs, List.mem_flatMap]
      exact ⟨r0, hr0, by simp⟩
    have hmr : r0.rhs.toNat ∈ ruleHs x.rs ++ (if x.hasFire then x.fire.hs else []) := by
      refine List.mem_append_left _ ?_
      simp only [ruleHs, List.mem_flatMap]
      exact ⟨r0, hr0, by simp⟩
    have hult : s.regs.r12.toBitVec.ult s.regs.rbp.toBitVec = true := by
      rw [hi, hbp]
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]
      lia
    have hwr0 : WrOK s.regs.r13.toBitVec 4 := by
      rw [h13]
      exact recWr hwr (j := 16 * done.length) (n := 4) (by lia) (by lia)
    have hwr8 : WrOK (s.regs.r13.toBitVec + 8#64) 4 := by
      rw [h13, addNat]
      exact recWr hwr (j := 16 * done.length + 8) (n := 4) (by lia) (by lia)
    have hrd0 : RdOK s.regs.r13.toBitVec 4 := RdOK.of_wr hwr0
    have hrd8 : RdOK (s.regs.r13.toBitVec + 8#64) 4 := RdOK.of_wr hwr8
    have hc64 : (BitVec.setWidth 64 r0.ctor).toNat = r0.ctor.toNat := by
      have := r0.ctor.isLt
      simp only [BitVec.toNat_setWidth]
      lia
    have hr64 : (BitVec.setWidth 64 r0.rhs).toNat = r0.rhs.toNat := by
      have := r0.rhs.isLt
      simp only [BitVec.toNat_setWidth]
      lia
    have hi1 : s.regs.r12.toBitVec + 1#64 = BitVec.ofNat 64 (done.length + 1) := by
      rw [hi]; exact add1_ofNat _
    have h13' : s.regs.r13.toBitVec + 16#64
        = base x + BitVec.ofNat 64 (16 * (done.length + 1)) := by
      rw [h13, addNat, show 16 * done.length + 16 = 16 * (done.length + 1) from by lia]
    simp only [bodyMem, savedFrame, ConLecheX86.F2.Prove.Cap16.CallArgs.cells, env_off, hdrop, RuleCells]
    rw [← h13, areaTop8 (r := s.regs.rsp.toBitVec) h8]
    xrunH hk
    · have hb : s.regs.r12.toBitVec.ult s.regs.rbp.toBitVec = false := by assumption
      rw [hult] at hb
      exact Bool.noConfusion hb
    · xcallHe hkid with ({ x.toCallArgs with st := st, img := img, vi := vi } : CallArgs V)
        (frame := F)
      case hd => lia
      case hmem =>
        simp only [kidCallC, goCallC, ConLecheX86.F2.Prove.Cap16.CallArgs.cells, scr_off, callEntry, MachineData.noMem,
          Reg64s.get64, Reg64s.set64, h14, h15, hlim]
        rw [memRegion_zero, SepProp.emp_sepConj]
        first | rw [show (8 : BitVec 64) = 8#64 from rfl] | skip
        xentU
      case hal => exact hal0
      case hdf => exact hdf
      case hargs =>
        simp only [kidCallC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, hc64]
        refine ⟨himg, hvok, hwf, hsb, hlit, hscr, hsrc, by rw [hlim]; exact hlimsb,
          ?_, ?_, hfitk, hpz⟩
        · have := r0.ctor.isLt
          lia
        · intro hge
          exact hlive0 r0.ctor.toNat hmc hge
      case hacc =>
        simp only [kidCallC, goCallC, ConLecheX86.F2.Prove.Cap16.CallArgs.cells, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        refine ⟨?_, ?_, hareak, ?_⟩
        · rw [h14, h15]; exact hsacc
        · rw [h14]; exact hvacc
        · rw [h15, hlim]; exact hscracc
      case hstk =>
        simp only [Reg64s.get64]
        exact hstk0
      case hend =>
        intro ra' a' s'' hends hm'
        first
          | (refine Runs.done (Or.inl ?_); refine Or.inr ⟨?_, ?_⟩)
          | (refine Or.inl ?_; refine Or.inr ⟨?_, ?_⟩)
        · refine ⟨hends.1, ?_, ?_, hends.2.2.2.1, ?_⟩
          · show s''.regs.r14 = t.regs.r14
            rw [hends.2.1]; exact h14
          · show s''.regs.r15 = t.regs.r15
            rw [hends.2.2.1]; exact h15
          · exact ConLecheX86.Prove.Exit.kept_trans hkept hends.2.2.2.2
        · repeat (replace hm' := any_absorb hm')
          exact hm'
      case hret =>
        intro s' hres
        refine wpS_open3 (fun st1 img1 vi1 hφ => ?_)
        obtain ⟨hpw1, himg1, hvok1, hva1, hgr1, hlit1, hscr1, hsrc1, hdecl1, hfresh1,
          hcz1, hpz1⟩ := hφ
        have hres1 : s'.regs.rax.toBitVec.toNat < 2 ^ 32 := by
          have h := hres
          simp only [kidCallC, goCallC] at h
          xnorm_at h
          exact h
        have hpw1' : PromotedW x.src st st1 x.sb r0.ctor.toNat
            (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat := by
          have e1 : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat
              = s'.regs.rax.toBitVec.toNat := by
            simp only [BitVec.toNat_setWidth]; lia
          rw [e1, ← hc64]; exact hpw1
        have hext1 : ConLecheX86.Model.Store.Ext st st1 := PromotedW.ext hpw1
        have hlim1' : img1.limit = x.img.limit := (limit_eq himg himg1 hext1).trans hlim
        simp only [ConLecheX86.F2.Prove.Cap16.CallArgs.cells, scr_off, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        rw [memRegion_zero, SepProp.emp_sepConj]
        xrunH hk
        xcallHe hkid with ({ x.toCallArgs with st := st1, img := img1, vi := vi1 } : CallArgs V)
          (frame := G)
        case hd => lia
        case hmem =>
          simp only [kidCallC, goCallC, ConLecheX86.F2.Prove.Cap16.CallArgs.cells, scr_off, callEntry, MachineData.noMem,
            Reg64s.get64, Reg64s.set64, h14, h15, hlim1', hlim]
          rw [memRegion_zero, SepProp.emp_sepConj]
          first | rw [show (8 : BitVec 64) = 8#64 from rfl] | skip
          xentU
        case hal => exact hal0
        case hdf => rfl
        case hargs =>
          simp only [kidCallC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, hr64]
          refine ⟨himg1, hvok1, PromotedW.wf hpw1 hwf, hsb, hlit1, hscr1, hsrc1,
            by rw [hlim1']; exact hlimsb, ?_, ?_, hfitk, hpz1⟩
          · have := r0.rhs.isLt
            lia
          · intro hge
            exact hlive0 r0.rhs.toNat hmr hge
        case hacc =>
          simp only [kidCallC, goCallC, ConLecheX86.F2.Prove.Cap16.CallArgs.cells, callEntry, MachineData.noMem, Reg64s.get64,
            Reg64s.set64]
          refine ⟨?_, ?_, hareak, ?_⟩
          · rw [h14, h15]
            exact ConLecheX86.Prove.Store.StoreAcc2.of_grow hsacc hgr1
          · exact hva1
          · rw [h15, hlim1']; exact hscracc
        case hstk =>
          simp only [Reg64s.get64]
          exact hstk0
        case hend =>
          intro ra' a' s'' hends hm'
          first
            | (refine Runs.done (Or.inl ?_); refine Or.inr ⟨?_, ?_⟩)
            | (refine Or.inl ?_; refine Or.inr ⟨?_, ?_⟩)
          · refine ⟨hends.1, ?_, ?_, hends.2.2.2.1, ?_⟩
            · show s''.regs.r14 = t.regs.r14
              rw [hends.2.1]; exact h14
            · show s''.regs.r15 = t.regs.r15
              rw [hends.2.2.1]; exact h15
            · exact ConLecheX86.Prove.Exit.kept_trans hkept hends.2.2.2.2
          · repeat (replace hm' := any_absorb hm')
            exact hm'
        case hret =>
          intro s'' hres2
          refine wpS_open3 (fun st2 img2 vi2 hφ2 => ?_)
          obtain ⟨hpw2, himg2, hvok2, hva2, hgr2, hlit2, hscr2, hsrc2, hdecl2,
            hfresh2, hcz2, hpz2⟩ := hφ2
          have hres2' : s''.regs.rax.toBitVec.toNat < 2 ^ 32 := by
            have h := hres2
            simp only [kidCallC, goCallC] at h
            xnorm_at h
            exact h
          have hpw2' : PromotedW x.src st1 st2 x.sb r0.rhs.toNat
              (BitVec.setWidth 32 s''.regs.rax.toBitVec).toNat := by
            have e1 : (BitVec.setWidth 32 s''.regs.rax.toBitVec).toNat
                = s''.regs.rax.toBitVec.toNat := by
              simp only [BitVec.toNat_setWidth]; lia
            rw [e1, ← hr64]; exact hpw2
          simp only [ConLecheX86.F2.Prove.Cap16.CallArgs.cells, scr_off, callEntry, MachineData.noMem, Reg64s.get64,
            Reg64s.set64]
          rw [memRegion_zero, SepProp.emp_sepConj]
          xrunH hk
          xcut (Cut.loop st2 img2 vi2 (done ++ [{ r0 with
            ctor := BitVec.setWidth 32 s'.regs.rax.toBitVec,
            rhs := BitVec.setWidth 32 s''.regs.rax.toBitVec }]))
          · refine ⟨⟨?_, ?_, hkept, h14, h15, hal, ?_⟩, ?_, hbp, ?_, ?_, ?_, ?_, ?_,
              ⟨himg2, hvok2, ?_, grow_trans (grow_trans hgr hgr1) hgr2, hlit2,
                PromotedW.wf hpw2 (PromotedW.wf hpw1 hwf), hscr2,
                (limit_eq himg1 himg2 (PromotedW.ext hpw2)).trans
                  ((limit_eq himg himg1 (PromotedW.ext hpw1)).trans hlim),
                hsrc2,
                hdecl2.trans (hdecl1.trans hdecl),
                freshTrans himg1 (PromotedW.ext hpw2) hgr2
                  (freshTrans himg (PromotedW.ext hpw1) hgr1 hfresh hfresh1) hfresh2,
                ConLecheX86.F2.Prove.Cap16.GoLeafArms.cz_trans (PromotedW.wf hpw1 hwf).toWF himg1 hgr2
                  (PromotedW.wf hpw2 (PromotedW.wf hpw1 hwf)).toWF (PromotedW.keeps hpw2)
                  (ConLecheX86.F2.Prove.Cap16.GoLeafArms.cz_trans hwf.toWF himg hgr1
                    (PromotedW.wf hpw1 hwf).toWF (PromotedW.keeps hpw1) hcz hcz1) hcz2,
                hpz2⟩,
              ⟨?_, ?_, hscracc, hwr, harea, hfit, hargs⟩⟩
            · first
                | exact hsp
                | (apply UInt64.toBitVec_inj.mp; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
            · first | rfl | exact hdf
            · first | exact hbxE | assumption | (rw [← hbxE]; assumption)
            · simp only [List.length_append, List.length_singleton]
              exact hi1
            · simp only [List.length_append, List.length_singleton]
              exact h13'
            · simp only [List.length_append, List.length_singleton]
              lia
            · simp only [List.length_append, List.length_singleton, take_succ hdrop,
                List.map_append, hnf]
              all_goals rfl
            · simp only [List.length_append, List.length_singleton, take_succ hdrop,
                List.map_append, hfi]
              all_goals rfl
            · simp only [List.length_append, List.length_singleton, take_succ hdrop,
                ruleHs_snoc]
              exact chain_step hchain hpw1' hpw2'
            · show V.acc t.regs.r14.toBitVec vi2
              rw [← h14]; exact hva2
            · show StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img2
              exact ConLecheX86.Prove.Store.StoreAcc2.of_grow
                (ConLecheX86.Prove.Store.StoreAcc2.of_grow hsacc hgr1) hgr2
            · show V.acc t.regs.r14.toBitVec vi2
              rw [← h14]; exact hva2
          · simp only [bodyMem, savedFrame, ConLecheX86.F2.Prove.Cap16.CallArgs.cells, env_off, scr_off,
              List.length_append, List.length_singleton, RuleCells_snoc, drop_succ hdrop,
              RuleCells, SepProp.sepConj_emp]
            rw [← h13, ← h13', areaTop8 (r := s.regs.rsp.toBitVec) h8]
            first | rw [hlim1'] at hm | skip
            xnorm_at hm
            first | rw [h14, h15] at hm | skip
            xsep hm
          · simp only [List.length_append, List.length_singleton]
            lia
  · have hdl : done.length = x.rs.length := by lia
    have hd0 : x.rs.drop done.length = [] := List.drop_eq_nil_of_le hge
    have htk : x.rs.take done.length = x.rs := List.take_of_length_le hge
    have hult : s.regs.r12.toBitVec.ult s.regs.rbp.toBitVec = false := by
      rw [hi, hbp]
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat]
      lia
    simp only [bodyMem, savedFrame, ConLecheX86.F2.Prove.Cap16.CallArgs.cells, env_off, hd0,
      RuleCells, SepProp.sepConj_emp]
    xrunH hk
    · xcut (Cut.fire st img vi done)
      · refine ⟨⟨hsp, hdf, hkept, h14, h15, hal, hbxE⟩, ?_, hdl, ?_, ?_, ?_, hmodel, haccc⟩
        · rw [h13, hdl]; exact base_fire x
        · rw [← htk]; exact hnf
        · rw [← htk]; exact hfi
        · rw [← htk]; exact hchain
      · simp only [tailMem, savedFrame, ConLecheX86.F2.Prove.Cap16.CallArgs.cells, env_off]
        xnorm_at hm
        xsep hm
      · lia
    · have hb : s.regs.r12.toBitVec.ult s.regs.rbp.toBitVec = true := by assumption
      rw [hult] at hb
      exact Bool.noConfusion hb

set_option maxRecDepth 8000 in
/-- **The entry** (`cap_promote_rules`, thirteen instructions): `testl %edi, %edi` tests the word offset,
which the contract says is not zero, so the `je` to the `retq` is never taken -- this region proves that.
Four pushes and the alignment word make the frame; `rax` takes the ENV area's base out of the state block,
`r13` the rules area's address (`eb + 8 * off`, the `leaq` with the scaled, zero-extended offset), `ebp` the
rule count and `r12` the counter, which starts at zero. Control falls through into the loop with nothing
promoted yet, so the chain is `nil` and the store, the images and the rules are the contract's own. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : RulesArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region ((rulesC V).Outcome 0 x R ra t) Cut.entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hargs, hacc, hrd, hal, hdi, hsi, hdx⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hdi0, hoff0, hoff32, hsi0, hdx0, himg, hvok, hwf, hsb, hlit, hscr, hsrc, hlimsb, hlive,
    hlen32, hlev32, hpins32, hfit, hpz⟩ := id hargs
  obtain ⟨hsacc, hvacc, hwr, harea, hscracc⟩ := id hacc
  have hsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hfit' : StackFit x.lo x.lim s.regs.rsp.toBitVec needRules := by rw [hsp']; exact hfit
  have harea' : StackArea x.lo s.regs.rsp.toBitVec := by rw [hsp']; exact harea
  have hlo112 : x.lo.toNat + 112 ≤ s.regs.rsp.toBitVec.toNat := by
    have h := hfit'.2
    simp only [needRules, needFire, needKid] at h
    lia
  obtain ⟨hrdF, hwrF⟩ := harea'.guard (slack := 40) (by lia)
  have hrdenv : RdOK (s.regs.r14.toBitVec + 1248#64) 8 := by
    rw [h14]
    exact recRd hsacc.1 (j := 1248) (n := 8) (by lia) (by lia)
  simp only [rulesC, ConLecheX86.F2.Prove.Cap16.CallArgs.cells, base, fireAddr, ConLecheX86.F2.Prove.Cap16.RulesArgs.fireAt, env_off]
  rw [frame5 (r := s.regs.rsp.toBitVec) (by lia)]
  xnorm
  xrunH hk
  · xcut (Cut.loop x.st x.img x.vi [])
    · refine ⟨⟨?_, hdf, hkept, h14, h15, hal, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ⟨himg, hvok, hvacc, Grow2.refl _, hlit, hwf, hscr, rfl, hsrc, rfl,
          fun _ _ h1 h2 => by rw [h2] at h1; simp at h1,
          fun _ hP ht => absurd ht (Nat.not_lt.mpr hP),
          hpz⟩,
        ⟨hsacc, hvacc, hscracc, hwr, harea, hfit, hargs⟩⟩
      · rw [hsp'] <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · first | exact hdx | assumption | (rw [← hdx]; assumption)
      · simp only [List.length_nil] <;> (first | rfl | trivial | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      · exact low32 hsi hlen32
      · simp only [List.length_nil, Nat.mul_zero, base,
          show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, lea8 hdi hoff32]
      · exact Nat.zero_le _
      · simp
      · simp
      · simp only [List.length_nil, List.take_zero, ruleHs, List.flatMap_nil]
        exact .nil
    · simp only [bodyMem, savedFrame, ConLecheX86.F2.Prove.Cap16.CallArgs.cells, base, fireAddr, ConLecheX86.F2.Prove.Cap16.RulesArgs.fireAt, env_off,
        List.length_nil, Nat.mul_zero, List.drop_zero, RuleCells, SepProp.emp_sepConj]
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← h13, ← h12, ← hbp, ← hbx,
        ← h14, ← h15,
        show s.regs.rsp.toBitVec - 40#64 + 40#64 = s.regs.rsp.toBitVec from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 40#64 + 8#64 = s.regs.rsp.toBitVec - 32#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 40#64 + 16#64 = s.regs.rsp.toBitVec - 24#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 40#64 + 24#64 = s.regs.rsp.toBitVec - 16#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 40#64 + 32#64 = s.regs.rsp.toBitVec - 8#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xnormt
      xsep hm
    · simp only [List.length_nil]
      lia
  · exfalso
    have hz : BitVec.setWidth 32 s.regs.rdi.toBitVec = 0#32 := by
      first
        | assumption
        | (have h : BitVec.setWidth 32 s.regs.rdi.toBitVec
              &&& BitVec.setWidth 32 s.regs.rdi.toBitVec = 0#32 := by assumption
           rwa [BitVec.and_self] at h)
    have hzz := low32_eq_zero hz
    lia

theorem capPromoteRules_meets_code {k : Nat} (hk : XInfixAt code k)
    (hkid : (kidCallC V).Meets 0 (Kraken.Labels.label! "cap_promote_kid"))
    (hfire : (fireC V).Meets 0 (Kraken.Labels.label! "cap_promote_fire")) :
    (rulesC V).Meets 0 (Kraken.Labels.label! "cap_promote_rules") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  simp only [memRegion_zero, SepProp.emp_sepConj] at hmem
  obtain ⟨hal, hdf, -⟩ := hcall
  refine (cuts x R ra t).runs_label (fun c => ?_) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc,
      hstk.ret (by decide), hal, hargs.1, hargs.2.2.2.1, hargs.2.2.2.2.1⟩ hmem
  match c with
  | .entry => exact r_entry hk x R ra t
  | .loop st img vi done => exact r_loop hk hkid x R ra t st img vi done
  | .fire st img vi rs' => exact r_fire hk hfire x R ra t st img vi rs'

set_option maxRecDepth 100000 in
theorem code_eq_f2 : code = ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote_rules := by rfl

theorem capPromoteRules_meets_f2 {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote_rules k)
    (hkid : (kidCallC V).Meets 0 (Kraken.Labels.label! "cap_promote_kid"))
    (hfire : (fireC V).Meets 0 (Kraken.Labels.label! "cap_promote_fire")) :
    (rulesC V).Meets 0 (Kraken.Labels.label! "cap_promote_rules") :=
  capPromoteRules_meets_code (code_eq_f2 ▸ hk) hkid hfire

end RulesProof

end ConLecheX86.F2.Prove.Cap16
