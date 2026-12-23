import ConLecheX86.F2.Prove.F7.StructEtaFullCounts
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.WordsAt2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.StructEtaFullSuffix
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

variable [XHost]

/-- The machine state after the two loads of the block: `rcx` the IND list's count word, zero-extended, and
`rdi` the frame slot. -/
def afterReads (s : MachineData) (cT : BitVec 32) (slot : BitVec 64) : MachineData :=
  { s with
    regs := { s.regs with rcx := ⟨BitVec.setWidth 64 cT⟩, rdi := ⟨slot⟩ } }

/-- **The count-test suffix of `struct_eta_full`.**

The four cells the block reads are carved out of the assertion at the machine's own addresses, with the four
access facts beside them; the three exits are the hypotheses `hArena`, `hCount` and `hOk`. -/
theorem counts_suffix {code : Program} {k : Nat} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {F : SepProp} {cT cC : BitVec 32} {slot w8 : BitVec 64}
    (hk : XInfixAt code k)
    (hrdT : RdOK s.regs.rsi.toBitVec 4)
    (hrdS : RdOK (s.regs.rbp.toBitVec + 64#64) 8)
    (hrdW : RdOK (s.regs.r15.toBitVec + slot * 4#64 + 8#64) 8)
    (hrdC : RdOK s.regs.r13.toBitVec 4)
    (hArena : (BitVec.setWidth 64 cT == w8) = false →
      ExitS E (Kraken.label! "struct_eta_full__false")
        { afterReads s cT slot with status := Flags.sub (BitVec.setWidth 64 cT) w8 }
        ((s.regs.rsi.toBitVec ↦₃₂ cT) ∗
          ((s.regs.rbp.toBitVec + 64#64) ↦₆₄ slot) ∗
          ((s.regs.r15.toBitVec + slot * 4#64 + 8#64) ↦₆₄ w8) ∗
          ((s.regs.r13.toBitVec ↦₃₂ cC) ∗ F)).Satisfies)
    (hCount : BitVec.setWidth 64 cT = w8 → (cT == cC) = false →
      ExitS E (Kraken.label! "struct_eta_full__false")
        { afterReads s cT slot with status := Flags.sub cT cC }
        ((s.regs.rsi.toBitVec ↦₃₂ cT) ∗
          ((s.regs.rbp.toBitVec + 64#64) ↦₆₄ slot) ∗
          ((s.regs.r15.toBitVec + slot * 4#64 + 8#64) ↦₆₄ w8) ∗
          ((s.regs.r13.toBitVec ↦₃₂ cC) ∗ F)).Satisfies)
    (hOk : BitVec.setWidth 64 cT = w8 → cT = cC →
      wpS [] Q E { afterReads s cT slot with status := Flags.sub cT cC }
        ((s.regs.rsi.toBitVec ↦₃₂ cT) ∗
          ((s.regs.rbp.toBitVec + 64#64) ↦₆₄ slot) ∗
          ((s.regs.r15.toBitVec + slot * 4#64 + 8#64) ↦₆₄ w8) ∗
          ((s.regs.r13.toBitVec ↦₃₂ cC) ∗ F)).Satisfies) :
    wpS ⸨prog|
      movl (%rsi), %ecx
      movq 64(%rbp), %rdi
      cmpq 8(%r15,%rdi,4), %rcx
      jne struct_eta_full__false
      cmpl (%r13), %ecx
      jne struct_eta_full__false⸩ Q E s
      ((s.regs.rsi.toBitVec ↦₃₂ cT) ∗
        ((s.regs.rbp.toBitVec + 64#64) ↦₆₄ slot) ∗
        ((s.regs.r15.toBitVec + slot * 4#64 + 8#64) ↦₆₄ w8) ∗
        ((s.regs.r13.toBitVec ↦₃₂ cC) ∗ F)).Satisfies := by
  xrun hk
  · exact hArena ‹_›
  · exact hCount ‹_› ‹_›
  · exact hOk ‹_› ‹_›

/-- The assertion the block form reads: the env words, the store words, the frame slot at `rbp + 64` and the
arena's 64-bit value at `r15 + 4 slot + 8`, then the caller's frame. -/
def blocksAssert (s : MachineData) (eb bC slot w8 : BitVec 64) (ews wsC : List (BitVec 64))
    (F : SepProp) : SepProp :=
  (eb ↦₆₄* ews) ∗ (((s.regs.rbp.toBitVec + 64#64) ↦₆₄ slot) ∗
    (((s.regs.r15.toBitVec + slot * 4#64 + 8#64) ↦₆₄ w8) ∗ ((bC ↦₆₄* wsC) ∗ F)))

/-- What stays of the two blocks once the two count halves are carved out of them. -/
def blocksRest (s : MachineData) (eb bC : BitVec 64) (ews wsC : List (BitVec 64)) (pT pC : Nat)
    (F : SepProp) : SepProp :=
  (((s.regs.rsi.toBitVec + 4#64) ↦₃₂ (ews.getD pT 0#64).extractLsb' 32 32) ∗
      ((eb ↦₆₄* ews.take pT) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄* ews.drop (pT + 1)))) ∗
    ((((s.regs.r13.toBitVec + 4#64) ↦₃₂ (wsC.getD pC 0#64).extractLsb' 32 32) ∗
      ((bC ↦₆₄* wsC.take pC) ∗ ((s.regs.r13.toBitVec + 8#64) ↦₆₄* wsC.drop (pC + 1)))) ∗ F)

/-- **The block form of `counts_suffix`.**  Nothing comes out of the caller's assertion: the two counts are
carved here, out of `ListAt`, and the leftovers go into the frame as `blocksRest`. -/
theorem counts_suffix_blocks {code : Program} {k : Nat} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {F : SepProp}
    {ews wsC : List (BitVec 64)} {limT limC pT pC : Nat} {hsT hsC : List Nat}
    {eb bC slot w8 : BitVec 64}
    (hk : XInfixAt code k)
    (hLT : ConLecheX86.Prove.Env.ListAt ews limT pT hsT) (hlimT : limT ≤ ews.length)
    (hLC : ConLecheX86.Prove.Env.ListAt wsC limC pC hsC) (hlimC : limC ≤ wsC.length)
    (hrsi : s.regs.rsi.toBitVec = eb + BitVec.ofNat 64 (8 * pT))
    (hr13 : s.regs.r13.toBitVec = bC + BitVec.ofNat 64 (8 * pC))
    (hrdT : RdOK s.regs.rsi.toBitVec 4)
    (hrdS : RdOK (s.regs.rbp.toBitVec + 64#64) 8)
    (hrdW : RdOK (s.regs.r15.toBitVec + slot * 4#64 + 8#64) 8)
    (hrdC : RdOK s.regs.r13.toBitVec 4)
    (hArena : (BitVec.setWidth 64 ((ews.getD pT 0#64).extractLsb' 0 32) == w8) = false →
      ExitS E (Kraken.label! "struct_eta_full__false")
        { afterReads s ((ews.getD pT 0#64).extractLsb' 0 32) slot with
          status := Flags.sub (BitVec.setWidth 64 ((ews.getD pT 0#64).extractLsb' 0 32)) w8 }
        (blocksAssert s eb bC slot w8 ews wsC F).Satisfies)
    (hCount : BitVec.setWidth 64 ((ews.getD pT 0#64).extractLsb' 0 32) = w8 →
      ((ews.getD pT 0#64).extractLsb' 0 32 == (wsC.getD pC 0#64).extractLsb' 0 32) = false →
      ExitS E (Kraken.label! "struct_eta_full__false")
        { afterReads s ((ews.getD pT 0#64).extractLsb' 0 32) slot with
          status := Flags.sub ((ews.getD pT 0#64).extractLsb' 0 32)
            ((wsC.getD pC 0#64).extractLsb' 0 32) }
        (blocksAssert s eb bC slot w8 ews wsC F).Satisfies)
    (hOk : BitVec.setWidth 64 ((ews.getD pT 0#64).extractLsb' 0 32) = w8 →
      (ews.getD pT 0#64).extractLsb' 0 32 = (wsC.getD pC 0#64).extractLsb' 0 32 →
      wpS [] Q E
        { afterReads s ((ews.getD pT 0#64).extractLsb' 0 32) slot with
          status := Flags.sub ((ews.getD pT 0#64).extractLsb' 0 32)
            ((wsC.getD pC 0#64).extractLsb' 0 32) }
        (blocksAssert s eb bC slot w8 ews wsC F).Satisfies) :
    wpS ⸨prog|
      movl (%rsi), %ecx
      movq 64(%rbp), %rdi
      cmpq 8(%r15,%rdi,4), %rcx
      jne struct_eta_full__false
      cmpl (%r13), %ecx
      jne struct_eta_full__false⸩ Q E s
      (blocksAssert s eb bC slot w8 ews wsC F).Satisfies := by
  have hEq : blocksAssert s eb bC slot w8 ews wsC F =
      ((s.regs.rsi.toBitVec ↦₃₂ (ews.getD pT 0#64).extractLsb' 0 32) ∗
        (((s.regs.rbp.toBitVec + 64#64) ↦₆₄ slot) ∗
          (((s.regs.r15.toBitVec + slot * 4#64 + 8#64) ↦₆₄ w8) ∗
            ((s.regs.r13.toBitVec ↦₃₂ (wsC.getD pC 0#64).extractLsb' 0 32) ∗
              blocksRest s eb bC ews wsC pT pC F)))) := by
    simp only [blocksAssert, blocksRest,
      ConLecheX86.F2.Prove.F7.StructEtaFullCounts.count_cell_of_listAt hLT hlimT hrsi,
      ConLecheX86.F2.Prove.F7.StructEtaFullCounts.count_cell_of_listAt hLC hlimC hr13]
    ac_rfl
  rw [hEq] at hArena hCount hOk ⊢
  exact counts_suffix hk hrdT hrdS hrdW hrdC hArena hCount hOk

/-- The assertion of the three-block form: env words, the frame slot, the arena units, the store words. -/
def blocksAssertA (s : MachineData) (eb bC bA slot : BitVec 64)
    (ews wsC : List (BitVec 64)) (usA : List (BitVec 32)) (F : SepProp) : SepProp :=
  (eb ↦₆₄* ews) ∗ (((s.regs.rbp.toBitVec + 64#64) ↦₆₄ slot) ∗
    ((X86WP.Heap.pointsToWords32 bA usA) ∗ ((bC ↦₆₄* wsC) ∗ F)))

/-- What stays of the arena units once units `u + 2`, `u + 3` (the 64-bit cell at `r15 + 4 slot + 8`) are carved
out of them. -/
def arenaRest (s : MachineData) (bA slot : BitVec 64) (usA : List (BitVec 32)) (u : Nat)
    (F : SepProp) : SepProp :=
  (X86WP.Heap.pointsToWords32 bA (usA.take (u + 2))) ∗
    ((X86WP.Heap.pointsToWords32 (s.regs.r15.toBitVec + slot * 4#64 + 8#64 + 8#64) (usA.drop (u + 2 + 2))) ∗ F)

/-- **The three-block form.**  `hu` is the region's own index fact (`us' + 4 ≤ us.length`) and `hslot`
its identity between the frame slot and the spine length. -/
theorem counts_suffix_blocks_arena {code : Program} {k : Nat} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {F : SepProp}
    {ews wsC : List (BitVec 64)} {usA : List (BitVec 32)} {limT limC pT pC u : Nat} {hsT hsC : List Nat}
    {eb bC bA slot : BitVec 64}
    (hk : XInfixAt code k)
    (hLT : ConLecheX86.Prove.Env.ListAt ews limT pT hsT) (hlimT : limT ≤ ews.length)
    (hLC : ConLecheX86.Prove.Env.ListAt wsC limC pC hsC) (hlimC : limC ≤ wsC.length)
    (hrsi : s.regs.rsi.toBitVec = eb + BitVec.ofNat 64 (8 * pT))
    (hr13 : s.regs.r13.toBitVec = bC + BitVec.ofNat 64 (8 * pC))
    (hr15 : s.regs.r15.toBitVec = bA)
    (hslot : slot = BitVec.ofNat 64 u)
    (hu : u + 4 ≤ usA.length)
    (hrdT : RdOK s.regs.rsi.toBitVec 4)
    (hrdS : RdOK (s.regs.rbp.toBitVec + 64#64) 8)
    (hrdW : RdOK (s.regs.r15.toBitVec + slot * 4#64 + 8#64) 8)
    (hrdC : RdOK s.regs.r13.toBitVec 4)
    (hArena : (BitVec.setWidth 64 ((ews.getD pT 0#64).extractLsb' 0 32) == u64At usA (u + 2)) = false →
      ExitS E (Kraken.label! "struct_eta_full__false")
        { afterReads s ((ews.getD pT 0#64).extractLsb' 0 32) slot with
          status := Flags.sub (BitVec.setWidth 64 ((ews.getD pT 0#64).extractLsb' 0 32))
            (u64At usA (u + 2)) }
        (blocksAssertA s eb bC bA slot ews wsC usA F).Satisfies)
    (hCount : BitVec.setWidth 64 ((ews.getD pT 0#64).extractLsb' 0 32) = u64At usA (u + 2) →
      ((ews.getD pT 0#64).extractLsb' 0 32 == (wsC.getD pC 0#64).extractLsb' 0 32) = false →
      ExitS E (Kraken.label! "struct_eta_full__false")
        { afterReads s ((ews.getD pT 0#64).extractLsb' 0 32) slot with
          status := Flags.sub ((ews.getD pT 0#64).extractLsb' 0 32)
            ((wsC.getD pC 0#64).extractLsb' 0 32) }
        (blocksAssertA s eb bC bA slot ews wsC usA F).Satisfies)
    (hOk : BitVec.setWidth 64 ((ews.getD pT 0#64).extractLsb' 0 32) = u64At usA (u + 2) →
      (ews.getD pT 0#64).extractLsb' 0 32 = (wsC.getD pC 0#64).extractLsb' 0 32 →
      wpS [] Q E
        { afterReads s ((ews.getD pT 0#64).extractLsb' 0 32) slot with
          status := Flags.sub ((ews.getD pT 0#64).extractLsb' 0 32)
            ((wsC.getD pC 0#64).extractLsb' 0 32) }
        (blocksAssertA s eb bC bA slot ews wsC usA F).Satisfies) :
    wpS ⸨prog|
      movl (%rsi), %ecx
      movq 64(%rbp), %rdi
      cmpq 8(%r15,%rdi,4), %rcx
      jne struct_eta_full__false
      cmpl (%r13), %ecx
      jne struct_eta_full__false⸩ Q E s
      (blocksAssertA s eb bC bA slot ews wsC usA F).Satisfies := by
  have hj : u + 2 + 1 < usA.length := by omega
  have haddr : bA + BitVec.ofNat 64 (4 * (u + 2)) = s.regs.r15.toBitVec + slot * 4#64 + 8#64 := by
    rw [hr15, hslot] at *
    bv_omega
  have hEq : blocksAssertA s eb bC bA slot ews wsC usA F =
      blocksAssert s eb bC slot (u64At usA (u + 2)) ews wsC (arenaRest s bA slot usA u F) := by
    simp only [blocksAssertA, blocksAssert, arenaRest,
      ConLecheX86.Prove.Store.WordsU.words32_pair bA usA (u + 2) hj, haddr]
    ac_rfl
  rw [hEq] at hArena hCount hOk ⊢
  exact counts_suffix_blocks hk hLT hlimT hLC hlimC hrsi hr13 hrdT hrdS hrdW hrdC hArena hCount hOk

/-- Two 32-bit count cells carved out of ONE word block, at two positions.  The rest of the block is the
existential `R`: on one side of the split it is the two pieces of `take pT`, on the other the two pieces
of `drop (pT + 1)`, and the caller does not need to know which. -/
theorem two_cells {ews : List (BitVec 64)} {eb rT rC : BitVec 64} {pT pC : Nat}
    (hpT : pT < ews.length) (hpC : pC < ews.length) (hne : pT ≠ pC)
    (hrT : rT = eb + BitVec.ofNat 64 (8 * pT)) (hrC : rC = eb + BitVec.ofNat 64 (8 * pC)) :
    ∃ R, (eb ↦₆₄* ews) =
      ((rT ↦₃₂ (ews.getD pT 0#64).extractLsb' 0 32) ∗
        (((rT + 4#64) ↦₃₂ (ews.getD pT 0#64).extractLsb' 32 32) ∗
          ((rC ↦₃₂ (ews.getD pC 0#64).extractLsb' 0 32) ∗
            (((rC + 4#64) ↦₃₂ (ews.getD pC 0#64).extractLsb' 32 32) ∗ R)))) := by
  rcases Nat.lt_or_ge pC pT with hlt | hge
  · have hlen : pC < (ews.take pT).length := by
      rw [List.length_take]; omega
    have hgC : (ews.take pT).getD pC 0#64 = ews.getD pC 0#64 := by
      simp [List.getD_eq_getElem?_getD, hlt]
    refine ⟨((eb ↦₆₄* (ews.take pT).take pC) ∗ ((rC + 8#64) ↦₆₄* (ews.take pT).drop (pC + 1))) ∗
      ((rT + 8#64) ↦₆₄* ews.drop (pT + 1)), ?_⟩
    rw [X86WP.Heap.WordList.words_cell eb ews pT hpT, ← hrT,
      X86WP.Heap.WordList.words_cell eb (ews.take pT) pC hlen, ← hrC, hgC,
      X86WP.Heap.pointsTo64_halves rT (ews.getD pT 0#64),
      X86WP.Heap.pointsTo64_halves rC (ews.getD pC 0#64)]
    ac_rfl
  · have hlt : pT < pC := by omega
    have hj : pC - (pT + 1) < (ews.drop (pT + 1)).length := by
      rw [List.length_drop]; omega
    have hgC : (ews.drop (pT + 1)).getD (pC - (pT + 1)) 0#64 = ews.getD pC 0#64 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
      congr 2
      omega
    have hcell : rT + 8#64 + BitVec.ofNat 64 (8 * (pC - (pT + 1))) = rC := by
      subst hrT; subst hrC
      have h8 : 8 * (pC - (pT + 1)) = 8 * pC - 8 * pT - 8 := by omega
      rw [h8]
      bv_omega
    refine ⟨((rT + 8#64) ↦₆₄* (ews.drop (pT + 1)).take (pC - (pT + 1))) ∗
      (((rC + 8#64) ↦₆₄* (ews.drop (pT + 1)).drop (pC - (pT + 1) + 1)) ∗
        (eb ↦₆₄* ews.take pT)), ?_⟩
    rw [X86WP.Heap.WordList.words_cell eb ews pT hpT, ← hrT,
      X86WP.Heap.WordList.words_cell (rT + 8#64) (ews.drop (pT + 1)) (pC - (pT + 1)) hj, hcell, hgC,
      X86WP.Heap.pointsTo64_halves rT (ews.getD pT 0#64),
      X86WP.Heap.pointsTo64_halves rC (ews.getD pC 0#64)]
    ac_rfl

/-- The one-block assertion: the word list that holds BOTH counted lists, the frame slot, the image
words, the caller's frame. -/
def blocksAssertOne (s : MachineData) (eb bA sa slot : BitVec 64) (ews : List (BitVec 64)) (usA : List (BitVec 32))
    (F : SepProp) : SepProp :=
  (eb ↦₆₄* ews) ∗ ((sa ↦₆₄ slot) ∗ ((X86WP.Heap.pointsToWords32 bA usA) ∗ F))

/-- **The one-block call form**, same interface as `counts_suffix_at`: the caller's own assertion `M`
and slot address `sa`, one equation as the only obligation.  `hne` is the one thing the two-block form
does not need: with `pT = pC` the statement would ask for the same memory twice. -/
theorem counts_suffix_one_at {code : Program} {k : Nat} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {F M : SepProp}
    {ews : List (BitVec 64)} {usA : List (BitVec 32)} {limT limC pT pC u : Nat} {hsT hsC : List Nat}
    {eb bA sa slot : BitVec 64}
    (hk : XInfixAt code k)
    (hLT : ConLecheX86.Prove.Env.ListAt ews limT pT hsT) (hlimT : limT ≤ ews.length)
    (hLC : ConLecheX86.Prove.Env.ListAt ews limC pC hsC) (hlimC : limC ≤ ews.length)
    (hne : pT ≠ pC)
    (hrsi : s.regs.rsi.toBitVec = eb + BitVec.ofNat 64 (8 * pT))
    (hr13 : s.regs.r13.toBitVec = eb + BitVec.ofNat 64 (8 * pC))
    (hr15 : s.regs.r15.toBitVec = bA)
    (hsa : sa = s.regs.rbp.toBitVec + 64#64)
    (hslot : slot = BitVec.ofNat 64 u)
    (hu : u + 4 ≤ usA.length)
    (hM : M = blocksAssertOne s eb bA sa slot ews usA F)
    (hrdT : RdOK s.regs.rsi.toBitVec 4)
    (hrdS : RdOK sa 8)
    (hrdW : RdOK (s.regs.r15.toBitVec + slot * 4#64 + 8#64) 8)
    (hrdC : RdOK s.regs.r13.toBitVec 4)
    (hArena : (BitVec.setWidth 64 ((ews.getD pT 0#64).extractLsb' 0 32) == u64At usA (u + 2)) = false →
      ExitS E (Kraken.label! "struct_eta_full__false")
        { afterReads s ((ews.getD pT 0#64).extractLsb' 0 32) slot with
          status := Flags.sub (BitVec.setWidth 64 ((ews.getD pT 0#64).extractLsb' 0 32))
            (u64At usA (u + 2)) }
        M.Satisfies)
    (hCount : BitVec.setWidth 64 ((ews.getD pT 0#64).extractLsb' 0 32) = u64At usA (u + 2) →
      ((ews.getD pT 0#64).extractLsb' 0 32 == (ews.getD pC 0#64).extractLsb' 0 32) = false →
      ExitS E (Kraken.label! "struct_eta_full__false")
        { afterReads s ((ews.getD pT 0#64).extractLsb' 0 32) slot with
          status := Flags.sub ((ews.getD pT 0#64).extractLsb' 0 32)
            ((ews.getD pC 0#64).extractLsb' 0 32) }
        M.Satisfies)
    (hOk : BitVec.setWidth 64 ((ews.getD pT 0#64).extractLsb' 0 32) = u64At usA (u + 2) →
      (ews.getD pT 0#64).extractLsb' 0 32 = (ews.getD pC 0#64).extractLsb' 0 32 →
      wpS [] Q E
        { afterReads s ((ews.getD pT 0#64).extractLsb' 0 32) slot with
          status := Flags.sub ((ews.getD pT 0#64).extractLsb' 0 32)
            ((ews.getD pC 0#64).extractLsb' 0 32) }
        M.Satisfies) :
    wpS ⸨prog|
      movl (%rsi), %ecx
      movq 64(%rbp), %rdi
      cmpq 8(%r15,%rdi,4), %rcx
      jne struct_eta_full__false
      cmpl (%r13), %ecx
      jne struct_eta_full__false⸩ Q E s M.Satisfies := by
  subst hM
  subst hsa
  obtain ⟨R, hR⟩ := two_cells
    (ConLecheX86.F2.Prove.F7.StructEtaFullCounts.lt_of_listAt hLT hlimT)
    (ConLecheX86.F2.Prove.F7.StructEtaFullCounts.lt_of_listAt hLC hlimC) hne hrsi hr13
  have hj : u + 2 + 1 < usA.length := by omega
  have haddr : bA + BitVec.ofNat 64 (4 * (u + 2)) = s.regs.r15.toBitVec + slot * 4#64 + 8#64 := by
    rw [hr15, hslot] at *
    bv_omega
  have hEq : blocksAssertOne s eb bA (s.regs.rbp.toBitVec + 64#64) slot ews usA F =
      ((s.regs.rsi.toBitVec ↦₃₂ (ews.getD pT 0#64).extractLsb' 0 32) ∗
        (((s.regs.rbp.toBitVec + 64#64) ↦₆₄ slot) ∗
          (((s.regs.r15.toBitVec + slot * 4#64 + 8#64) ↦₆₄ u64At usA (u + 2)) ∗
            ((s.regs.r13.toBitVec ↦₃₂ (ews.getD pC 0#64).extractLsb' 0 32) ∗
              (((s.regs.rsi.toBitVec + 4#64) ↦₃₂ (ews.getD pT 0#64).extractLsb' 32 32) ∗
                (((s.regs.r13.toBitVec + 4#64) ↦₃₂ (ews.getD pC 0#64).extractLsb' 32 32) ∗
                  (R ∗ arenaRest s bA slot usA u F))))))) := by
    simp only [blocksAssertOne, arenaRest, hR,
      ConLecheX86.Prove.Store.WordsU.words32_pair bA usA (u + 2) hj, haddr]
    ac_rfl
  rw [hEq] at hArena hCount hOk ⊢
  exact counts_suffix hk hrdT hrdS hrdW hrdC hArena hCount hOk

/-- The state after the two reads, when `r13` holds what `rsi` holds. -/
def afterReadsSame (s : MachineData) (cT : BitVec 32) (slot : BitVec 64) : MachineData :=
  { s with regs := { s.regs with rcx := ⟨BitVec.setWidth 64 cT⟩, rdi := ⟨slot⟩, r13 := s.regs.rsi } }

/-- A state whose `r13` field is set to its own `rsi` is that state, given the register equation. -/
theorem state_r13_eq {s : MachineData} (h : s.regs.r13 = s.regs.rsi) :
    { s with regs := { s.regs with r13 := s.regs.rsi } } = s := by
  rw [← h]

/-- The count test over ONE cell read twice: `r13 = rsi`, so the second compare is reflexive and only
two exits remain. -/
theorem counts_same {code : Program} {k : Nat} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {F : SepProp} {cT : BitVec 32}
    {slot w8 : BitVec 64}
    (hk : XInfixAt code k)
    (hrdT : RdOK s.regs.rsi.toBitVec 4)
    (hrdS : RdOK (s.regs.rbp.toBitVec + 64#64) 8)
    (hrdW : RdOK (s.regs.r15.toBitVec + slot * 4#64 + 8#64) 8)
    (hArena : (BitVec.setWidth 64 cT == w8) = false →
      ExitS E (Kraken.label! "struct_eta_full__false")
        { afterReadsSame s cT slot with status := Flags.sub (BitVec.setWidth 64 cT) w8 }
        ((s.regs.rsi.toBitVec ↦₃₂ cT) ∗
          (((s.regs.rbp.toBitVec + 64#64) ↦₆₄ slot) ∗
            (((s.regs.r15.toBitVec + slot * 4#64 + 8#64) ↦₆₄ w8) ∗ F))).Satisfies)
    (hOk : BitVec.setWidth 64 cT = w8 →
      wpS [] Q E { afterReadsSame s cT slot with status := Flags.sub cT cT }
        ((s.regs.rsi.toBitVec ↦₃₂ cT) ∗
          (((s.regs.rbp.toBitVec + 64#64) ↦₆₄ slot) ∗
            (((s.regs.r15.toBitVec + slot * 4#64 + 8#64) ↦₆₄ w8) ∗ F))).Satisfies) :
    wpS ⸨prog|
      movl (%rsi), %ecx
      movq 64(%rbp), %rdi
      cmpq 8(%r15,%rdi,4), %rcx
      jne struct_eta_full__false
      cmpl (%r13), %ecx
      jne struct_eta_full__false⸩ Q E { s with regs := { s.regs with r13 := s.regs.rsi } }
      ((s.regs.rsi.toBitVec ↦₃₂ cT) ∗
        (((s.regs.rbp.toBitVec + 64#64) ↦₆₄ slot) ∗
          (((s.regs.r15.toBitVec + slot * 4#64 + 8#64) ↦₆₄ w8) ∗ F))).Satisfies := by
  xrun hk
  · exact hArena ‹_›
  · exact hOk ‹_›

/-- **The same-list call form**, the companion of `counts_suffix_one_at` for `pT = pC`: one block, one
`ListAt`, three access facts, TWO exits, and the register equation `r13 = rsi` instead of `hne`. -/
theorem counts_suffix_same_at {code : Program} {k : Nat} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {F M : SepProp}
    {ews : List (BitVec 64)} {usA : List (BitVec 32)} {limT pT u : Nat} {hsT : List Nat}
    {eb bA sa slot : BitVec 64}
    (hk : XInfixAt code k)
    (hLT : ConLecheX86.Prove.Env.ListAt ews limT pT hsT) (hlimT : limT ≤ ews.length)
    (hrsi : s.regs.rsi.toBitVec = eb + BitVec.ofNat 64 (8 * pT))
    (hr13 : s.regs.r13 = s.regs.rsi)
    (hr15 : s.regs.r15.toBitVec = bA)
    (hsa : sa = s.regs.rbp.toBitVec + 64#64)
    (hslot : slot = BitVec.ofNat 64 u)
    (hu : u + 4 ≤ usA.length)
    (hM : M = blocksAssertOne s eb bA sa slot ews usA F)
    (hrdT : RdOK s.regs.rsi.toBitVec 4)
    (hrdS : RdOK sa 8)
    (hrdW : RdOK (s.regs.r15.toBitVec + slot * 4#64 + 8#64) 8)
    (hArena : (BitVec.setWidth 64 ((ews.getD pT 0#64).extractLsb' 0 32) == u64At usA (u + 2)) = false →
      ExitS E (Kraken.label! "struct_eta_full__false")
        { afterReadsSame s ((ews.getD pT 0#64).extractLsb' 0 32) slot with
          status := Flags.sub (BitVec.setWidth 64 ((ews.getD pT 0#64).extractLsb' 0 32))
            (u64At usA (u + 2)) }
        M.Satisfies)
    (hOk : BitVec.setWidth 64 ((ews.getD pT 0#64).extractLsb' 0 32) = u64At usA (u + 2) →
      wpS [] Q E
        { afterReadsSame s ((ews.getD pT 0#64).extractLsb' 0 32) slot with
          status := Flags.sub ((ews.getD pT 0#64).extractLsb' 0 32)
            ((ews.getD pT 0#64).extractLsb' 0 32) }
        M.Satisfies) :
    wpS ⸨prog|
      movl (%rsi), %ecx
      movq 64(%rbp), %rdi
      cmpq 8(%r15,%rdi,4), %rcx
      jne struct_eta_full__false
      cmpl (%r13), %ecx
      jne struct_eta_full__false⸩ Q E s M.Satisfies := by
  subst hM
  subst hsa
  have hj : u + 2 + 1 < usA.length := by omega
  have haddr : bA + BitVec.ofNat 64 (4 * (u + 2)) = s.regs.r15.toBitVec + slot * 4#64 + 8#64 := by
    rw [hr15, hslot] at *
    bv_omega
  have hEq : blocksAssertOne s eb bA (s.regs.rbp.toBitVec + 64#64) slot ews usA F =
      ((s.regs.rsi.toBitVec ↦₃₂ (ews.getD pT 0#64).extractLsb' 0 32) ∗
        (((s.regs.rbp.toBitVec + 64#64) ↦₆₄ slot) ∗
          (((s.regs.r15.toBitVec + slot * 4#64 + 8#64) ↦₆₄ u64At usA (u + 2)) ∗
            (((s.regs.rsi.toBitVec + 4#64) ↦₃₂ (ews.getD pT 0#64).extractLsb' 32 32) ∗
              (((eb ↦₆₄* ews.take pT) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄* ews.drop (pT + 1))) ∗
                arenaRest s bA slot usA u F))))) := by
    simp only [blocksAssertOne, arenaRest,
      ConLecheX86.F2.Prove.F7.StructEtaFullCounts.count_cell_of_listAt hLT hlimT hrsi,
      ConLecheX86.Prove.Store.WordsU.words32_pair bA usA (u + 2) hj, haddr]
    ac_rfl
  rw [hEq] at hArena hOk ⊢
  exact state_r13_eq hr13 ▸ counts_same hk hrdT hrdS hrdW hArena hOk

end ConLecheX86.F2.Prove.F7.StructEtaFullSuffix

/-! ## Axiom guards -/
