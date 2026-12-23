import ConLecheX86.Prove.F9.PinListPass2Base
import ConLecheX86Text.F9A2
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.Prove.F10.B3Words
import ConLecheX86.Prove.F1.DeclView
import X86WP.Heap.Store
import ConLecheX86.M4a.PinnedLink
import X86WP.Loop.Tactic
import ConLecheX86.Prove.F9.BasisHitAt

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link
open ConLecheX86.Prove.Store ConLecheX86.Prove.F9.Pin ConLecheX86.Prove.F9.PinsB ConLecheX86.Prove.F1.Decl

namespace ConLecheX86.Prove.F9.PinList

variable [XHost]

/-! ## Opening the ghost value of a cut's memory under a `wpS` -/

/-- A `wpS` whose memory opens one ghost value (the base's `sat_exists` under the judgement). -/
theorem lr_wpS_open1 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp}
    (h : ∀ y, wpS p Q E s (SepProp.Satisfies (P y))) :
    wpS p Q E s (SepProp.Satisfies (SepProp.sepExists P)) :=
  fun m hm => let ⟨y, hy⟩ := sat_exists hm; h y m hy

/-! ## The slots of a pinned recursor record are inside the H area -/

omit [XHost] in
/-- A slot that reads as a number is inside the H area (M6's `rdS` reads only below `cBIH`). -/
theorem lr_gR_lt {H : Nat → Option BV} {i v : Nat} (h : gR H i = some v) : i < cBIH := by
  have h' : rdS H i = some (.r v) := rOf_some (by rw [← gR_eq]; exact h)
  rw [rdS_eq] at h'
  by_cases hi : i < cBIH
  · exact hi
  · rw [ite_eq_right hi] at h'; exact absurd h' (by simp)

omit [XHost] in
/-- A slot that reads as a name is inside the H area. -/
theorem lr_gN_lt {H : Nat → Option BV} {i : Nat} {v : Name} (h : gN H i = some v) : i < cBIH := by
  have h' : rdS H i = some (.n v) := nOf_some (by rw [← gN_eq]; exact h)
  rw [rdS_eq] at h'
  by_cases hi : i < cBIH
  · exact hi
  · rw [ite_eq_right hi] at h'; exact absurd h' (by simp)

omit [XHost] in
/-- A pinned rule's first slot (its constructor name) is inside the H area. -/
theorem lr_ruleG_lt {H : Nat → Option BV} {q : Nat} {rl : RecRule} (h : ruleG H q = some rl) : q < cBIH := by
  delta ruleG at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_none,
    Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨c, hc, -⟩ := h
  exact lr_gN_lt hc

omit [XHost] in
theorem lr_recG_rec {H : Nat → Option BV} {b : Nat} {cv : ConstantVal} {mi rp : Nat} {isK : Bool}
    {rules : List RecRule} (h : recG H b = some (.recInfo cv mi rp isK rules)) :
    gR H (b + 9) = some rules.length ∧
      ∀ q (hq : q < rules.length), ruleG H (b + 10 + 8 * q) = some rules[q] := by
  delta recG at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_none,
    Option.ite_none_right_eq_some] at h
  obtain ⟨kind, -, nm, -, ty, -, p, -, -, lps, -, h⟩ := h
  split at h
  · simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
      reduceCtorEq, and_false, false_and, exists_false, exists_const] at h
  split at h
  · simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
      reduceCtorEq, and_false, false_and, exists_false, exists_const] at h
  split at h
  · simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨mI, -, rP, -, kk, -, nr, hnr, -, rs, hrs, -, he⟩ := h
    injection he with _ _ _ _ e5
    subst e5
    have hlen : rs.length = nr := by simpa using mapM_some_length hrs
    refine ⟨by rw [hlen]; exact hnr, fun q hq => ?_⟩
    have hq' : q < (List.range nr).length := by simp only [List.length_range]; omega
    obtain ⟨hq2, hg⟩ := mapM_get hrs hq'
    simp only [List.getElem_range] at hg
    exact hg
  · split at h
    · simp only [Option.some.injEq, reduceCtorEq] at h
    · simp only [reduceCtorEq] at h

/-! ## The addresses -/

omit [XHost] in
/-- The rule-count slot (`b + 32 i + 9`) from the pin cursor `r12 = P + 128 i`. -/
theorem lr_addr_nr (S : BitVec 64) (b i : Nat) :
    S + BitVec.ofNat 64 (8192 + 4 * b) + BitVec.ofNat 64 (128 * i) + 36#64 =
      S + 8192#64 + BitVec.ofNat 64 (4 * (b + 32 * i + 9)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- The pin cursor `r12 = P + 128 i` as an offset of the H area's base. -/
theorem lr_addr_rec (S : BitVec 64) (b i : Nat) :
    S + BitVec.ofNat 64 (8192 + 4 * b) + BitVec.ofNat 64 (128 * i) =
      S + 8192#64 + BitVec.ofNat 64 (4 * (b + 32 * i)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-! ## The reads, with the rest of the assertion left to the cancellation -/

/-- A 64-bit read of a cell of the memory. -/
theorem lr_rd64 {Q : SepProp} {a : BitVec 64} {v : BitVec 64}
    (h : ∃ F : SepProp, Q ⊢ (a ↦₆₄ v) ∗ F) : MemRd (SepProp.Satisfies Q) a .W64 v := by
  obtain ⟨F, h⟩ := h; exact MemRd.of_pts64 h

/-- A 32-bit read of cell `q` of a list of 32-bit cells. -/
theorem lr_rd_slot {Q : SepProp} {a ea : BitVec 64} {vs : List (BitVec 32)} {q : Nat}
    (h : ∃ F : SepProp, Q ⊢ X86WP.Heap.pointsToWords32 a vs ∗ F)
    (hea : ea = a + BitVec.ofNat 64 (4 * q))
    (hq : q < vs.length) : MemRd (SepProp.Satisfies Q) ea .W32 (vs.getD q 0#32) := by
  obtain ⟨F, h⟩ := h; exact BasisHitAt.rd_slot h hea hq

/-- A 32-bit read of the high half of word `q` of a word list. -/
theorem lr_rd_hi {Q : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {q : Nat}
    (h : ∃ F : SepProp, Q ⊢ (a ↦₆₄* ws) ∗ F) (hea : ea = a + BitVec.ofNat 64 (8 * q) + 4#64)
    (hq : q < ws.length) :
    MemRd (SepProp.Satisfies Q) ea .W32 ((ws.getD q 0#64 >>> 32).setWidth 32) := by
  obtain ⟨F, h⟩ := h; exact BlkMember.rd_hi h hea hq

omit [XHost] in
/-- The rule slot `40(%r12,%rax,1)` with `%rax = j`. -/
theorem lr_addr_rule (S : BitVec 64) (b i j : Nat) :
    S + BitVec.ofNat 64 (8192 + 4 * b) + BitVec.ofNat 64 (128 * i)
        + BitVec.ofNat 64 j * 32#64 + 40#64 =
      S + 8192#64 + BitVec.ofNat 64 (4 * (b + 32 * i + 10 + 8 * j)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- `cmpl 36(%r12), %eax` compares `j` with the rule count exactly (`j < 2 ^ 32`). -/
theorem lr_cmp_eq {j : Nat} (v : BitVec 32) (h32 : j < 2 ^ 32) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 j) = v) ↔ j = v.toNat := by
  constructor
  · intro h
    have h' := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h'
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega

/-! ## The region -/

end ConLecheX86.Prove.F9.PinList
