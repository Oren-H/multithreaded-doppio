import ConLecheX86.Prove.Lvl.LeqFacts
import ConLecheX86Text.Lvl1
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.Prove.Lvl.LeqSplit

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.Lvl.LvlC ConLecheX86.Prove.Lvl.LeqModel

namespace ConLecheX86.Prove.Lvl.Leq

variable [XHost]

/-! ## Helpers -/

omit [XHost] in
theorem r1_succ_kid {st : Store} {h a : Handle} (hd : (st.decodeL h).isSome = true)
    (hv : st.viewL? h = some (.succ a)) : a < h ∧ (st.decodeL a).isSome = true := by
  obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hd
  rcases U with _ | u1 | ⟨u1, u2⟩ | ⟨u1, u2⟩ | p
  · have hi := decodeL_inv hU; rw [hv] at hi; cases hi
  · obtain ⟨a', hv', ha, hda⟩ := decodeL_inv hU
    rw [hv] at hv'; cases hv'
    exact ⟨ha, by rw [hda]; rfl⟩
  · obtain ⟨a', b', hv', -⟩ := decodeL_inv hU; rw [hv] at hv'; cases hv'
  · obtain ⟨a', b', hv', -⟩ := decodeL_inv hU; rw [hv] at hv'; cases hv'
  · obtain ⟨a', hv', -⟩ := decodeL_inv hU; rw [hv] at hv'; cases hv'

omit [XHost] in
theorem r1_param_lt {st : Store} {h a : Handle} (hd : (st.decodeL h).isSome = true)
    (hv : st.viewL? h = some (.param a)) : a < h := by
  obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hd
  rcases U with _ | u1 | ⟨u1, u2⟩ | ⟨u1, u2⟩ | p
  · have hi := decodeL_inv hU; rw [hv] at hi; cases hi
  · obtain ⟨a', hv', -⟩ := decodeL_inv hU; rw [hv] at hv'; cases hv'
  · obtain ⟨a', b', hv', -⟩ := decodeL_inv hU; rw [hv] at hv'; cases hv'
  · obtain ⟨a', b', hv', -⟩ := decodeL_inv hU; rw [hv] at hv'; cases hv'
  · obtain ⟨a', hv', ha, -⟩ := decodeL_inv hU
    rw [hv] at hv'; cases hv'
    exact ha

omit [XHost] in
theorem r1_imax_kids {st : Store} {h a b : Handle} (hd : (st.decodeL h).isSome = true)
    (hv : st.viewL? h = some (.imax a b)) : a < h ∧ b < h := by
  obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hd
  rcases U with _ | u1 | ⟨u1, u2⟩ | ⟨u1, u2⟩ | p
  · have hi := decodeL_inv hU; rw [hv] at hi; cases hi
  · obtain ⟨a', hv', -⟩ := decodeL_inv hU; rw [hv] at hv'; cases hv'
  · obtain ⟨a', b', hv', -⟩ := decodeL_inv hU; rw [hv] at hv'; cases hv'
  · obtain ⟨a', b', hv', ha, hb, -⟩ := decodeL_inv hU
    rw [hv] at hv'; cases hv'
    exact ⟨ha, hb⟩
  · obtain ⟨a', hv', -⟩ := decodeL_inv hU; rw [hv] at hv'; cases hv'

omit [XHost] in
theorem r1_ofNat32_ne {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : a ≠ b) :
    BitVec.ofNat 32 a ≠ BitVec.ofNat 32 b := by
  intro e
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat] at this
  omega

omit [XHost] in
theorem r1_pack_ne {a b c d : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32) (hd : d < 2 ^ 32)
    (h : ¬(a = c ∧ b = d)) : pack a b ≠ pack c d := by
  intro e
  have := congrArg BitVec.toNat e
  simp only [pack, BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

omit [XHost] in
theorem r1_msb_false {r : BitVec 64} (h : 0 ≤ r.toInt) : r.msb = false := by
  cases hm : r.msb
  · rfl
  · exact absurd (BitVec.toInt_neg_of_msb_true hm) (by omega)

omit [XHost] in
theorem r1_msb_true {r : BitVec 64} (h : r.toInt < 0) : r.msb = true := by
  cases hm : r.msb
  · exact absurd (BitVec.toInt_nonneg_of_msb_false hm) (by omega)
  · rfl

omit [XHost] in
theorem r1_sub1 {r : BitVec 64} (h : r.toInt.natAbs + 1 < 2 ^ 63) : (r - 1#64).toInt = r.toInt - 1 := by
  rw [BitVec.toInt_sub]
  have e : (1#64).toInt = 1 := by decide
  rw [e]
  apply Int.bmod_eq_of_le <;> omega

omit [XHost] in
theorem r1_add1 {r : BitVec 64} (h : r.toInt.natAbs + 1 < 2 ^ 63) : (r + 1#64).toInt = r.toInt + 1 := by
  rw [BitVec.toInt_add]
  have e : (1#64).toInt = 1 := by decide
  rw [e]
  apply Int.bmod_eq_of_le <;> omega

/-! ## The shapes of the arms -/

/-- The tag-compare facts the pruning reads, for every tag other than the node's. -/
macro "r1tags " h:ident : tactic => `(tactic| (
  (try have := Zeroness.tagNe $h 16); (try have := Zeroness.tagNe $h 17); (try have := Zeroness.tagNe $h 18);
  (try have := Zeroness.tagNe $h 19); (try have := Zeroness.tagNe $h 20)))

/-- The labels `xrun` stops at besides the cuts: the exits `LeqExit` proves. -/
abbrev r1stops : List String :=
  ["lvl_leq_core__true", "lvl_leq_core__false", "lvl_leq_core__none", "lvl_leq_core__out"]

macro "r1kill " h:ident : tactic => `(tactic|
  all_goals (try (exfalso; rename_i hb; first
    | exact absurd (Eq.trans (Eq.symm $h) hb) (by decide)
    | exact absurd (Eq.trans (Eq.symm hb) $h) (by decide))))

/-! ## The regions -/

end ConLecheX86.Prove.Lvl.Leq
