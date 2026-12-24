import ConLecheX86.F2.Prove.F11.Iota.RecOfSeg
import ConLecheX86.F2.Prove.F11.G2.AbsSorts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.Iota.RecOfBase
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Prove.F11.Iota.RecBytes
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

open X86WP X86WP.Heap X86WP.Heap.SepProp
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.G2.AbsSorts (memRegion_join ibList_memRegion)

/-- **A W_IB list and its pad are the bytes they cover.** `ib_strip_pis` hands back `vs` at `p` and the pad up
to the next word; together they are `round8 (4 * |vs|)` bytes from `p`. -/
theorem list_bytes (p : BitVec 64) (vs : List (BitVec 32)) (h : round8 (4 * vs.length) ≤ 2 ^ 64) :
    IbList p vs ∗ memRegion (p + BitVec.ofNat 64 (4 * vs.length))
        (round8 (4 * vs.length) - 4 * vs.length) ⊢
      memRegion p (round8 (4 * vs.length)) := by
  have hge : 4 * vs.length ≤ round8 (4 * vs.length) := by unfold round8; lia
  refine SepProp.entails_trans (sepConj_mono_left (ibList_memRegion p vs (by lia))) ?_
  rw [memRegion_join p (4 * vs.length) (round8 (4 * vs.length) - 4 * vs.length)
      (p + BitVec.ofNat 64 (4 * vs.length)) rfl (by lia),
    show 4 * vs.length + (round8 (4 * vs.length) - 4 * vs.length) = round8 (4 * vs.length) from by lia]
  exact SepProp.entails_refl _

/-- **The pure of the fourth factor is the whole assertion's.** The shape of an F11 caller's assertion right
after a callee's return, with the callee's group fourth. -/
theorem float4 {φ : Prop} {A B G X Y : SepProp} :
    A ∗ B ∗ G ∗ (⌜φ⌝ ∗ X) ∗ Y ⊢ ⌜φ⌝ ∗ (A ∗ B ∗ G ∗ X ∗ Y) := by
  rw [sepConj_assoc, sepConj_pure_left_comm, sepConj_pure_left_comm, sepConj_pure_left_comm]
  exact SepProp.entails_refl _

theorem float5 {φ : Prop} {A B C D X Y : SepProp} :
    A ∗ B ∗ C ∗ D ∗ (⌜φ⌝ ∗ X) ∗ Y ⊢ ⌜φ⌝ ∗ (A ∗ B ∗ C ∗ D ∗ X ∗ Y) := by
  rw [sepConj_assoc, sepConj_pure_left_comm, sepConj_pure_left_comm, sepConj_pure_left_comm,
    sepConj_pure_left_comm]
  exact SepProp.entails_refl _

/-- `float5`'s neighbour, for the same pure one place further down (an extra word between). -/
theorem float6 {φ : Prop} {A B C D E X Y : SepProp} :
    A ∗ B ∗ C ∗ D ∗ E ∗ (⌜φ⌝ ∗ X) ∗ Y ⊢ ⌜φ⌝ ∗ (A ∗ B ∗ C ∗ D ∗ E ∗ X ∗ Y) := by
  rw [sepConj_assoc, sepConj_pure_left_comm, sepConj_pure_left_comm, sepConj_pure_left_comm,
    sepConj_pure_left_comm, sepConj_pure_left_comm]
  exact SepProp.entails_refl _

/-- A pure fact at the head is dropped. -/
theorem pure_drop {φ : Prop} {Q : SepProp} : ⌜φ⌝ ∗ Q ⊢ Q :=
  pure_elim fun _ => SepProp.entails_refl _

/-- **Two pure facts inside the chain are dropped**: the shape a record area has after two callees that each
returned `out` facts with their own group (`A` the first word, `X` the first callee's cells, `B` the second
word, `C` the rest of the area). -/
theorem drop2 {φ ψ : Prop} {A X B C : SepProp} :
    A ∗ (⌜φ⌝ ∗ X) ∗ B ∗ ⌜ψ⌝ ∗ C ⊢ A ∗ X ∗ B ∗ C :=
  sepConj_mono_right
    (SepProp.entails_trans (sepConj_mono_left pure_drop)
      (sepConj_mono_right (sepConj_mono_right pure_drop)))

theorem drop3 {φ ψ χ : Prop} {A1 A2 A3 A4 A5 X6 A7 X8 A9 X10 Z : SepProp} :
    A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ (⌜φ⌝ ∗ X6) ∗ A7 ∗ (⌜ψ⌝ ∗ X8) ∗ A9 ∗ (⌜χ⌝ ∗ X10) ∗ Z ⊢
      A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ X6 ∗ A7 ∗ X8 ∗ A9 ∗ X10 ∗ Z := by
  refine sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right ?_))))
  refine SepProp.entails_trans (sepConj_mono_left pure_drop) ?_
  refine sepConj_mono_right (sepConj_mono_right ?_)
  refine SepProp.entails_trans (sepConj_mono_left pure_drop) ?_
  refine sepConj_mono_right (sepConj_mono_right ?_)
  exact sepConj_mono_left pure_drop

theorem off8 (x : BitVec 64) : x - 72#64 + 8#64 = x - 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem off16 (x : BitVec 64) : x - 72#64 + 16#64 = x - 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem off24 (x : BitVec 64) : x - 72#64 + 24#64 = x - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem off32 (x : BitVec 64) : x - 72#64 + 32#64 = x - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem off40 (x : BitVec 64) : x - 72#64 + 40#64 = x - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem off48 (x : BitVec 64) : x - 72#64 + 48#64 = x - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem off56 (x : BitVec 64) : x - 72#64 + 56#64 = x - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem off64 (x : BitVec 64) : x - 72#64 + 64#64 = x - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem off72 (x : BitVec 64) : x - 72#64 + 72#64 = x := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- **The borrow side**: the index is the larger, `rax` was zeroed, and the model's `Nat` subtraction
saturates to the same `0`. `w` is the arena's payload word and `hw` ties it to the index. -/
theorem mot_rax_zero {rP nI kb : Nat} {w : BitVec 64}
    (hrP : rP < 2 ^ 32) (hnI : nI < 2 ^ 32) (hkb : kb < 2 ^ 16) (hw : w.toNat = kb)
    (hlt : BitVec.ult (BitVec.setWidth 64 (BitVec.ofNat 32 rP) + BitVec.ofNat 64 nI) w = true) :
    (0#64 : BitVec 64).toNat = rP + nI - kb := by
  rw [BitVec.ult_eq_decide, decide_eq_true_eq] at hlt
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem mot_rax_sub {rP nI kb : Nat} {w : BitVec 64}
    (hrP : rP < 2 ^ 32) (hnI : nI < 2 ^ 32) (hkb : kb < 2 ^ 16) (hw : w.toNat = kb)
    (hge : BitVec.ult (BitVec.setWidth 64 (BitVec.ofNat 32 rP) + BitVec.ofNat 64 nI) w = false) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 rP) + BitVec.ofNat 64 nI - w).toNat = rP + nI - kb := by
  rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, Nat.not_lt] at hge
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem bvar_of_byte_one {n : Nat} {w : BitVec n} {e : ConLecheX86.Model.NodeE}
    (htag : BitVec.setWidth 32 (BitVec.setWidth 8 w)
      = BitVec.ofNat 32 (ConLecheX86.Prove.Store.tagOf (.e e)))
    (hz : BitVec.setWidth 8 w = 1#8) : ∃ k, e = ConLecheX86.Model.NodeE.bvar k := by
  rw [hz] at htag
  cases e with
  | bvar k => exact ⟨k, rfl⟩
  | _ => exact absurd htag (by simp only [ConLecheX86.Prove.Store.tagOf]; decide)

theorem not_bvar_of_tag_ne_one {e : ConLecheX86.Model.NodeE}
    (h : ConLecheX86.Prove.Store.tagOf (.e e) ≠ 1) (k : Nat) :
    e ≠ ConLecheX86.Model.NodeE.bvar k := by
  rintro rfl
  exact h rfl

end ConLecheX86.F2.Prove.F11.Iota.RecBytes
