import ConLecheX86.FlushCone.Cap16.RecRegionMem
import ConLecheX86.FlushCone.Cap16.PromoteArea
import ConLecheX86Text.Checker3C16
import ConLecheX86.Prove.F11.Tac
import ConLecheX86.FlushCone.Cap16.PartCode648
import ConLecheX86.FlushCone.Cap16.PromoteRecFireMain

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom EnvRep EnvAcc CRecOK crecSize kindOf KindAt u32At)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.Prove.Cap16.RecRegion118

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top ConLecheX86.Prove.Cap16.EnvFrame
open ConLecheX86.Prove.Cap16.RecInv ConLecheX86.Prove.Cap16.RecMem
open ConLecheX86.Prove.Cap16.TopValue (Spat rsp40 rsp48 wpS_body sat_close_body)

variable [XHost]

/-! ## Small facts -/

/-- A weaker memory before a run. -/
theorem wpS_ent' {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (Satisfies P')) : wpS p Q E s (Satisfies P) :=
  fun m hm => h m (Satisfies.mono he hm)

/-- The pure part and the five witnesses of `cap_promote_rules`' post, opened. -/
theorem sat_open5 {α β γ δ ε : Type} {A B F : SepProp} {φ : α → β → γ → δ → ε → Prop}
    {C : α → β → γ → δ → ε → SepProp} {m : DataMem}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ∃∗ e, ⌜φ a b c d e⌝ ∗ C a b c d e) ∗ F)) :
    ∃ a b c d e, φ a b c d e ∧ m ⊨ A ∗ B ∗ (C a b c d e ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  obtain ⟨h1, h2, hd, hu, ha, hrest⟩ := hh
  obtain ⟨h3, h4, hd2, hu2, hb, hrest2⟩ := hrest
  obtain ⟨h5, h6, hd3, hu3, hex, hf⟩ := hrest2
  obtain ⟨a, b, c, d, e, hpc⟩ := hex
  have hpc' : (⌜φ a b c d e⌝ ∗ C a b c d e).holds h5 := hpc
  rw [pure_sepConj] at hpc'
  exact ⟨a, b, c, d, e, hpc'.1, h, ⟨h1, h2, hd, hu, ha, h3, h4, hd2, hu2, hb, h5, h6, hd3, hu3, hpc'.2, hf⟩, hk⟩

theorem wpS_open5 {α β γ δ ε : Type} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {A B F : SepProp} {φ : α → β → γ → δ → ε → Prop}
    {C : α → β → γ → δ → ε → SepProp}
    (h : ∀ a b c d e, φ a b c d e → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c d e ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ∃∗ e, ⌜φ a b c d e⌝ ∗ C a b c d e) ∗ F))) :=
  fun m hm => let ⟨a, b, c, d, e, hφ, hm'⟩ := sat_open5 hm; h a b c d e hφ m hm'

/-- The level and pin counts the fire record by position can have: each is a `take` by a `u32` (or, for a
kind the text does not walk, the count cell's value and none). -/
theorem fireFrom_lens : ∀ l : List (BitVec 32),
    (fireFrom l).1.lev.length < 2 ^ 32 ∧ (fireFrom l).1.pins.length < 2 ^ 32
  | a :: b :: r => by
    have h1 := b.isLt
    by_cases k1 : a.toNat % 256 = 1
    · rw [fireFrom_one r k1]
      simp only [fireFromOne, List.length_take]
      have h2 := (r.getD (b.toNat + padLen b.toNat) 0).isLt
      omega
    · by_cases k2 : a.toNat % 256 = 2
      · rw [fireFrom_two r k2]
        simp only [fireFromTwo, List.length_take, List.length_nil]
        omega
      · rw [fireFrom_other r k1 k2]
        simp only [List.length_replicate, List.length_nil]
        omega
  | [] => by simp [fireFrom]
  | [_] => by simp [fireFrom]

theorem span_le_run (f : Fire) (pad : List (BitVec 32)) (hp : pad.length = padK f) :
    f.span ≤ 4 * (fireU32 f pad).length := by
  rw [length_fireU32]
  by_cases h1 : f.kind.toNat % 256 = 1
  · rw [Fire.span_one h1, if_pos h1]
    rw [padK_lev12 (Or.inl h1)] at hp
    simp only [Fire.pinOff]
    unfold padLen at hp
    omega
  · by_cases h2 : f.kind.toNat % 256 = 2
    · rw [Fire.span_two h2, if_neg h1, if_pos h2]
      omega
    · rw [Fire.span_other h1 h2, if_neg h1, if_neg h2]
      omega

omit [XHost] in
theorem toNat_zext (v : BitVec 32) : (v.setWidth 64).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))

omit [XHost] in
theorem fld32_lt (w : BitVec 64) (lo : Nat) : ConLecheX86.Prove.Store.fld w lo 32 < 2 ^ 32 := by
  unfold ConLecheX86.Prove.Store.fld; exact Nat.mod_lt _ (by decide)

omit [XHost] in
theorem rdx_end (rbp rbx eb : BitVec 64) (i n : Nat) (hbp : rbp.toNat = n) (hn : n < 2 ^ 32)
    (hbx : rbx = eb + BitVec.ofNat 64 (8 * i)) :
    rbx + (rbp.setWidth 32).setWidth 64 <<< 3 = eb + BitVec.ofNat 64 (8 * (i + n)) := by
  subst hbx
  apply BitVec.eq_of_toNat_eq
  have he := eb.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, hbp]
  omega

theorem size_kind_out (ws : List (BitVec 64)) (o j : Nat) (vs : List (BitVec 32))
    (hj : j + vs.length ≤ 2 * ws.length) (ho : 2 * o + 1 < j) :
    crecSize (setHalves ws j vs) o = crecSize ws o ∧ kindOf (setHalves ws j vs) o = kindOf ws o := by
  have e := getD_setHalves_out ws j vs hj o (Or.inl ho)
  unfold crecSize kindOf
  rw [e]
  exact ⟨rfl, rfl⟩

/-! ## The region -/

end ConLecheX86.Prove.Cap16.RecRegion118
