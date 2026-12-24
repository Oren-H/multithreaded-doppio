import ConLecheX86.Prove.F0.LayoutSpec
import X86WP.Loop.Cuts
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Layout
open ConLecheX86.Prove.F0.Layout (cellsAt nb)

namespace ConLecheX86.F2.Flush.Tiers

namespace R0CAP16

/-- `S_SMALL`: 1 iff `entry_layout` laid out the small map, 0 = the full map. -/
def S_SMALL : Nat := 2184

/-- `S_ARENA_END`: `A`, the arena's words in the chosen map; the arena is handles
`[0, A)`. -/
def S_ARENA_END : Nat := 2192

def C_PROMO_Z : Nat := 67108864

def C_PROMO_Z2 : Nat := 268435456

def C_SCR_USE2 : Nat := 4194304

/-- `C_SCR_MARK_CAP`: the most scratch words before a flush mark (2^40; never the bound in
a real map, a test aid for a layout variant that makes every input flush). -/
def C_SCR_MARK_CAP : Nat := 1099511627776

/-- `S_ARENA_LIMIT_APP`: the arena limit less `NW_APP` = 3, the word the app makers compare the
arena top with. -/
def S_ARENA_LIMIT_APP : Nat := 88

end R0CAP16

/-! ## 2. The two values the step computes -/

/-- Which of the two folds this is: `on` for the fold once more, whose routine is `cap_tiers_2`. A larger promotion zone and an earlier flush are all that it changes. -/
class SecondRun where
  on : Bool

/-- The first run: the value at which the junction between the two calls is stated; the junction does not read it. -/
def firstRun : SecondRun := ⟨false⟩

variable [SecondRun]

def tiersLab : String := cond SecondRun.on "cap_tiers_2" "cap_tiers"

def zoneU : Nat := if SecondRun.on then R0CAP16.C_PROMO_Z2 else R0CAP16.C_PROMO_Z

def capU : Nat := if SecondRun.on then R0CAP16.C_SCR_USE2 else R0CAP16.C_SCR_MARK_CAP

/-- The first handle of the scratch tier: the arena top at the call plus the promotion zone
(`leaq 67108864(%rax), %rcx`, `leaq 268435456(%rax), %rcx` in the second run). -/
def scrBase (P : Nat) : Nat := P + zoneU

/-- The flush mark: three quarters of the scratch tier `[scrBase P, A)`, capped by `capU`
(`subq`/`shrq $2`/`subq`, then `cmpq`/`cmovaq`, then `addq %rcx, %r8`). -/
def scrMark (P A : Nat) : Nat :=
  scrBase P + min ((A - scrBase P) - (A - scrBase P) / 4) capU

/-- All that the callers ask of the zone. -/
theorem zoneU_ge : R0CAP16.C_PROMO_Z ≤ zoneU := by unfold zoneU; split <;> decide

theorem zoneU_le : zoneU ≤ R0CAP16.C_PROMO_Z2 := by unfold zoneU; split <;> decide

theorem capU_le : capU ≤ R0CAP16.C_SCR_MARK_CAP := by unfold capU; split <;> decide

/-! ## 3. The contract -/

/-- The ghost values of the call: the small-map flag, the arena top `P` and the arena's words `A` as the three
words it reads hold them, and the old values of the five other words it may write. -/
structure Args where
  /-- `[S + S_SMALL]` at the call. -/
  small : Nat
  /-- `[S + S_ARENA_TOP]` at the call: the first handle above everything the parse, the prelude and `bi_init`
  made. -/
  P : Nat
  /-- `[S + S_ARENA_END]`: the arena's words in the chosen map. -/
  A : Nat
  /-- The old values of the six words besides the arena top. -/
  old : Nat → BitVec 64

/-- The two words it reads and does not write. -/
def reads (S : BitVec 64) (x : Args) : SepProp :=
  ((S + BitVec.ofNat 64 R0CAP16.S_SMALL) ↦₆₄ nb x.small) ∗ ((S + BitVec.ofNat 64 R0CAP16.S_ARENA_END) ↦₆₄ nb x.A)

/-- The seven words it may write, with their values at the call. -/
def inWords (x : Args) : List (Nat × BitVec 64) :=
  [(S_ARENA_TOP, nb x.P), (S_ARENA_LIMIT, x.old S_ARENA_LIMIT),
    (R0CAP16.S_ARENA_LIMIT_APP, x.old R0CAP16.S_ARENA_LIMIT_APP), (S_PROMO_TOP, x.old S_PROMO_TOP),
    (S_PROMO_LIMIT, x.old S_PROMO_LIMIT), (S_SCR_BASE, x.old S_SCR_BASE), (S_SCR_MARK, x.old S_SCR_MARK)]

/-- The same seven words at a return: unchanged in the full map, the new tiering in the small map. (The third
case, `A < scrBase P` in the small map, does not return: it is the contract's end.) -/
def outWords (x : Args) : List (Nat × BitVec 64) :=
  if x.small = 0 then inWords x
  else
    [(S_ARENA_TOP, nb (scrBase x.P)), (S_ARENA_LIMIT, nb x.A), (R0CAP16.S_ARENA_LIMIT_APP, nb (x.A - 3)),
      (S_PROMO_TOP, nb x.P),
      (S_PROMO_LIMIT, nb (scrBase x.P)), (S_SCR_BASE, nb (scrBase x.P)),
      (S_SCR_MARK, nb (scrMark x.P x.A))]

/-! ## 4. What the caller reads off the contract -/

/-- In the full map the step is the identity on the six words, and it always returns: `cl_check` needs no case
split on its side. -/
theorem outWords_full (x : Args) (h : x.small = 0) : outWords x = inWords x := by
  simp [outWords, h]

omit [SecondRun] in
/-- Every word of this contract is below 2^64: the arena's words are at most `C_ARENA_WORDS` = 2^32. -/
theorem lt_bound {a : Nat} (h : a ≤ C_ARENA_WORDS) : a < 2 ^ 64 := by
  simp only [C_ARENA_WORDS] at h; omega

omit [SecondRun] in
/-- `cmpq $0, 2184(%r14)` / `je`: the full-map test. -/
theorem nb_eq_zero_iff {a : Nat} (h : a < 2 ^ 64) : nb a = 0#64 ↔ a = 0 := by
  constructor
  · intro he
    have ht : (nb a).toNat = (0#64 : BitVec 64).toNat := by rw [he]
    simp only [nb, BitVec.toNat_ofNat] at ht
    omega
  · rintro rfl; rfl

omit [SecondRun] in
/-- `leaq 67108864(%rax), %rcx` and `addq %rcx, %r8`. -/
theorem nb_add {a b : Nat} (_h : a + b < 2 ^ 64) : nb a + nb b = nb (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [SecondRun] in
/-- `subq %rcx, %r8` (the scratch tier's width) and `subq %r9, %r8` (three quarters of it). -/
theorem nb_sub {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) : nb a - nb b = nb (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [SecondRun] in
/-- `shrq $2, %r9`. -/
theorem nb_shr2 {a : Nat} (h : a < 2 ^ 64) : nb a >>> 2 = nb (a / 4) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

omit [SecondRun] in
/-- The unsigned compare behind `ja cl_exhausted` and behind `cmovaq`. -/
theorem nb_ult {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (nb a).ult (nb b) = decide (a < b) := by
  simp only [BitVec.ult_eq_decide, nb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- The scratch base is below 2^64 whenever the zone fits. -/
theorem scrBase_lt_bound {P A : Nat} (hPA : scrBase P ≤ A) (hA : A ≤ C_ARENA_WORDS) :
    scrBase P < 2 ^ 64 :=
  lt_bound (Nat.le_trans hPA hA)

section Region

variable [XHost]

omit [SecondRun] [XHost] in
/-- The nine cells of `pre`, with the offsets as the text writes them (the shape the stepper needs). -/
theorem pre_num (S : BitVec 64) (x : Args) :
    reads S x ∗ cellsAt S (inWords x) =
      (((S + 2184#64) ↦₆₄ nb x.small) ∗ ((S + 2192#64) ↦₆₄ nb x.A)) ∗
        ((S + 72#64) ↦₆₄ nb x.P) ∗ ((S + 80#64) ↦₆₄ x.old S_ARENA_LIMIT) ∗
          ((S + 88#64) ↦₆₄ x.old R0CAP16.S_ARENA_LIMIT_APP) ∗
          ((S + 2104#64) ↦₆₄ x.old S_PROMO_TOP) ∗ ((S + 2112#64) ↦₆₄ x.old S_PROMO_LIMIT) ∗
            ((S + 2048#64) ↦₆₄ x.old S_SCR_BASE) ∗ ((S + 2056#64) ↦₆₄ x.old S_SCR_MARK) ∗ emp := rfl

end Region

section Proof

variable [XHost]

/-- The shared tail: the `jz` of the full map and the fall-through of the retiering path both end here. -/
def b1 : Program := ⸨prog|
cap_tiers__ret:
    retq⸩

omit [SecondRun] [XHost] in
/-- The `cmpq $0` / `jz` test, fallen through: the flag word is not zero. -/
theorem small_ne_zero {a : Nat} (h : (nb a == 0#64) = false) : a ≠ 0 := by
  intro h0; subst h0; simp at h

omit [XHost] in
/-- The base as the code makes it. -/
theorem base_bv {P : Nat} (hP : P ≤ C_ARENA_WORDS) : nb P + nb zoneU = nb (scrBase P) := by
  apply nb_add
  have := zoneU_le
  simp only [R0CAP16.C_PROMO_Z2, C_ARENA_WORDS] at *; omega

omit [XHost] in
theorem scrBase_lt {P : Nat} (hP : P ≤ C_ARENA_WORDS) : scrBase P < 2 ^ 64 := by
  have := zoneU_le
  simp only [scrBase, R0CAP16.C_PROMO_Z2, C_ARENA_WORDS] at *; omega

omit [XHost] in
/-- The `cmpq %rdx, %rcx` / `ja cl_exhausted` test, taken: the zone does not fit. -/
theorem ja_cond {P A : Nat} (hPA : P ≤ A) (hA : A ≤ C_ARENA_WORDS)
    (h : (nb A).ult (nb (scrBase P)) = true) : A < scrBase P := by
  rw [nb_ult (lt_bound hA) (scrBase_lt (Nat.le_trans hPA hA))] at h
  exact of_decide_eq_true h

omit [XHost] in
/-- The `ja` test, fallen through: the zone fits. -/
theorem ja_cond' {P A : Nat} (hPA : P ≤ A) (hA : A ≤ C_ARENA_WORDS)
    (h : (nb A).ult (nb (scrBase P)) = false) : scrBase P ≤ A := by
  rw [nb_ult (lt_bound hA) (scrBase_lt (Nat.le_trans hPA hA))] at h
  exact Nat.le_of_not_lt (of_decide_eq_false h)

omit [XHost] in
/-- **The mark the text computes is `scrMark`**: `subq`/`shrq $2`/`subq`, the cap by `cmpq`/`cmovaq`, then
`addq %rcx, %r8`, all in the machine's own words as the stepper leaves them. -/
theorem mark_bv {P A : Nat} (hPA : scrBase P ≤ A) (hA : A ≤ C_ARENA_WORDS) :
    nb (scrBase P) +
        (if (nb capU).ult (nb A - nb (scrBase P) - (nb A - nb (scrBase P)) >>> 2) = true
          then nb capU
          else nb A - nb (scrBase P) - (nb A - nb (scrBase P)) >>> 2)
      = nb (scrMark P A) := by
  have hA64 : A < 2 ^ 64 := lt_bound hA
  have hbb : scrBase P < 2 ^ 64 := scrBase_lt_bound hPA hA
  have hcap : capU ≤ 1099511627776 := capU_le
  rw [nb_sub hPA hA64, nb_shr2 (by omega), nb_sub (by omega) (by omega), nb_ult (by omega) (by omega)]
  simp only [scrMark]
  split
  · next hc =>
    have h : capU < A - scrBase P - (A - scrBase P) / 4 := by simpa using hc
    rw [nb_add (by simp only [C_ARENA_WORDS] at *; omega)]
    congr 1
    omega
  · next hc =>
    have h : ¬ capU < A - scrBase P - (A - scrBase P) / 4 := by simpa using hc
    rw [nb_add (by omega)]
    congr 1
    omega

end Proof

end ConLecheX86.F2.Flush.Tiers
