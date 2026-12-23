import ConLecheX86.Prove.F9.UcSpec
import ConLecheX86.Prove.F9.LpFacts

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F9.Lp (andA tag_eq tag1 tag2 tag3 tag4 tag5 tag6 tag7 tag8 tag9 tag10 tag11
  lo_hi_of_pack lp_and_m16_toNat)

namespace ConLecheX86.Prove.F9.Uc

/-! ## 1. The slot address of kind 5 -/

/-- **The slot address of the text** (`((key * HC) >> 44) & -16`, plus the walk area's address `A` with kind 5's
offset in `rbx`) is the area's byte `16 j`, `j = kslot ucKind (slotOf key)`. -/
theorem slot_addr5 (A key : BitVec 64) (_hw : A.toNat + 8 * aWords ≤ 2 ^ 64) :
    ((11400714819323198485#64 * key) >>> 44 &&& 18446744073709551600#64) + (A + 5242880#64) =
      A + BitVec.ofNat 64 (16 * kslot ucKind (slotOf key)) := by
  have hs := slotOf_lt key
  have e1 : ((11400714819323198485#64 * key) >>> 44 &&& 18446744073709551600#64).toNat = 16 * slotOf key := by
    rw [lp_and_m16_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    unfold slotOf WHC
    rw [BitVec.mul_comm, Nat.div_div_eq_div_mul]
  apply BitVec.eq_of_toNat_eq
  have hA := A.isLt
  unfold kslot ucKind at *
  simp only [kSlots, aWords, kWords] at *
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, e1, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem slot_lt5 (key : BitVec 64) : 2 * kslot ucKind (slotOf key) + 1 < aWords := by
  have hs := slotOf_lt key
  unfold kslot ucKind at *
  simp only [kSlots, aWords, kWords] at *
  omega

/-! ## 2. The arms by tag -/

/-- The expression nodes the text sends to `uc_go__compound` (tags 2, 5, 6, 7, 8, 11). -/
def Compound : Node → Prop
  | .e (.fvar ..) | .e (.app ..) | .e (.lam ..) | .e (.forallE ..) | .e (.letE ..) | .e (.proj ..) => True
  | _ => False

/-- The nodes whose FIRST child the text calls at `uc_go__miss` (tags 5, 6, 7, 8). -/
def K1 : Node → Prop
  | .e (.app ..) | .e (.lam ..) | .e (.forallE ..) | .e (.letE ..) => True
  | _ => False

/-- A `let` (tag 8): the text reads a third child at `uc_go__second`. -/
def isLet : Node → Bool
  | .e (.letE ..) => true
  | _ => false

/-- The child the text reads from the LOW half of word `h + 1` (`uc_go__miss`, byte offset 8). -/
def kid1 : Node → Handle
  | .e (.app f _) => f | .e (.lam t _) => t | .e (.forallE t _) => t | .e (.letE t _ _) => t
  | _ => 0

/-- The child the text reads from the HIGH half of word `h + 1` (`uc_go__second`, byte offset 12). -/
def kid2 : Node → Handle
  | .e (.app _ a) => a | .e (.lam _ b) => b | .e (.forallE _ b) => b | .e (.letE _ w _) => w
  | .e (.fvar _ ty) => ty | .e (.proj _ _ e) => e
  | _ => 0

/-- The child the text reads from the LOW half of word `h + 3` (a `let`'s body, byte offset 24). -/
def kid3 : Node → Handle
  | .e (.letE _ _ b) => b | _ => 0

/-- The answer still to come at `uc_go__second`: the second child, and a `let`'s body after it. -/
def rest2 (ans : Handle → Option Bool) : Node → Option Bool
  | .e (.letE _ w b) => andA (ans w) (ans b)
  | v => ans (kid2 v)

theorem andA_false (b : Option Bool) : andA (some false) b = some false := rfl
theorem andA_true (b : Option Bool) : andA (some true) b = b := rfl

theorem andA_some_true (a : Option Bool) : andA a (some true) = a := by
  rcases a with _ | _ | _ <;> rfl

theorem isLet_eq (v : Node) : isLet v = (tagOf v == 8) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> rfl

/-! ## 3. The answer, split the way the text runs it -/

/-- A leaf of the text's `uc_go__one` (tags 1, 3, 9) answers `true`. -/
theorem leaf_one {st : Store} {md : Nat} {ans : Handle → Option Bool} (hspec : UcSpec st md ans) {h : Handle}
    {v : Node} (hv : st.node? h = some v) {k : Nat} (ht : tagOf v = k) (hk : k = 1 ∨ k = 3 ∨ k = 9) :
    ans h = some true := by
  rw [hspec h v hv]
  subst ht
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp_all [tagOf, stepU]

/-- `uc_go__const` (tag 4): the answer is `n != md`. -/
theorem const_ans {st : Store} {md : Nat} {ans : Handle → Option Bool} (hspec : UcSpec st md ans) {h n us : Handle}
    (hv : st.node? h = some (.e (.const n us))) : ans h = some (n != md) := by
  rw [hspec h _ hv]; rfl

/-- `uc_go__strlit` (tag 10): the answer is `litAns` of the literal's word 1. -/
theorem strlit_ans {st : Store} {md : Nat} {ans : Handle → Option Bool} (hspec : UcSpec st md ans) {h s : Handle}
    (hv : st.node? h = some (.e (.strLit s))) : ans h = some (litAns md s) := by
  rw [hspec h _ hv]; rfl

/-- The first child and the rest, as `uc_go__miss` runs a node of `K1`. -/
theorem step_k1 {st : Store} {md : Nat} {ans : Handle → Option Bool} (hspec : UcSpec st md ans) {h : Handle}
    {v : Node} (hv : st.node? h = some v) (hk : K1 v) : ans h = andA (ans (kid1 v)) (rest2 ans v) := by
  rw [hspec h v hv]
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_)
  all_goals first | exact False.elim hk | rfl

/-- An `fvar` (tag 2) goes straight to `uc_go__second`: only its type is walked. -/
theorem step_fvar {st : Store} {md : Nat} {ans : Handle → Option Bool} (hspec : UcSpec st md ans) {h i ty : Handle}
    (hv : st.node? h = some (.e (.fvar i ty))) : ans h = rest2 ans (.e (.fvar i ty)) := by
  rw [hspec h _ hv]; rfl

/-- A `proj` (tag 11) with a structure name that is not the mode walks its subject. -/
theorem step_proj_ne {st : Store} {md : Nat} {ans : Handle → Option Bool} (hspec : UcSpec st md ans)
    {h sn e : Handle} {i : Nat} (hv : st.node? h = some (.e (.proj sn i e))) (hne : sn ≠ md) :
    ans h = rest2 ans (.e (.proj sn i e)) := by
  rw [hspec h _ hv]
  show (if sn = md then some false else ans e) = ans e
  exact ite_eq_right (fun hc => absurd hc hne)

/-- A `proj` whose structure name IS the mode answers `false` at once. -/
theorem step_proj_eq {st : Store} {md : Nat} {ans : Handle → Option Bool} (hspec : UcSpec st md ans)
    {h sn e : Handle} {i : Nat} (hv : st.node? h = some (.e (.proj sn i e))) (heq : sn = md) :
    ans h = some false := by
  rw [hspec h _ hv]
  show (if sn = md then some false else ans e) = some false
  simp only [heq, reduceIte]

/-- **`rest2` the way `uc_go__second` runs it**: the second child, then a `let`'s body. -/
theorem rest2_eq (ans : Handle → Option Bool) (v : Node) :
    rest2 ans v = andA (ans (kid2 v)) (if isLet v then ans (kid3 v) else some true) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_)
  all_goals first | rfl | exact (andA_some_true _).symm

/-- `rest2` after the second child answered `false`. -/
theorem rest2_false {ans : Handle → Option Bool} {v : Node} (h2 : ans (kid2 v) = some false) :
    rest2 ans v = some false := by
  rw [rest2_eq, h2, andA_false]

end ConLecheX86.Prove.F9.Uc
