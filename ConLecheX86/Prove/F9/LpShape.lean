import ConLecheX86.Prove.F9.LpCuts
import ConLecheX86.Prove.F9.LpFacts
import ConLecheX86.Prove.F9.LpModel
import ConLecheX86.Prove.F10.B3Read

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk

namespace ConLecheX86.Prove.F9.Lp

/-- The nodes whose first child the text calls at `lp_go__miss` (tags 3, 5, 6, 7, 8, 17, 18, 19). -/
def K1 : Node → Prop
  | .e (.app ..) | .e (.lam ..) | .e (.forallE ..) | .e (.letE ..) | .e (.sort _) | .l (.succ _) | .l (.max ..)
  | .l (.imax ..) => True
  | _ => False

/-- The nodes whose second child the text calls at `lp_go__second` (tags 2, 4, 5, 6, 7, 8, 11, 18, 19). -/
def K2 : Node → Prop
  | .e (.app ..) | .e (.lam ..) | .e (.forallE ..) | .e (.letE ..) | .e (.const ..) | .e (.fvar ..) | .e (.proj ..)
  | .l (.max ..) | .l (.imax ..) => True
  | _ => False

/-- The nodes with one child, which the text marks after the first child (`sort`, `succ`: tags 3, 17). -/
def isOne : Node → Bool
  | .e (.sort _) | .l (.succ _) => true
  | _ => false

/-- A `let` (tag 8): the text reads a third child. -/
def isLet : Node → Bool
  | .e (.letE ..) => true
  | _ => false

theorem andA_true (b : Option Bool) : andA (some true) b = b := rfl

/-- `and then true` is the first answer. -/
theorem andA_some_true (a : Option Bool) : andA a (some true) = a := by
  rcases a with _ | _ | _ <;> rfl

/-! ## Helpers: the field halves are below `2 ^ 32` (no unfolding of another module's definitions) -/

/-! ## The arms by tag -/

theorem isOne_eq (v : Node) : isOne v = (tagOf v == 3 || tagOf v == 17) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> rfl

theorem isLet_eq (v : Node) : isLet v = (tagOf v == 8) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> rfl

/-! ## The children the text reads -/

theorem kid1_kind {st : Store} (hwf : st.WF) {h : Handle} {v : Node} (hv : st.node? h = some v) (hk : K1 v) :
    ∃ w, st.node? (kid1 v) = some w ∧ LpKind w := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_)
  all_goals first | exact False.elim hk | exact kids_kind hwf hv _ (List.Mem.head _)

theorem kid2_kind {st : Store} (hwf : st.WF) {h : Handle} {v : Node} (hv : st.node? h = some v) (hk : K2 v) :
    ∃ w, st.node? (kid2 v) = some w ∧ LpKind w := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_)
  all_goals first
    | exact False.elim hk
    | exact kids_kind hwf hv _ (List.Mem.head _)
    | exact kids_kind hwf hv _ (List.Mem.tail _ (List.Mem.head _))

theorem kid3_kind {st : Store} (hwf : st.WF) {h : Handle} {v : Node} (hv : st.node? h = some v)
    (hk : isLet v = true) : ∃ w, st.node? (kid3 v) = some w ∧ LpKind w := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_)
  all_goals first
    | exact Bool.noConfusion hk
    | exact kids_kind hwf hv _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

/-! ## The answer, split the way the text runs -/

theorem step_k1 {st : Store} {P : List Handle} {ans : Handle → Option Bool} (hspec : LpSpec st P ans) {h : Handle}
    {v : Node} (hv : st.node? h = some v) (hlp : st.hasLP h = true) (hk : K1 v) :
    ans h = andA (ans (kid1 v)) (if isOne v then some true else rest2 ans v) := by
  have hkd : LpKind v := by
    rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;>
      first | exact True.intro | exact False.elim hk
  rw [hspec h v hv hkd, hlp]
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_)
  all_goals first | exact False.elim hk | rfl | exact (andA_some_true _).symm

theorem step_k2 {st : Store} {P : List Handle} {ans : Handle → Option Bool} (hspec : LpSpec st P ans) {h : Handle}
    {v : Node} (hv : st.node? h = some v) (hlp : st.hasLP h = true)
    (ht : tagOf v = 4 ∨ tagOf v = 2 ∨ tagOf v = 11) : ans h = rest2 ans v := by
  rcases ht with ht | ht | ht
  · obtain ⟨_, _, rfl⟩ := tag4 ht
    rw [hspec h _ hv True.intro, hlp]
    rfl
  · obtain ⟨_, _, rfl⟩ := tag2 ht
    rw [hspec h _ hv True.intro, hlp]
    rfl
  · obtain ⟨_, _, _, rfl⟩ := tag11 ht
    rw [hspec h _ hv True.intro, hlp]
    rfl

theorem rest2_eq (ans : Handle → Option Bool) (v : Node) :
    rest2 ans v = andA (ans (kid2 v)) (if isLet v then ans (kid3 v) else some true) := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_)
  all_goals first | rfl | exact (andA_some_true _).symm

/-! ## Level lists -/

theorem ls_step {st : Store} {P : List Handle} {ans : Handle → Option Bool} (hspec : LpSpec st P ans) {h : Handle}
    {us : List Handle} (hv : st.node? h = some (.ls us)) (hlp : st.hasLP h = true) : ans h = allA ans us := by
  rw [hspec h _ hv True.intro, hlp]
  rfl

/-! ## The area after a callee -/

end ConLecheX86.Prove.F9.Lp
