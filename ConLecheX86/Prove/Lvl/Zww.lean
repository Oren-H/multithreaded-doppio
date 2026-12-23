import AsmRead
import ConLecheX86.Prove.Lvl.Zeroness
import ConLecheX86.M1.LinkHC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Prove.Lvl.Zeroness (lnode split8 split24 any_of tagX tagNe hi_half lo_half zo_zero zo_succ zo_param
  zo_max zo_imax inter_nv inter_iz_nv inter_iz_iz)

namespace ConLecheX86.Prove.Lvl.Zww

/-! ## The code (the reader's reading of the pinned text, by `rfl`) -/

/-! ## The model's datum, on the walk -/

/-- `lvl_zww_has`'s answer: the name `n` among the names of `zeronessOf l` (`false` for `never`). -/
def hasZ (n : Name) (l : Level) : Bool :=
  match Level.zeronessOf l with
  | .never => false
  | .ifAllZero qs => qs.contains n

/-- `lvl_zww_all`'s answer: `zeronessOf l` is `ifAllZero qs` with every name of `qs` in `ps`. -/
def allZ (ps : List Name) (l : Level) : Bool :=
  match Level.zeronessOf l with
  | .never => false
  | .ifAllZero qs => qs.all ps.contains

theorem nn_max {a b : Level} (h : Level.zeronessOf (.max a b) ≠ .never) :
    Level.zeronessOf a ≠ .never ∧ Level.zeronessOf b ≠ .never := by
  rw [zo_max] at h
  rcases ha : Level.zeronessOf a with _ | qa <;> rcases hb : Level.zeronessOf b with _ | qb <;>
    rw [ha, hb] at h <;> simp_all [inter_nv, inter_iz_nv, inter_iz_iz]

theorem nn_succ (l : Level) : Level.zeronessOf (.succ l) = .never := rfl

theorem hasZ_zero (n : Name) : hasZ n .zero = false := rfl

theorem hasZ_imax (n : Name) (a b : Level) : hasZ n (.imax a b) = hasZ n b := rfl

theorem hasZ_param (n m : Name) : hasZ n (.param m) = decide (m = n) := by
  simp only [hasZ, zo_param, List.contains_cons, List.contains_nil, Bool.or_false]
  by_cases h : m = n
  · subst h; simp
  · simp [h, Ne.symm h]

theorem hasZ_max (n : Name) {a b : Level} (h : Level.zeronessOf (.max a b) ≠ .never) :
    hasZ n (.max a b) = (hasZ n a || hasZ n b) := by
  have ⟨ha, hb⟩ := nn_max h
  simp only [hasZ, zo_max]
  rcases ea : Level.zeronessOf a with _ | qa
  · exact absurd ea ha
  rcases eb : Level.zeronessOf b with _ | qb
  · exact absurd eb hb
  simp [inter_iz_iz, List.contains_append]

theorem allZ_zero (ps : List Name) : allZ ps .zero = true := rfl

theorem allZ_succ (ps : List Name) (l : Level) : allZ ps (.succ l) = false := rfl

theorem allZ_imax (ps : List Name) (a b : Level) : allZ ps (.imax a b) = allZ ps b := rfl

theorem allZ_param (ps : List Name) (m : Name) : allZ ps (.param m) = ps.contains m := by
  simp [allZ, zo_param]

theorem allZ_max (ps : List Name) (a b : Level) : allZ ps (.max a b) = (allZ ps a && allZ ps b) := by
  simp only [allZ, zo_max]
  rcases ea : Level.zeronessOf a with _ | qa <;> rcases eb : Level.zeronessOf b with _ | qb <;>
    simp [inter_nv, inter_iz_nv, inter_iz_iz, List.all_append]

/-- `has`'s answer on the second argument's level (the parameter node `param n`). -/
def hasW (m l : Level) : Bool :=
  match m with
  | .param n => hasZ n l
  | _ => false

/-- `all`'s answer on the second argument's level `m` (`zeronessOf m = ifAllZero ps`). -/
def allW (m l : Level) : Bool :=
  match Level.zeronessOf m with
  | .ifAllZero ps => allZ ps l
  | .never => false

/-- The model's answer, by the two functions: `zeroWhereZero s u` is `true` on `never`, else `allW s u`. -/
theorem zeroWhereZero_eq (s u : Level) :
    Level.zeroWhereZero s u = (Level.zeronessOf s == .never || allW s u) := by
  show (match Level.zeronessOf s, Level.zeronessOf u with
    | .never, _ => true | .ifAllZero _, .never => false | .ifAllZero ps, .ifAllZero qs => qs.all ps.contains) = _
  unfold allW allZ
  rcases Level.zeronessOf s with _ | ps <;> rcases Level.zeronessOf u with _ | qs <;> rfl

/-- A handle that decodes is a node. -/
theorem view_of_decodeL {st : Store} {h : Nat} {l : Level} (hd : st.decodeL h = some l) :
    ∃ v, st.viewL? h = some v := by
  rcases l with _ | l1 | ⟨l1, l2⟩ | ⟨l1, l2⟩ | q
  · exact ⟨_, decodeL_inv hd⟩
  · obtain ⟨a, hv, -⟩ := decodeL_inv hd; exact ⟨_, hv⟩
  · obtain ⟨a, b, hv, -⟩ := decodeL_inv hd; exact ⟨_, hv⟩
  · obtain ⟨a, b, hv, -⟩ := decodeL_inv hd; exact ⟨_, hv⟩
  · obtain ⟨a, hv, -⟩ := decodeL_inv hd; exact ⟨_, hv⟩

/-! ## The contracts -/

variable [XHost]

/-! ## Ends of a walk -/

/-! ## The cut table of a walk -/

/-! ## `lvl_zww_has` -/

/-! ## `lvl_zww_all` -/

/-! ## `lvl_zero_where_zero` -/

/-! ## The pinned text -/

end ConLecheX86.Prove.Lvl.Zww
