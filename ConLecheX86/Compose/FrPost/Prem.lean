import ConLecheX86.Compose.FrPost.Assemble
import ConLecheX86.Prove.F10.HoistPM

open Kraken.X64

open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Model.Parse
open ConLecheX86.Prove.F1.Decl (DeclsOK)
open ConLecheX86.Prove.F1.PgView (lineF LOK)
open ConLecheX86.Compose.Bridge (frontT)
open ConLecheX86.Prove.F10.Prep (ofOrder)
open ConLecheX86.Prove.F9.ClCheck (Wof Bof)

namespace ConLecheX86.Compose.FrPost.Prem

theorem frontList_length_le {α : Type} (ds : List α) :
    ∀ (pre : List α) (ps : List (Option Nat)), (frontList ds pre ps).length ≤ pre.length
  | [], ps => by cases ps <;> simp [frontList]
  | p :: pre, [] => by simp [frontList]
  | p :: pre, o :: ps => by
    rw [frontList, List.length_cons, List.length_cons]
    exact Nat.succ_le_succ (frontList_length_le ds pre ps)

/-- `dropIdx` only leaves records out. -/
theorem dropIdx_length_le {α : Type} (S : List Nat) :
    ∀ (ds : List α) (n : Nat), (dropIdx S ds n).length ≤ ds.length
  | [], _ => by simp [dropIdx]
  | d :: ds, n => by
    rw [dropIdx]
    split
    · exact Nat.le_trans (dropIdx_length_le S ds (n + 1)) (Nat.le_succ _)
    · rw [List.length_cons, List.length_cons]
      exact Nat.succ_le_succ (dropIdx_length_le S ds (n + 1))

/-- **The ground hoist is a permutation**: it reorders the records and keeps their number
(`orderOf` sorts `List.range xs.size`). -/
theorem hoistH_size (st : Store) (xs : Array DeclH) : (hoistH st xs).size = xs.size := by
  unfold hoistH
  dsimp only
  split
  · rfl
  · unfold applyHoistH orderOf
    simp

/-- **`prepH` returns at most the records it was given.** -/
theorem prepH_size_le {st : Store} {pre ds out : Array DeclH} (h : prepH st pre ds = .ok out) :
    out.size ≤ pre.size + ds.size := by
  unfold prepH at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i keys hkeys
    split at h
    · cases h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      rw [hoistH_size]
      have h1 := frontList_length_le ds.toList pre.toList (picksH keys ds.toList)
      have h2 := dropIdx_length_le (List.filterMap id (picksH keys ds.toList)) ds.toList 0
      have e1 : pre.toList.length = pre.size := Array.length_toList
      have e2 : ds.toList.length = ds.size := Array.length_toList
      have e3 : (frontList ds.toList pre.toList (picksH keys ds.toList) ++
          dropIdx (List.filterMap id (picksH keys ds.toList)) ds.toList 0).toArray.size
          = (frontList ds.toList pre.toList (picksH keys ds.toList)).length
            + (dropIdx (List.filterMap id (picksH keys ds.toList)) ds.toList 0).length := by
        simp
      omega

/-! ## The three hypotheses -/

variable [XHost] {code ro : Program} {k0 k1 : Nat}

end ConLecheX86.Compose.FrPost.Prem

/-! ## The axioms of what this file adds -/
