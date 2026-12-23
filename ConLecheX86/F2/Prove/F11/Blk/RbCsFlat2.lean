import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Prove.F11.Blk.RbCsFlat
open_if_ns ConLecheX86.Prove.F11.Blk.RbCsFlat ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

open ConLecheX86.Model
open ConLecheX86.Prove.F11

/-- **The three CS words of flat entry `o + j` stand for element `j` of the flattening**, given them for
element `j` of group `t` at flat entry `o + (the groups before t) + j`.

The offset `o` is what the induction moves: peeling the first group `g` leaves the rest of the words starting
`g.length` entries further on, so the statement is proved for every `o` at once and applied at `o = 0`. -/
theorem rows_of_groups (cw : List (BitVec 64)) :
    ∀ (gs : List (List (CValH × Nat))) (o : Nat),
      (∀ t (ht : t < gs.length) j (hj : j < gs[t].length),
          (csName cw (o + ((gs.take t).map List.length).sum + j)).toNat = (gs[t][j]).1.name ∧
          (csType cw (o + ((gs.take t).map List.length).sum + j)).toNat = (gs[t][j]).1.type ∧
          (lo32 cw (3 * (o + ((gs.take t).map List.length).sum + j) + 1)).toNat = (gs[t][j]).2) →
      ∀ j (hj : j < gs.flatten.length),
        (csName cw (o + j)).toNat = (gs.flatten[j]).1.name ∧
          (csType cw (o + j)).toNat = (gs.flatten[j]).1.type ∧
          (lo32 cw (3 * (o + j) + 1)).toNat = (gs.flatten[j]).2 := by
  intro gs
  induction gs with
  | nil => intro o _ j hj; simp at hj
  | cons g gs ih =>
    intro o he j hj
    by_cases hjg : j < g.length
    ·
      have h0 := he 0 (by simp) j (by simpa using hjg)
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero,
        List.getElem_cons_zero] at h0
      have hflat : (g :: gs).flatten[j]'hj = g[j]'hjg := by
        simp only [List.flatten_cons]
        rw [List.getElem_append_left hjg]
      rw [hflat]
      exact h0
    ·
      have hg : g.length ≤ j := by omega
      have hlen : (g :: gs).flatten.length = g.length + gs.flatten.length := by
        simp [List.flatten_cons]
      have hj' : j - g.length < gs.flatten.length := by omega
      have hflat : (g :: gs).flatten[j]'hj = gs.flatten[j - g.length]'hj' := by
        simp only [List.flatten_cons]
        rw [List.getElem_append_right (by omega)]
      have key := ih (o + g.length) ?_ (j - g.length) hj'
      · rw [hflat]
        have ho : o + g.length + (j - g.length) = o + j := by omega
        rw [ho] at key
        exact key
      ·
        intro t ht jj hjj
        have ht' : t + 1 < (g :: gs).length := by simpa using ht
        have h := he (t + 1) ht' jj (by simpa using hjj)
        have hsum : (((g :: gs).take (t + 1)).map List.length).sum
            = g.length + ((gs.take t).map List.length).sum := by
          simp [List.take_succ_cons]
        rw [hsum] at h
        have hidx : o + (g.length + ((gs.take t).map List.length).sum) + jj
            = o + g.length + ((gs.take t).map List.length).sum + jj := by omega
        rw [hidx] at h
        simpa using h

/-- **`CsRep` on a flattened group list from the per-group CS facts** -- the form `GShape.cs` asks for, out of
the form `ib_read_block`'s tail gives.

`hlen` is the CS array's length against the total constructor count; `he` is the tail's per-group fact, with
`((gs.take t).map List.length).sum` being `CGArgs.ctor0 t` by that definition. -/
theorem csRep_of_groups (gs : List (List (CValH × Nat))) (cw : List (BitVec 64))
    (hlen : cw.length = 3 * (gs.map List.length).sum)
    (he : ∀ t (ht : t < gs.length) j (hj : j < gs[t].length),
      (csName cw (((gs.take t).map List.length).sum + j)).toNat = (gs[t][j]).1.name ∧
        (csType cw (((gs.take t).map List.length).sum + j)).toNat = (gs[t][j]).1.type ∧
        (lo32 cw (3 * (((gs.take t).map List.length).sum + j) + 1)).toNat = (gs[t][j]).2) :
    CsRep gs.flatten cw := by
  refine ⟨by rw [hlen, List.length_flatten], fun j hj => ?_⟩
  have hj' : j < gs.flatten.length := hj
  have h := rows_of_groups cw gs 0 (by simpa using he) j hj'
  simpa using h

/-- **The LPS word of flat entry `j`**, from the per-group form -- `GShape.csLps`'s shape, for any placement
predicate `Loc`. The same induction as `rows_of_groups` with one word in place of three. -/
theorem csLps_of_groups {Loc : BitVec 64 → List Handle → Prop} :
    ∀ (gs : List (List (CValH × Nat))) (cw : List (BitVec 64)) (o : Nat),
      (∀ t (ht : t < gs.length) j (hj : j < gs[t].length),
          Loc (csLps cw (o + ((gs.take t).map List.length).sum + j)) (gs[t][j]).1.lps) →
      ∀ j (hj : j < gs.flatten.length), Loc (csLps cw (o + j)) (gs.flatten[j]).1.lps := by
  intro gs
  induction gs with
  | nil => intro _ o _ j hj; simp at hj
  | cons g gs ih =>
    intro cw o he j hj
    by_cases hjg : j < g.length
    · have h0 := he 0 (by simp) j (by simpa using hjg)
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero,
        List.getElem_cons_zero] at h0
      have hflat : (g :: gs).flatten[j]'hj = g[j]'hjg := by
        simp only [List.flatten_cons]
        rw [List.getElem_append_left hjg]
      rw [hflat]
      exact h0
    · have hlen : (g :: gs).flatten.length = g.length + gs.flatten.length := by
        simp [List.flatten_cons]
      have hj' : j - g.length < gs.flatten.length := by omega
      have hflat : (g :: gs).flatten[j]'hj = gs.flatten[j - g.length]'hj' := by
        simp only [List.flatten_cons]
        rw [List.getElem_append_right (by omega)]
      have key := ih cw (o + g.length) ?_ (j - g.length) hj'
      · rw [hflat]
        have ho : o + g.length + (j - g.length) = o + j := by omega
        rw [ho] at key
        exact key
      · intro t ht jj hjj
        have ht' : t + 1 < (g :: gs).length := by simpa using ht
        have h := he (t + 1) ht' jj (by simpa using hjj)
        have hsum : (((g :: gs).take (t + 1)).map List.length).sum
            = g.length + ((gs.take t).map List.length).sum := by
          simp [List.take_succ_cons]
        rw [hsum] at h
        have hidx : o + (g.length + ((gs.take t).map List.length).sum) + jj
            = o + g.length + ((gs.take t).map List.length).sum + jj := by omega
        rw [hidx] at h
        simpa using h

end ConLecheX86.F2.Prove.F11.Blk.RbCsFlat
