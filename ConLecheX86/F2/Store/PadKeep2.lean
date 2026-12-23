import ConLecheX86.F2.Store.TiledS2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.F2.Store.InternC2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Model.Store

/-- A handle `intern2` returns for a 12-byte node is at or below the old top (a hit: a live node; a miss: the
placement, which is the top). -/
theorem intern2_le_top_small {st st' : Store} {v : Node} {h : Handle} (hwf : st.WF) (hs : v.small = true)
    (hi : st.intern2 v = some (h, st')) : h ≤ st.top := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨hx, -⟩ | ⟨-, -, -, rfl, -⟩
  · obtain ⟨ent, hent, -⟩ := node?_eq_some ((hwf.index _ _).mp hx)
    exact Nat.le_of_lt (lt_top_of_nodes hwf hent)
  · simp [placeU, hs]

/-- A node T_GEN does not hold and that is not a bvar node is a 12-byte node (app, lam, pi: the hot makers). -/
theorem small_of_not_inGen {v : Node} (hvg : inGen v = false) (hv : ∀ i, v ≠ .e (.bvar i)) : v.small = true := by
  rcases v with ((i|_|_|_|_|_|_|_|n|_|_)|_|_|_|_)
  · exact absurd rfl (hv i)
  all_goals first
    | rfl
    | (exfalso; simp [inGen, genFixed, genVar] at hvg; done)
    | (exfalso; simp [inGen, genFixed, genVar] at hvg; omega)

/-! ## The forms a lift uses: from the native post's facts (`StoreImgOK2` of the entry, `Grow2`, `Pad02`) -/

end ConLecheX86.Model.Store
