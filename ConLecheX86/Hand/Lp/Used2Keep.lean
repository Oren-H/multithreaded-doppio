import ConLecheX86.Hand.Lp.Used2
import ConLecheX86.Hand.Lp.Walk

open Kraken.X64

namespace ConLecheX86.Hand.Lp

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

namespace LpInv2

variable {st : Store} {D D2 : List Handle} {ws : List (BitVec 64)}

/-- The invariant moves to another store and another used-set function that keep every node of the store and
agree with the first at it. -/
theorem keepU {U : Handle → Option (List Handle)} {t : Store} {U' : Handle → Option (List Handle)}
    (hinv : LpInv2 st U D D2 ws)
    (hn : ∀ x : Handle, st.nodes[x]? ≠ none → t.nodes[x]? ≠ none)
    (hU : ∀ x : Handle, st.nodes[x]? ≠ none → U' x = U x) : LpInv2 t U' D D2 ws := by
  obtain ⟨hD, hnd, hs⟩ := hinv
  refine ⟨hD, hnd, fun i hi hk => ?_⟩
  obtain ⟨hnode, hm⟩ := hs i hi hk
  refine ⟨hn _ hnode, ?_⟩
  rw [hU _ hnode]
  exact hm

/-- The invariant at the store's own used names moves to a store with the same entry at every handle where the
well-formed store has one. -/
theorem keepN {t : Store} (hinv : LpInv2 st (usedN st) D D2 ws) (hwf : st.WF)
    (hag : ∀ x : Handle, st.nodes[x]? ≠ none → t.nodes[x]? = st.nodes[x]?) :
    LpInv2 t (usedN t) D D2 ws :=
  keepU hinv (fun x hn => by rw [hag x hn]; exact hn)
    (fun x hn => usedN_agree hwf hn (fun y _ hy' => hag y hy'))

/-- The invariant at the store's own used names moves to a grown store. -/
theorem extN {t : Store} (hinv : LpInv2 st (usedN st) D D2 ws) (hwf : st.WF) (hext : Store.Ext st t) :
    LpInv2 t (usedN t) D D2 ws :=
  keepN hinv hwf (fun x hx => agree_of_ext hext x x (Nat.le_refl x) hx)

end LpInv2

end ConLecheX86.Hand.Lp
