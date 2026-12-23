import ConLecheX86.FlushCone.Prove.Cap16.RehashInv
import ConLecheX86.Prove.F10.B3Read
import ConLecheX86.Prove.Env.Push

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link ConLecheX86.Link.Kept
open ConLecheX86.Prove.Env (fieldsOK_inside)

namespace ConLecheX86.Prove.Cap16

/-! ## The halves of an arena word after a four-byte store -/

/-! ## A write at or above the scan's handle -/

/-- The cut store has an entry only below the cut. -/
theorem cutTo_entry {st : Store} {P : Nat} {h : Handle} {ent : Entry}
    (hent : (cutTo st P).nodes[h]? = some ent) : h < P ∧ st.nodes[h]? = some ent := by
  unfold cutTo at hent
  rw [restrict_nodes] at hent
  by_cases hlt : h < P
  · exact ⟨hlt, by simpa [hlt] using hent⟩
  · simp [hlt] at hent

/-! ## The image after one arena write -/

/-- The store image with one arena word replaced. The projections are `rfl`, but `rw` and the memory's
normaliser need them by name. -/
def setWs (img : StoreImg) (k : Nat) (w : BitVec 64) : StoreImg := { img with ws := img.ws.set k w }

@[simp] theorem setWs_ws {img : StoreImg} {k : Nat} {w : BitVec 64} :
    (setWs img k w).ws = img.ws.set k w := rfl
@[simp] theorem setWs_top {img : StoreImg} {k : Nat} {w : BitVec 64} : (setWs img k w).top = img.top := rfl
@[simp] theorem setWs_limit {img : StoreImg} {k : Nat} {w : BitVec 64} :
    (setWs img k w).limit = img.limit := rfl
@[simp] theorem setWs_tapp {img : StoreImg} {k : Nat} {w : BitVec 64} :
    (setWs img k w).tapp = img.tapp := rfl
@[simp] theorem setWs_tlam {img : StoreImg} {k : Nat} {w : BitVec 64} :
    (setWs img k w).tlam = img.tlam := rfl
@[simp] theorem setWs_tpi {img : StoreImg} {k : Nat} {w : BitVec 64} :
    (setWs img k w).tpi = img.tpi := rfl

/-! ## The two halves of a word, as the machine reads them -/

/-! ## The cache halves the dispatch zeroes -/

/-! ## The invariant under a write, and the index -/

/-! ### The forced steps -/

/-- **A node with one of the three name tags is neither an expression nor a level**. The kind disjunct of the three widenings of
`cap_rehash__notlevel`, whose old bound is `h` itself, so no cache word of the node is below it and only the
kind can answer. -/
theorem not_expr_of_tag {v : Node} (h : tagOf v = 24 ∨ tagOf v = 25 ∨ tagOf v = 26) :
    (∀ n : NodeE, v ≠ .e n) ∧ ∀ l : NodeL, v ≠ .l l := by
  refine ⟨fun n hn => ?_, fun l hl => ?_⟩
  · rw [hn] at h
    cases n <;> simp only [tagOf] at h <;> omega
  · rw [hl] at h
    cases l <;> simp only [tagOf] at h <;> omega

/-- **A big natural literal is at least five words long** (`Node.words`: `5 + limbs n` above `2 ^ 64`), so its
`T_NAT` word `h + 3` is one of its own. -/
theorem gen_big_words {n : Nat} (hn : 2 ^ 64 ≤ n) : 4 ≤ (Node.e (.natLit n)).words := by
  simp only [Node.words]
  split
  · omega
  · omega

/-! ### The proofs of the four steps -/

/-! ## The node the scan stands on -/

end ConLecheX86.Prove.Cap16
