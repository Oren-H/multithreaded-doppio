import ConLecheX86.Compose.Bridge.KeptDefs
import ConLecheX86.Prove.Kept.ResWalkLemmas
import ConLecheX86.Prove.View.Whole

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept
open ConLecheX86.Compose.Bridge.Kept (PutWords StorePut)
open ConLecheX86.Prove.Kept.Fresh (FreshW fld_mark)

namespace ConLecheX86.Prove.View

variable [XHost]

/-! ## The store of a put: every field but the R set is unchanged -/

theorem put_nodes {st st' : Store} (h : st' = { st with res := st'.res }) : st'.nodes = st.nodes := by
  have h2 := congrArg Store.nodes h
  exact h2

theorem put_top {st st' : Store} (h : st' = { st with res := st'.res }) : st'.top = st.top := by
  have h2 := congrArg Store.top h
  exact h2

theorem put_cap {st st' : Store} (h : st' = { st with res := st'.res }) : st'.cap = st.cap := by
  have h2 := congrArg Store.cap h
  exact h2

theorem put_decl {st st' : Store} (h : st' = { st with res := st'.res }) : st'.decl = st.decl := by
  have h2 := congrArg Store.decl h
  exact h2

/-- A put's store has the same nodes. -/
theorem put_node? {st st' : Store} (h : st' = { st with res := st'.res }) (g : Handle) :
    st'.node? g = st.node? g := by
  unfold Store.node?
  rw [put_nodes h]

/-- A put's store is an extension (same nodes, same top, same capacity). -/
theorem put_ext {st st' : Store} (h : st' = { st with res := st'.res }) : st.Ext st' :=
  ⟨fun g ent hg => by rw [put_nodes h]; exact hg, Nat.le_of_eq (put_top h).symm, put_cap h⟩

/-! ## Footprints -/

theorem put_two_lt_words_e (v : NodeE) : 2 < (Node.e v).words := by
  cases v <;>
    first
      | exact (by omega : (2 : Nat) < 3)
      | exact (by omega : (2 : Nat) < 4)
      | (simp only [Node.words]; split <;> omega)

theorem put_two_lt_words_n (v : NodeN) : 2 < (Node.n v).words := by
  cases v <;> first | exact (by omega : (2 : Nat) < 3) | exact (by omega : (2 : Nat) < 4)

/-- A variable-size chunk that is an EXPRESSION node is a big natural literal: its key words start at `h + 4`. -/
theorem put_genVar_e_off {n : NodeE} (hv : genVar (Node.e n) = true) : genOff (Node.e n) = 3 := by
  cases n <;> simp_all [genVar, genOff]

/-- The entry behind a node of the store. -/
theorem put_entry_of_node? {st : Store} {h : Handle} {v : Node} (hv : st.node? h = some v) :
    ∃ ent, st.nodes[h]? = some ent ∧ ent.node = v := by
  have hv' : st.nodes[h]?.map Entry.node = some v := hv
  rcases he : st.nodes[h]? with _ | ent
  · rw [he] at hv'; simp at hv'
  · rw [he] at hv'; exact ⟨ent, rfl, by simpa using hv'⟩

/-! ## The one word fact -/

/-! ## The store's other tables -/

theorem put_bvarOK {st st' : Store} {b : BvarImg} (hb : BvarOK st b)
    (he : st' = { st with res := st'.res }) : BvarOK st' b := by
  have hnode := put_node? he
  refine ⟨hb.len, fun i hi hs => ?_, fun g i hg => ?_⟩
  · rw [hnode]; exact hb.sound i hi hs
  · rw [hnode] at hg; exact hb.complete g i hg

theorem put_genOK {st st' : Store} {t : GenImg} (hg : GenOK st t)
    (he : st' = { st with res := st'.res }) : GenOK st' t := by
  have hnode := put_node? he
  refine ⟨hg.lg_pos, hg.lg_le, hg.len, hg.count, hg.limit, hg.limit_lt, fun i hi hs => ?_,
    fun g v hv hin => ?_, hg.lg_ge3, hg.al8, hg.nowrap⟩
  · obtain ⟨w, hw, h1, h2⟩ := hg.sound i hi hs
    exact ⟨w, by rw [hnode]; exact hw, h1, h2⟩
  · rw [hnode] at hv; exact hg.complete g v hv hin

/-! ## The environment's view -/

/-! ## The two laws -/

end ConLecheX86.Prove.View
