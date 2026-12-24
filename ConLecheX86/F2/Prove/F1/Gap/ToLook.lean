import ConLecheX86.F2.Prove.F1.Gap.Law
import ConLecheX86.Prove.F1.Look

open ConLecheX86.Model ConLecheX86.Model.Renum ConLecheX86.Prove.F1 ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F1.Gap

/-- **A map under the law looks up.** -/
theorem KindOK.toLook {a : Array Handle} {r : IdRen} {cells : List (BitVec 32)} {n cap : Nat} {g : Bool} (h : KindOK a r cells n cap g) : Look a r.word cells cap :=
  ⟨h.len, fun _ hne => h.look hne⟩

/-- A node's handle is a 32-bit word. -/
theorem lt_of_node {st : Store} (hwf : st.WF) {h : Handle} {v : Node} (hv : st.node? h = some v) : h < 2 ^ 32 := by
  obtain ⟨ent, he, -⟩ := node?_eq_some hv
  have h1 := hwf.span h ent he
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right ent.node.words_pos) h1.2) hwf.top_le) hwf.cap_le

end ConLecheX86.F2.Prove.F1.Gap
