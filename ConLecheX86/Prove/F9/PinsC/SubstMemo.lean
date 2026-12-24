import ConLecheX86.Prove.F9.PinsC.InternHit

namespace ConLecheX86.Prove.F9.PinsC

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.NatPins ConLecheX86.Link
  ConLecheX86.Link.NatPins

/-! ## The memo-free walk -/

/-- The projection that forgets the memo. -/
abbrev dropM (p : Handle × Store × HMemo) : Handle × Store := (p.1, p.2.1)

/-- The projection that forgets the memo (lists). -/
abbrev dropML (p : List Handle × Store × HMemo) : List Handle × Store := (p.1, p.2.1)

/-! ## A walk whose image is in the store is a pure find -/

section Find

variable {n r : Handle} {N : Name} {R : Expr} {st : Store}

theorem subst_self_of {E : Expr} {e : Handle} (he : st.decodeE e = some E)
    (hs : st.decodeE e = some (Expr.substConstAll N R E)) : Expr.substConstAll N R E = E := by
  rw [he] at hs; exact (Option.some.inj hs).symm

end Find

/-! ## Any sound memo gives the memo-free walk -/

section Policy

variable {n r : Handle} {N : Name} {R : Expr}

variable {st : Store}

/-! ### The model's top calls (a fresh memo) -/

/-! ### The walk form of soundness -/

end Policy

section Machine

variable {n r : Handle} {N : Name} {R : Expr} {st : Store}

theorem kid_lt {e : Handle} {w : NodeE} (hwf : st.WF) (hv : st.viewE? e = some w) {c : Handle}
    (hc : c ∈ (Node.e w).kids) : c < e :=
  hwf.kids_lt (node?_of_viewE hv) c hc

/-! ### (b) A find stays a find when the store grows -/

/-! ### (c) A walk done once is a find afterwards -/

theorem lt_2_32_of_node {h : Nat} {ent : Entry} (hwf : st.WF) (he : st.nodes[h]? = some ent) :
    h < 2 ^ 32 := by
  have h1 : h + ent.node.words ≤ st.top := (hwf.span h ent he).2
  have h2 := hwf.top_le
  have h3 := hwf.cap_le
  have h4 := Node.words_pos ent.node
  omega

end Machine

end ConLecheX86.Prove.F9.PinsC
