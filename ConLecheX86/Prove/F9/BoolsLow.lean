import ConLecheX86.Prove.F9.PinView

namespace ConLecheX86.Prove.Cap16.ZeroAfter

open ConLecheX86.Model

/-- **The 18th `TiledW` field's statement**: the empty
level list and the two boolean constants over it have handles below `P`. -/
def BoolsLow (st : Store) (wk : Wk) (P : Nat) : Prop :=
  ∃ nil bt bf : Handle, nil < P ∧ bt < P ∧ bf < P ∧ st.node? nil = some (.ls []) ∧
    st.node? bt = some (.e (.const (wk.get .boolTrueName) nil)) ∧
    st.node? bf = some (.e (.const (wk.get .boolFalseName) nil))

/-- **The 18th field's carry**: a step that keeps every node below `P`, keeps the well-known
names and does not lower `P` keeps the field. The declaration step reads the node agreement off `GrowsW`'s
conjunct 1, the zero step off `retop_node?`, the promotion off its node agreement below the old top. -/
theorem BoolsLow.mono {st st' : Store} {wk wk' : Wk} {P P' : Nat}
    (hn : ∀ h v, h < P → st.node? h = some v → st'.node? h = some v) (hwk : wk' = wk) (hP : P ≤ P')
    (hb : BoolsLow st wk P) : BoolsLow st' wk' P' := by
  obtain ⟨n0, t0, f0, hn0, ht0, hf0, en, et, ef⟩ := hb
  subst hwk
  exact ⟨n0, t0, f0, Nat.lt_of_lt_of_le hn0 hP, Nat.lt_of_lt_of_le ht0 hP, Nat.lt_of_lt_of_le hf0 hP,
    hn _ _ hn0 en, hn _ _ ht0 et, hn _ _ hf0 ef⟩

end ConLecheX86.Prove.Cap16.ZeroAfter

namespace ConLecheX86.Prove.F9

/-- **The 20th `TiledW` field's statement**: every pinned slot that DECODES -- every
slot the ghost fills with something other than a raw number -- holds a handle below `P`. The slots are the H
area's u32 cells `hs`, read with the same `0#32` default, so the two statements
speak of the same word. -/
def PinsLow (hs : List (BitVec 32)) (P : Nat) : Prop :=
  ∀ (i : Nat) (v : ConLecheX86.Link.BV), ConLecheX86.Prove.F9.Pin.gH i = some v →
    (∀ x : Nat, v ≠ .r x) → (hs.getD i 0#32).toNat < P

theorem PinsLow.mono {hs : List (BitVec 32)} {P P' : Nat} (hle : P ≤ P') (h : PinsLow hs P) :
    PinsLow hs P' :=
  fun i v hv hr => Nat.lt_of_lt_of_le (h i v hv hr) hle

end ConLecheX86.Prove.F9
