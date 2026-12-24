module

public import ConLecheX86.M1.Store

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-! ## The footprint and the placement -/

/-- A 12-byte node: application, lambda, pi (R0 `NW_APP 3`, `NW_BIN 3`). -/
def Node.small : Node → Bool
  | .e (.app ..) | .e (.lam ..) | .e (.forallE ..) => true
  | _ => false

def Node.units (v : Node) : Nat := if v.small then 3 else 2 * v.words

theorem Node.units_pos (v : Node) : 0 < v.units := by
  unfold Node.units; split
  · decide
  · have := Node.words_pos v; omega

/-- Every footprint in units is at least M1's in words (so a store placed in units satisfies M1's `WF`). -/
theorem Node.words_le_units (v : Node) : v.words ≤ v.units := by
  unfold Node.units
  split
  · rename_i hs
    cases v with
    | e w => cases w <;> simp_all [Node.small, Node.words]
    | _ => simp_all [Node.small]
  · omega

/-- A node that is not 12 bytes takes an even number of units. -/
theorem Node.units_even {v : Node} (h : v.small = false) : v.units % 2 = 0 := by
  unfold Node.units; rw [h]; simp

/-- Where the text places a new node at arena top `top`: a 12-byte node at `top`, any other at the first even unit
at or above `top` (`(top + 1) & -2`). -/
def placeU (top : Nat) (v : Node) : Nat := if v.small then top else top + top % 2

theorem top_le_place (top : Nat) (v : Node) : top ≤ placeU top v := by
  unfold placeU; split <;> omega

theorem place_le_succ (top : Nat) (v : Node) : placeU top v ≤ top + 1 := by
  unfold placeU; split <;> omega

theorem place_even {top : Nat} {v : Node} (h : v.small = false) : placeU top v % 2 = 0 := by
  unfold placeU; rw [h]; simp only [Bool.false_eq_true, ite_false]; omega

/-- A pad is made exactly when a node that is not 12 bytes is placed at an odd top. -/
theorem place_eq_or_pad (top : Nat) (v : Node) :
    placeU top v = top ∨ (v.small = false ∧ top % 2 = 1 ∧ placeU top v = top + 1) := by
  unfold placeU
  cases hs : v.small
  · rcases Nat.mod_two_eq_zero_or_one top with h | h
    · left; simp; omega
    · right; refine ⟨rfl, h, ?_⟩; simp; omega
  · left; rfl

namespace Store

/-- The empty store of the second form, capacity `cap` UNITS: top 2 (units 0 and 1 are not a node; the text's
`ARENA_TOP_INIT 2`). -/
def empty2 (cap : Nat) : Store := ⟨∅, ∅, 2, cap, ∅, ∅, false, (false, false), []⟩

/-- FIND OR ADD, second form. Found: the existing handle, store unchanged. Absent: the node is placed at
`placeU top v` (header computed from the children's), `top` becomes `placeU top v + units`. Gives up (`none`) only
when the node does not fit the machine's fields or the arena is full. -/
def intern2 (st : Store) (v : Node) : Option (Handle × Store) :=
  match st.index[v]? with
  | some h => some (h, st)
  | none =>
    if v.fits && decide (placeU st.top v + v.units ≤ st.cap) then
      some (placeU st.top v,
        { nodes := st.nodes.insert (placeU st.top v) ⟨v, hdrOf st v⟩,
          index := st.index.insert v (placeU st.top v),
          top := placeU st.top v + v.units,
          cap := st.cap,
          res := if st.resOf v then st.res.insert (placeU st.top v) else st.res.erase (placeU st.top v),
          decl := st.decl,
          natRes := st.natRes,
          strRes := st.strRes, ctx := st.ctx })
    else none

@[inline] def internE2 (st : Store) (v : NodeE) : Option (Handle × Store) := st.intern2 (.e v)
@[inline] def internL2 (st : Store) (v : NodeL) : Option (Handle × Store) := st.intern2 (.l v)
@[inline] def internLs2 (st : Store) (us : List Handle) : Option (Handle × Store) := st.intern2 (.ls us)
@[inline] def internN2 (st : Store) (v : NodeN) : Option (Handle × Store) := st.intern2 (.n v)
@[inline] def internS2 (st : Store) (x : String) : Option (Handle × Store) := st.intern2 (.s x)
@[inline] def internB2 (st : Store) (b : ByteArray) : Option (Handle × Store) := st.intern2 (bytesNode b)

/-! The constructors by name, second form (each is `intern2` of one node; names as M1's with a `2`). -/
@[inline] def mkBVar2 (st : Store) (i : Nat) := st.internE2 (.bvar i)
/-- A variable that has a number of its own; from `2 ^ 29` on a number is a name (`numIn`), and there is no answer. -/
@[inline] def mkFVar2 (st : Store) (idx : Nat) (ty : Handle) := if idx < 2 ^ 29 then st.internE2 (.fvar idx ty) else none
/-- A variable with any number: a name. -/
@[inline] def mkFVarN2 (st : Store) (idx : Nat) (ty : Handle) := st.internE2 (.fvar idx ty)
@[inline] def mkSort2 (st : Store) (u : Handle) := st.internE2 (.sort u)
@[inline] def mkConst2 (st : Store) (n us : Handle) := st.internE2 (.const n us)
@[inline] def mkApp2 (st : Store) (f a : Handle) := st.internE2 (.app f a)
@[inline] def mkLam2 (st : Store) (ty b : Handle) := st.internE2 (.lam ty b)
@[inline] def mkForallE2 (st : Store) (ty b : Handle) := st.internE2 (.forallE ty b)
@[inline] def mkLetE2 (st : Store) (ty v b : Handle) := st.internE2 (.letE ty v b)
@[inline] def mkNatLit2 (st : Store) (v : Nat) := st.internE2 (.natLit v)
@[inline] def mkStrLit2 (st : Store) (s : Handle) := st.internE2 (.strLit s)
@[inline] def mkByteLit2 (st : Store) (s : Handle) := st.internE2 (.strLit (s + byteMark))
@[inline] def mkProj2 (st : Store) (sn : Handle) (i : Nat) (e : Handle) := st.internE2 (.proj sn i e)
@[inline] def mkLZero2 (st : Store) := st.internL2 .zero
@[inline] def mkLSucc2 (st : Store) (u : Handle) := st.internL2 (.succ u)
@[inline] def mkLMax2 (st : Store) (u v : Handle) := st.internL2 (.max u v)
@[inline] def mkLIMax2 (st : Store) (u v : Handle) := st.internL2 (.imax u v)
@[inline] def mkLParam2 (st : Store) (n : Handle) := st.internL2 (.param n)
@[inline] def mkNAnon2 (st : Store) := st.internN2 .anonymous
@[inline] def mkNStr2 (st : Store) (p s : Handle) := st.internN2 (.str p s)
@[inline] def mkNNum2 (st : Store) (p : Handle) (k : Nat) := st.internN2 (.num p k)

/-! ## The invariant of the second form -/

/-- `WF2 st`: M1's `WF` with the layout in UNITS. Field names as M1's `WF` (so a proof that reads `hwf.span` reads the
unit form), plus `top_two` (the first node is at unit 2 at the earliest) and `parity`. -/
structure WF2 (st : Store) : Prop where
  top_two : 2 ≤ st.top
  top_le : st.top ≤ st.cap
  cap_le : st.cap ≤ 2 ^ 32
  /-- every entry lies inside `[2, top)`, in units -/
  span : ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → 2 ≤ h ∧ h + ent.node.units ≤ st.top
  /-- entries do not overlap, in units -/
  apart : ∀ (h₁ : Handle) (e₁ : Entry) (h₂ : Handle) (e₂ : Entry), st.nodes[h₁]? = some e₁ →
    st.nodes[h₂]? = some e₂ → h₁ < h₂ → h₁ + e₁.node.units ≤ h₂
  /-- THE PARITY FACT: a node that is not 12 bytes starts at an even unit -/
  parity : ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → ent.node.small = false → h % 2 = 0
  /-- every node decodes at its kind (children defined, smaller, of the right kind) -/
  decodes : ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → st.Decodes h ent.node
  /-- every node fits the machine's fields -/
  fits : ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → ent.node.fits = true
  /-- every header is the function of its children's headers -/
  hdr : ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → ent.hdr = hdrOf st ent.node
  /-- the index is exactly the inverse of the node map (INTERNED: no two handles, one node) -/
  index : ∀ (v : Node) (h : Handle), st.index[v]? = some h ↔ st.node? h = some v

/-- A `WF2` store is a `WF` store: `span` and `apart` in words follow from the unit forms (`words_le_units`); the
other fields are M1's. Every M1 lemma that needs `WF` applies to a `WF2` store. -/
theorem WF2.toWF {st : Store} (h : st.WF2) : st.WF where
  top_pos := by have := h.top_two; omega
  top_le := h.top_le
  cap_le := h.cap_le
  span := fun g ent he => by
    obtain ⟨h1, h2⟩ := h.span g ent he
    have h3 := Node.words_le_units ent.node
    simp only [Handle] at *
    exact ⟨by omega, by omega⟩
  apart := fun g₁ e₁ g₂ e₂ he₁ he₂ hlt => by
    have h1 := h.apart g₁ e₁ g₂ e₂ he₁ he₂ hlt
    have h3 := Node.words_le_units e₁.node
    simp only [Handle] at *
    omega
  decodes := h.decodes
  fits := h.fits
  hdr := h.hdr
  index := h.index

/-- A PAD unit of the store: an odd unit that no node covers (the unit `placeU` skips when a node that is not 12
bytes is placed at an odd top). Used by the views and the tiling. -/
def PadAt (st : Store) (u : Nat) : Prop :=
  u % 2 = 1 ∧ ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → ¬ (h ≤ u ∧ u < h + ent.node.units)

end Store

end ConLecheX86.Model
