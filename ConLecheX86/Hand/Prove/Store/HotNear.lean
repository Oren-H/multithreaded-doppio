import ConLecheX86.Prove.Store.HotLemmas

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Hand.Prove.Store.HotNear

variable {keyOf : Node → Option (BitVec 64)} {Ex : HotImg → Nat → Node → Prop} {st st' : Store} {t : HotImg}

/-- The slot `d` steps from the home of `k` holds `h`, and every slot before it is occupied. -/
def OnPath (t : HotImg) (k : BitVec 64) (h : Nat) : Prop :=
  ∃ d, d < t.n ∧ t.slot (t.walk (t.home k) d) = h ∧ ∀ e, e < d → t.slot (t.walk (t.home k) e) ≠ 0

/-- `HotOK`, but for the nodes with `Ex t h v`. -/
structure HotOKx (keyOf : Node → Option (BitVec 64)) (Ex : HotImg → Nat → Node → Prop) (st : Store) (t : HotImg) :
    Prop where
  lg_pos : 1 ≤ t.lg
  lg_le : t.lg ≤ 56
  len : t.slots.length = t.n
  occ : t.occ ≤ t.count
  limit : t.count ≤ t.limit
  limit_lt : t.limit < t.n
  sound : ∀ i, i < t.n → t.slot i ≠ 0 → ∃ v, st.node? (t.slot i) = some v ∧ (keyOf v).isSome
  complete : ∀ (h : Handle) (v : Node) (k : BitVec 64), st.node? h = some v → keyOf v = some k →
    Ex t h v ∨ OnPath t k h

theorem nodup_len_le : ∀ {l₁ l₂ : List Nat}, l₁.Nodup → l₁ ⊆ l₂ → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, l₂, hnd, hsub => by
    have ha : a ∈ l₂ := hsub (List.mem_cons_self ..)
    have hnd' := List.nodup_cons.mp hnd
    have hs' : l ⊆ l₂.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun e => hnd'.1 (by subst e; exact hx))).mpr (hsub (List.mem_cons_of_mem a hx))
    have ih := nodup_len_le hnd'.2 hs'
    rw [List.length_erase_of_mem ha] at ih
    have := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

/-- A `HotOK` table is one, whatever `Ex` is. -/
theorem HotOKx.of_hotOK (ht : HotOK keyOf st t) : HotOKx keyOf Ex st t :=
  ⟨ht.lg_pos, ht.lg_le, ht.len, Nat.le_of_eq ht.count.symm, ht.limit, ht.limit_lt, ht.sound,
    fun h v k hv hk => Or.inr (ht.complete h v k hv hk)⟩

/-- **The same nodes**: a store with the same nodes, whatever else it changed. -/
theorem HotOKx.congr (ht : HotOKx keyOf Ex st t) (he : ∀ g : Handle, st'.node? g = st.node? g) : HotOKx keyOf Ex st' t :=
  ⟨ht.lg_pos, ht.lg_le, ht.len, ht.occ,
    ht.limit, ht.limit_lt,
    fun i hi hs => by obtain ⟨v, hv, hk⟩ := ht.sound i hi hs; exact ⟨v, (he _).trans hv, hk⟩,
    fun h v k hv hk => ht.complete h v k ((he h).symm.trans hv) hk⟩

/-! ## The two second places -/

/-- The node stands in the arena at `place v`. -/
def BehindEx (place : Node → Nat) (_ : HotImg) (h : Nat) (v : Node) : Prop := h = place v

end ConLecheX86.Hand.Prove.Store.HotNear
