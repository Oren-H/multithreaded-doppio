import ConLecheX86.F2.Prove.Ctx.CtxRel
import ConLecheX86.Prove.Walk.LiftModel
import ConLecheX86.F2.Gen.OpenIf
import X86WP.Policy

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Ctx

/-- `w` is a variable of the term. -/
inductive VarOf (st : Store) (w : Handle) : Handle → Prop
  | here {i T : Nat} (hv : st.viewE? w = some (.fvar i T)) : VarOf st w w
  | appF {h f a : Handle} (hv : st.viewE? h = some (.app f a)) (hw : VarOf st w f) : VarOf st w h
  | appA {h f a : Handle} (hv : st.viewE? h = some (.app f a)) (hw : VarOf st w a) : VarOf st w h
  | lamT {h t b : Handle} (hv : st.viewE? h = some (.lam t b)) (hw : VarOf st w t) : VarOf st w h
  | lamB {h t b : Handle} (hv : st.viewE? h = some (.lam t b)) (hw : VarOf st w b) : VarOf st w h
  | piT {h t b : Handle} (hv : st.viewE? h = some (.forallE t b)) (hw : VarOf st w t) : VarOf st w h
  | piB {h t b : Handle} (hv : st.viewE? h = some (.forallE t b)) (hw : VarOf st w b) : VarOf st w h
  | letT {h t v b : Handle} (hv : st.viewE? h = some (.letE t v b)) (hw : VarOf st w t) : VarOf st w h
  | letV {h t v b : Handle} (hv : st.viewE? h = some (.letE t v b)) (hw : VarOf st w v) : VarOf st w h
  | letB {h t v b : Handle} (hv : st.viewE? h = some (.letE t v b)) (hw : VarOf st w b) : VarOf st w h
  | proj {h s e : Handle} {i : Nat} (hv : st.viewE? h = some (.proj s i e)) (hw : VarOf st w e) : VarOf st w h

/-- **Every variable of the term `e` stands at a place up to `q`**, or has a number below the depths without names. -/
structure Stands (st : Store) (opened : List Handle) (e q : Nat) : Prop where
  live : (st.decodeE e).isSome
  at_ : ∀ w, VarOf st w e → (∃ p, p ≤ q ∧ opened[p]? = some w) ∨ ∃ i T, st.viewE? w = some (.fvar i T) ∧ i < 65536

/-- A slot's node. -/
def pKey (tab : List (BitVec 64)) (i : Nat) : Nat := (tab.getD (2 * i) 0#64).toNat % 2 ^ 32
def pPlc (tab : List (BitVec 64)) (i : Nat) : Nat := (tab.getD (2 * i) 0#64).toNat / 2 ^ 32 % 65536
/-- A slot's number. -/
def pNum (tab : List (BitVec 64)) (i : Nat) : Nat := (tab.getD (2 * i + 1) 0#64).toNat

/-- **The clause of the table.** -/
structure PlaceTab (st : Store) (opened : List Handle) (ser : BitVec 64) (sers tab : List (BitVec 64)) : Prop where
  lenS : sers.length = 65536
  lenT : tab.length = 131072
  /-- no number is larger than the last one given -/
  serLe : ∀ p, p < 65536 → (sers.getD p 0#64).toNat ≤ ser.toNat
  /-- a slot in use names a place of the context, and a number that was given -/
  slot : ∀ i, i < 65536 → pKey tab i ≠ 0 → pPlc tab i < 65536 ∧ pNum tab i ≠ 0 ∧ pNum tab i ≤ ser.toNat
  /-- a slot whose place is open and has the slot's number still -/
  claim : ∀ i, i < 65536 → pKey tab i ≠ 0 → pPlc tab i < opened.length → (sers.getD (pPlc tab i) 0#64).toNat = pNum tab i → Stands st opened (pKey tab i) (pPlc tab i)

/-! ## The laws -/

/-- A variable of a term that was there before is a variable of it before. -/
theorem VarOf.old {st st' : Store} (hwf : st.WF) (hx : Ext st st') {w e : Handle} (h : VarOf st' w e) : (st.decodeE e).isSome → VarOf st w e := by
  have back : ∀ {h : Handle} {v : NodeE}, (st.decodeE h).isSome → st'.viewE? h = some v → st.viewE? h = some v := by
    intro h v hd hv
    obtain ⟨v0, h0⟩ := ConLecheX86.Prove.Walk.view_of_isSome hd
    have := hx.viewE? h0
    rw [hv] at this
    cases this
    exact h0
  induction h with
  | here hv => exact fun hd => .here (back hd hv)
  | appF hv _ ih => intro hd; have h0 := back hd hv; exact .appF h0 (ih (ConLecheX86.Prove.Walk.kids_app hwf h0).1)
  | appA hv _ ih => intro hd; have h0 := back hd hv; exact .appA h0 (ih (ConLecheX86.Prove.Walk.kids_app hwf h0).2)
  | lamT hv _ ih => intro hd; have h0 := back hd hv; exact .lamT h0 (ih (ConLecheX86.Prove.Walk.kids_lam hwf h0).1)
  | lamB hv _ ih => intro hd; have h0 := back hd hv; exact .lamB h0 (ih (ConLecheX86.Prove.Walk.kids_lam hwf h0).2)
  | piT hv _ ih => intro hd; have h0 := back hd hv; exact .piT h0 (ih (ConLecheX86.Prove.Walk.kids_forallE hwf h0).1)
  | piB hv _ ih => intro hd; have h0 := back hd hv; exact .piB h0 (ih (ConLecheX86.Prove.Walk.kids_forallE hwf h0).2)
  | letT hv _ ih => intro hd; have h0 := back hd hv; exact .letT h0 (ih (ConLecheX86.Prove.Walk.kids_letE hwf h0).1)
  | letV hv _ ih => intro hd; have h0 := back hd hv; exact .letV h0 (ih (ConLecheX86.Prove.Walk.kids_letE hwf h0).2.1)
  | letB hv _ ih => intro hd; have h0 := back hd hv; exact .letB h0 (ih (ConLecheX86.Prove.Walk.kids_letE hwf h0).2.2)
  | proj hv _ ih => intro hd; have h0 := back hd hv; exact .proj h0 (ih (ConLecheX86.Prove.Walk.kids_proj hwf h0).2)

theorem Stands.ext {st st' : Store} {l : List Handle} {e q : Nat} (hwf : st.WF) (hx : Ext st st') (h : Stands st l e q) : Stands st' l e q := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp h.live
  refine ⟨by rw [decodeE_ext hx hE]; rfl, fun w hw => ?_⟩
  rcases h.at_ w (hw.old hwf hx h.live) with h1 | ⟨i, T, h2, h3⟩
  · exact Or.inl h1
  · exact Or.inr ⟨i, T, hx.viewE? h2, h3⟩

/-- **The store grows.** -/
theorem PlaceTab.ext {st st' : Store} {l : List Handle} {ser : BitVec 64} {sers tab : List (BitVec 64)} (hwf : st.WF) (hx : Ext st st') (h : PlaceTab st l ser sers tab) :
    PlaceTab st' l ser sers tab :=
  { h with claim := fun i hi hk hp hn => (h.claim i hi hk hp hn).ext hwf hx }

/-- **The context is emptied**: whatever the store becomes, the clause says nothing of it. -/
theorem PlaceTab.flush {st : Store} {l : List Handle} {ser : BitVec 64} {sers tab : List (BitVec 64)} (h : PlaceTab st l ser sers tab) (st' : Store) :
    PlaceTab st' [] ser sers tab :=
  { h with claim := fun _ _ _ hp _ => absurd hp (Nat.not_lt_zero _) }

/-- **At the start**: every word is 0. -/
theorem PlaceTab.zero (st : Store) (l : List Handle) (ser : BitVec 64) : PlaceTab st l ser (List.replicate 65536 0#64) (List.replicate 131072 0#64) := by
  have hz : ∀ (n i : Nat), (List.replicate n 0#64).getD i 0#64 = 0#64 := by
    intro n i
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  have hk : ∀ i, pKey (List.replicate 131072 0#64) i = 0 := by intro i; unfold pKey; rw [hz]; rfl
  exact ⟨List.length_replicate, List.length_replicate, fun p _ => by rw [hz]; exact Nat.zero_le _, fun i _ h => absurd (hk i) h, fun i _ h => absurd (hk i) h⟩

/-! ## Its cells -/

def placeDeep (S : BitVec 64) : SepProp := memRegion (S + 4000#64) 8

theorem placeDeep_out (S : BitVec 64) : placeDeep S ⊢ ∃∗ v : BitVec 64, (S + 4000#64) ↦₆₄ v := by
  unfold placeDeep
  rw [memRegion_cells _ 1 (by decide)]
  exact sepExists_elim fun v => entails_trans (Entails.of_eq (sepConj_emp _)) (sepExists_intro (P := fun v : BitVec 64 => (S + 4000#64) ↦₆₄ v) v)

theorem placeDeep_in (S v : BitVec 64) : ((S + 4000#64) ↦₆₄ v) ⊢ placeDeep S := pointsTo64_memRegion _ _

def placeSpent (S : BitVec 64) : SepProp := memRegion (S + 3976#64) 8

theorem placeSpent_out (S : BitVec 64) : placeSpent S ⊢ ∃∗ v : BitVec 64, (S + 3976#64) ↦₆₄ v := by
  unfold placeSpent
  rw [memRegion_cells _ 1 (by decide)]
  exact sepExists_elim fun v => entails_trans (Entails.of_eq (sepConj_emp _)) (sepExists_intro (P := fun v : BitVec 64 => (S + 3976#64) ↦₆₄ v) v)

theorem placeSpent_in (S v : BitVec 64) : ((S + 3976#64) ↦₆₄ v) ⊢ placeSpent S := pointsTo64_memRegion _ _

def PlaceCells (S : BitVec 64) (first left : BitVec 32) (ser : BitVec 64) (sers tab : List (BitVec 64)) : SepProp :=
  ((S + 3660#64) ↦₃₂ first) ∗ ((S + 3684#64) ↦₃₂ left) ∗ ((S + 3664#64) ↦₆₄ ser) ∗ ((S + 54525952#64) ↦₆₄* sers) ∗ ((S + 55050240#64) ↦₆₄* tab) ∗ placeDeep S ∗ placeSpent S

def placeFloor (S lim : BitVec 64) : SepProp := ∃∗ v : BitVec 64, ⌜lim.toNat ≤ v.toNat⌝ ∗ ((S + 4000#64) ↦₆₄ v)

theorem placeFloor_out (S lim : BitVec 64) : placeFloor S lim ⊢ ∃∗ v : BitVec 64, ⌜lim.toNat ≤ v.toNat⌝ ∗ ((S + 4000#64) ↦₆₄ v) := entails_refl _

theorem placeFloor_in {S lim v : BitVec 64} (h : lim.toNat ≤ v.toNat) : ((S + 4000#64) ↦₆₄ v) ⊢ placeFloor S lim := by
  intro m hm
  refine ⟨v, ?_⟩
  show (⌜lim.toNat ≤ v.toNat⌝ ∗ ((S + 4000#64) ↦₆₄ v)).holds m
  rw [pure_sepConj]
  exact ⟨h, hm⟩

theorem placeFloor_deep (S lim : BitVec 64) : placeFloor S lim ⊢ placeDeep S := by
  intro m hm
  obtain ⟨v, hv⟩ := hm
  change (⌜lim.toNat ≤ v.toNat⌝ ∗ ((S + 4000#64) ↦₆₄ v)).holds m at hv
  rw [pure_sepConj] at hv
  exact placeDeep_in S v m hv.2

attribute [irreducible] placeFloor

def PlaceFl (S lim : BitVec 64) (first left : BitVec 32) (ser : BitVec 64) (sers tab : List (BitVec 64)) : SepProp :=
  ((S + 3660#64) ↦₃₂ first) ∗ ((S + 3684#64) ↦₃₂ left) ∗ ((S + 3664#64) ↦₆₄ ser) ∗ ((S + 54525952#64) ↦₆₄* sers) ∗ ((S + 55050240#64) ↦₆₄* tab) ∗ placeFloor S lim ∗ placeSpent S

theorem PlaceFl_cells (S lim : BitVec 64) (first left : BitVec 32) (ser : BitVec 64) (sers tab : List (BitVec 64)) : PlaceFl S lim first left ser sers tab ⊢ PlaceCells S first left ser sers tab :=
  sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (placeFloor_deep S lim))))))

/-- Its bytes may be written. -/
def PlaceAcc [X86WP.XHost] (S : BitVec 64) : Prop := X86WP.WrOK (S + 54525952#64) (8 * 65536) ∧ X86WP.WrOK (S + 55050240#64) (8 * 131072)

end ConLecheX86.F2.Prove.Ctx
