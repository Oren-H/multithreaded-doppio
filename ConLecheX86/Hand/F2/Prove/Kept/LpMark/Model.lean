import ConLecheX86.Prove.F9.LpModel

open Kraken.X64

open ConLecheX86.Model
open ConLecheX86.Prove.F9.Lp (andA LpKind allA stepA LpSpec kidsW kids_kind_lt)

namespace ConLecheX86.Hand.F2.Prove.Kept.LpMark

/-- A node's own question: a level's name stands in the list. -/
def OwnOK (P : List Handle) : Node → Prop
  | .l (.param n) => P.contains n = true
  | _ => True

/-- **The walk's law.** -/
structure Inv (st : Store) (P : List Handle) (h : Handle) (V W : List Handle) : Prop where
  met : ∀ n ∈ V, ∃ v, st.node? n = some v ∧ LpKind v ∧ OwnOK P v ∧ ∀ c ∈ kidsW v, st.hasLP c = true → c ∈ V ∨ c ∈ W
  root : h ∈ V ∨ h ∈ W
  wait : ∀ c ∈ W, c ≤ h ∧ ∃ w, st.node? c = some w ∧ LpKind w

variable {st : Store} {P : List Handle} {ans : Handle → Option Bool} {h c : Handle} {V W W' : List Handle} {v : Node}

/-- It holds at the start. -/
theorem Inv.start (hv : ∃ v, st.node? h = some v ∧ LpKind v) : Inv st P h [] [h] :=
  ⟨fun n hn => (by cases hn), .inr List.mem_cons_self, fun c hc => (by rw [List.mem_singleton.mp hc]; exact ⟨Nat.le_refl _, hv⟩)⟩

/-- **A node is through**: it is met, and what it asks for waits. -/
theorem Inv.step (H : Inv st P h V (c :: W)) (hwf : st.WF) (hv : st.node? c = some v) (hk : LpKind v) (ho : OwnOK P v) (hs : ∀ k ∈ W, k ∈ W') (hn : ∀ k ∈ kidsW v, st.hasLP k = true → k ∈ W')
    (hw : ∀ k ∈ W', k ∈ W ∨ k ∈ kidsW v) : Inv st P h (c :: V) W' := by
  have move : ∀ k, k ∈ V ∨ k ∈ c :: W → k ∈ c :: V ∨ k ∈ W' := fun k hk => by
    rcases hk with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inl List.mem_cons_self
      · exact .inr (hs k h)
  refine ⟨fun n hn' => ?_, move h H.root, fun k hk' => ?_⟩
  · rcases List.mem_cons.mp hn' with rfl | hn'
    · exact ⟨v, hv, hk, ho, fun k h1 h2 => .inr (hn k h1 h2)⟩
    · obtain ⟨w, h1, h2, h3, h4⟩ := H.met n hn'
      exact ⟨w, h1, h2, h3, fun k g1 g2 => move k (h4 k g1 g2)⟩
  · rcases hw k hk' with h1 | h1
    · exact H.wait k (List.mem_cons_of_mem _ h1)
    · obtain ⟨h2, h3⟩ := kids_kind_lt hwf hv k h1
      exact ⟨Nat.le_of_lt (Nat.lt_of_lt_of_le h2 (H.wait c List.mem_cons_self).1), h3⟩

/-- A node that was met before waits no more. -/
theorem Inv.again (H : Inv st P h V (c :: W)) (hc : c ∈ V) : Inv st P h V W := by
  have move : ∀ k, k ∈ V ∨ k ∈ c :: W → k ∈ V ∨ k ∈ W := fun k hk => by
    rcases hk with h | h
    · exact .inl h
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inl hc
      · exact .inr h
  exact ⟨fun n hn => (by obtain ⟨w, h1, h2, h3, h4⟩ := H.met n hn; exact ⟨w, h1, h2, h3, fun k g1 g2 => move k (h4 k g1 g2)⟩), move h H.root, fun k hk => H.wait k (List.mem_cons_of_mem _ hk)⟩

/-- A node without a level name needs no visit. -/
theorem Inv.skip (H : Inv st P h V (c :: W)) (hc : st.hasLP c = false) (hr : st.hasLP h = true) : Inv st P h V W := by
  refine ⟨fun n hn => ?_, ?_, fun k hk => H.wait k (List.mem_cons_of_mem _ hk)⟩
  · obtain ⟨w, h1, h2, h3, h4⟩ := H.met n hn
    refine ⟨w, h1, h2, h3, fun k g1 g2 => ?_⟩
    rcases h4 k g1 g2 with h | h
    · exact .inl h
    · rcases List.mem_cons.mp h with rfl | h
      · rw [hc] at g2; cases g2
      · exact .inr h
  · rcases H.root with h1 | h1
    · exact .inl h1
    · rcases List.mem_cons.mp h1 with h2 | h2
      · rw [h2, hc] at hr; cases hr
      · exact .inr h2

/-- The order of what waits says nothing. -/
theorem Inv.perm (H : Inv st P h V W) (h1 : ∀ k ∈ W, k ∈ W') (h2 : ∀ k ∈ W', k ∈ W) : Inv st P h V W' :=
  ⟨fun n hn => (by obtain ⟨w, g1, g2, g3, g4⟩ := H.met n hn; exact ⟨w, g1, g2, g3, fun k a b => (g4 k a b).imp id (h1 k)⟩), H.root.imp id (h1 h), fun k hk => H.wait k (h2 k hk)⟩

theorem allA_yes : ∀ {us : List Handle}, (∀ u ∈ us, ans u = some true) → allA ans us = some true
  | [], _ => rfl
  | u :: us, h => by
    rw [allA, h u List.mem_cons_self, allA_yes fun k hk => h k (List.mem_cons_of_mem _ hk)]
    rfl

/-- One level of the walk is a yes where the own question and every child's is one. -/
theorem step_yes (hk : LpKind v) (ho : OwnOK P v) (hc : ∀ k ∈ kidsW v, ans k = some true) : stepA P ans v = some true := by
  match v, hk, ho, hc with
  | .e (.bvar _), _, _, _ | .e (.natLit _), _, _, _ | .e (.strLit _), _, _, _ | .l .zero, _, _, _ => rfl
  | .e (.fvar _ a), _, _, hc | .e (.sort a), _, _, hc | .e (.const _ a), _, _, hc | .e (.proj _ _ a), _, _, hc | .l (.succ a), _, _, hc => exact hc a List.mem_cons_self
  | .e (.app a b), _, _, hc | .e (.lam a b), _, _, hc | .e (.forallE a b), _, _, hc | .l (.max a b), _, _, hc | .l (.imax a b), _, _, hc =>
    show andA (ans a) (ans b) = _
    rw [hc a List.mem_cons_self, hc b (List.mem_cons_of_mem _ List.mem_cons_self)]; rfl
  | .e (.letE a b d), _, _, hc =>
    show andA (ans a) (andA (ans b) (ans d)) = _
    rw [hc a List.mem_cons_self, hc b (List.mem_cons_of_mem _ List.mem_cons_self), hc d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))]; rfl
  | .l (.param n), _, ho, _ => exact congrArg some ho
  | .ls us, _, _, hc => exact allA_yes hc

/-- **With nothing left every node met is answered yes.** -/
theorem Inv.yes (H : Inv st P h V []) (hwf : st.WF) (hs : LpSpec st P ans) : ans h = some true := by
  have main : ∀ n : Nat, n ∈ V → ans n = some true := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      obtain ⟨v, h1, h2, h3, h4⟩ := H.met n hn
      rw [hs n v h1 h2]
      split
      · refine step_yes h2 h3 fun k hk => ?_
        obtain ⟨g1, w, g2, g3⟩ := kids_kind_lt hwf h1 k hk
        cases hp : st.hasLP k with
        | true => exact ih k g1 ((h4 k hk hp).elim id fun h => by cases h)
        | false => rw [hs k w g2 g3, hp]; rfl
      · rfl
  exact main h (H.root.elim id fun h => by cases h)

end ConLecheX86.Hand.F2.Prove.Kept.LpMark
