import ConLecheX86.Prove.Kept.ResWalkLemmas

open Kraken.X64

open ConLecheX86.Model
open ConLecheX86.Prove.Kept.Fresh

namespace ConLecheX86.Hand.F2.Prove.Kept.ResMark

/-- The expressions right below a node. -/
def kidsE : NodeE → List Handle
  | .app f a | .lam f a | .forallE f a => [f, a]
  | .letE t w b => [t, w, b]
  | .fvar _ t => [t]
  | .proj _ _ e => [e]
  | _ => []

/-- A node's own question: its constant, its projection's structure, its literal's type is declared. -/
def ownE (st : Store) (V : EnvV) (lN : Bool) (lS : Bool × Bool) : NodeE → Bool
  | .const c _ => (V.findV st c).isSome
  | .proj sn _ _ => (V.findV st sn).isSome
  | .natLit _ => lN
  | .strLit w => litFlagAt lS w
  | _ => true

/-- `h` reaches `j` through nodes that are not resolved yet, both among them. -/
inductive Rch (st : Store) (vis : HSet) : Handle → Handle → Prop where
  | here {h : Handle} : vis.contains h = false → Rch st vis h h
  | kid {h k j : Handle} {v : NodeE} : vis.contains h = false → st.viewE? h = some v → k ∈ kidsE v → Rch st vis k j → Rch st vis h j

variable {st : Store} {V : EnvV} {lN : Bool} {lS : Bool × Bool} {vis v1 : HSet} {h i j k : Handle} {v : NodeE}

theorem Rch.root (hr : Rch st vis h j) : vis.contains h = false := by cases hr <;> assumption

theorem Rch.last (hr : Rch st vis h j) : vis.contains j = false := by
  induction hr with
  | here h => exact h
  | kid _ _ _ _ ih => exact ih

theorem Rch.trans (h1 : Rch st vis h i) (h2 : Rch st vis i j) : Rch st vis h j := by
  induction h1 with
  | here _ => exact h2
  | kid a b c _ ih => exact .kid a b c (ih h2)

/-- One step more at the end. -/
theorem Rch.next (h1 : Rch st vis h i) (hv : st.viewE? i = some v) (hk : k ∈ kidsE v) (hn : vis.contains k = false) : Rch st vis h k :=
  h1.trans (.kid h1.last hv hk (.here hn))

/-- With more resolved less is reached. -/
theorem Rch.anti (hs : ∀ y : Handle, vis.contains y = true → v1.contains y = true) (hr : Rch st v1 h j) : Rch st vis h j := by
  have hf : ∀ y : Handle, v1.contains y = false → vis.contains y = false := fun y hy => by
    cases hc : vis.contains y with
    | false => rfl
    | true => rw [hs y hc] at hy; cases hy
  induction hr with
  | here h => exact .here (hf _ h)
  | kid a b c _ ih => exact .kid (hf _ a) b c ih

/-- What was reached is reached around the nodes that are resolved since, or is one of them: they came with all that they reach. -/
theorem Rch.around (hc : ∀ y z : Handle, v1.contains y = true → Rch st vis y z → v1.contains z = true) (hr : Rch st vis h j) : v1.contains j = true ∨ Rch st v1 h j := by
  induction hr with
  | @here h hn =>
    cases hh : v1.contains h with
    | true => exact .inl rfl
    | false => exact .inr (.here hh)
  | @kid h k j v a b c hr ih =>
    cases hh : v1.contains h with
    | true => exact .inl (hc h j hh (.kid a b c hr))
    | false =>
      rcases ih with h1 | h1
      · exact .inl h1
      · exact .inr (.kid hh b c h1)

/-- **What a walk over one or more nodes says**: `D j`: it reaches `j`. -/
def Says (st : Store) (V : EnvV) (lN : Bool) (lS : Bool × Bool) (vis : HSet) (D : Handle → Prop) (r : Option (Bool × HSet)) : Prop :=
  (∃ v1, r = some (true, v1) ∧ (∀ y : Handle, v1.contains y = true ↔ vis.contains y = true ∨ D y) ∧ ∀ y v, D y → st.viewE? y = some v → ownE st V lN lS v = true) ∨
    (∃ v1, r = some (false, v1) ∧ ∃ y v, D y ∧ st.viewE? y = some v ∧ ownE st V lN lS v = false)

/-- The children one after the other. -/
def goL (st : Store) (V : EnvV) (lN : Bool) (lS : Bool × Bool) : List Handle → HSet → Option (Bool × HSet)
  | [], vis => some (true, vis)
  | k :: ks, vis => seqW (crGo st V lN lS {} k vis) (goL st V lN lS ks)

theorem goL_says {ks : List Handle} (hk : ∀ k ∈ ks, ∀ vis, Says st V lN lS vis (Rch st vis k) (crGo st V lN lS {} k vis)) :
    ∀ vis, Says st V lN lS vis (fun j => ∃ k ∈ ks, Rch st vis k j) (goL st V lN lS ks vis) := by
  induction ks with
  | nil => exact fun vis => .inl ⟨vis, rfl, fun y => ⟨.inl, fun h => h.elim id fun ⟨_, h, _⟩ => (by cases h)⟩, fun _ _ ⟨_, h, _⟩ => (by cases h)⟩
  | cons k ks ih =>
    intro vis
    have ih' := ih fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')
    rcases hk k List.mem_cons_self vis with ⟨v1, h1, h2, h3⟩ | ⟨v1, h1, y, v, h2, h3⟩
    · have hsub : ∀ y : Handle, vis.contains y = true → v1.contains y = true := fun y hy => (h2 y).mpr (.inl hy)
      have hcl : ∀ y z : Handle, v1.contains y = true → Rch st vis y z → v1.contains z = true := fun y z hy hr => by
        rcases (h2 y).mp hy with h | h
        · rw [hr.root] at h; cases h
        · exact (h2 z).mpr (.inr (h.trans hr))
      have he : goL st V lN lS (k :: ks) vis = goL st V lN lS ks v1 := by rw [goL, h1, seqW_true]
      rw [he]
      rcases ih' v1 with ⟨v2, g1, g2, g3⟩ | ⟨v2, g1, y, v, ⟨k', hk', g2⟩, g3⟩
      · refine .inl ⟨v2, g1, fun y => ?_, fun y v ⟨k', hk', hr⟩ hv => ?_⟩
        · rw [g2, h2]
          constructor
          · rintro ((h | h) | ⟨k', hk', h⟩)
            · exact .inl h
            · exact .inr ⟨k, List.mem_cons_self, h⟩
            · exact .inr ⟨k', List.mem_cons_of_mem _ hk', h.anti hsub⟩
          · rintro (h | ⟨k', hk', h⟩)
            · exact .inl (.inl h)
            · rcases List.mem_cons.mp hk' with rfl | hk'
              · exact .inl (.inr h)
              · rcases h.around hcl with h | h
                · exact .inl ((h2 y).mp h)
                · exact .inr ⟨k', hk', h⟩
        · rcases List.mem_cons.mp hk' with rfl | hk'
          · exact h3 y v hr hv
          · rcases hr.around hcl with h | h
            · rcases (h2 y).mp h with h | h
              · rw [hr.last] at h; cases h
              · exact h3 y v h hv
            · exact g3 y v ⟨k', hk', h⟩ hv
      · exact .inr ⟨v2, g1, y, v, ⟨k', List.mem_cons_of_mem _ hk', g2.anti hsub⟩, g3⟩
    · exact .inr ⟨v1, by rw [goL, h1, seqW_false], y, v, ⟨k, List.mem_cons_self, h2⟩, h3⟩

/-- A node that decodes: its children lie below it and decode. -/
theorem kidsE_dec (hv : st.viewE? h = some v) (hd : (st.decodeE h).isSome = true) (hk : k ∈ kidsE v) : k < h ∧ (st.decodeE k).isSome = true := by
  have two : ∀ f a, Bin v f a → k ∈ [f, a] → k < h ∧ (st.decodeE k).isSome = true := fun f a hb hm => by
    obtain ⟨h1, h2, h3, h4⟩ := dec_bin hv hb hd
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨h1, h3⟩
    · rw [List.mem_singleton.mp hm]; exact ⟨h2, h4⟩
  cases v with
  | app f a => exact two f a (.inl rfl) hk
  | lam f a => exact two f a (.inr (.inl rfl)) hk
  | forallE f a => exact two f a (.inr (.inr rfl)) hk
  | letE t w b =>
    obtain ⟨h1, h2, h3, d1, d2, d3⟩ := dec_let hv hd
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨h1, d1⟩
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact ⟨h2, d2⟩
      · rw [List.mem_singleton.mp hk]; exact ⟨h3, d3⟩
  | fvar i t => rw [List.mem_singleton.mp hk]; exact dec_fvar hv hd
  | proj sn i e =>
    obtain ⟨h1, -, -, h4⟩ := dec_proj hv hd
    rw [List.mem_singleton.mp hk]; exact ⟨h1, h4⟩
  | _ => cases hk

/-- One node's turn. -/
theorem crGo_node (hn : vis.contains h = false) (hv : st.viewE? h = some v) (hd : (st.decodeE h).isSome = true) :
    crGo st V lN lS {} h vis = if ownE st V lN lS v then seqW (goL st V lN lS (kidsE v) vis) (fun vis => some (true, vis.insert h)) else some (false, vis) := by
  have as : ∀ (r : Option (Bool × HSet)) k1 k2, seqW (seqW r k1) k2 = seqW r fun v => seqW (k1 v) k2 := fun r _ _ => by rcases r with _ | ⟨_ | _, _⟩ <;> rfl
  have two : ∀ f a, Bin v f a → crGo st V lN lS {} h vis = seqW (goL st V lN lS [f, a] vis) (fun vis => some (true, vis.insert h)) := fun f a hb => by
    obtain ⟨h1, h2, -, -⟩ := dec_bin hv hb hd
    rw [crGo_bin hn hv hb h1 h2]; simp only [goL, as]; rfl
  cases v with
  | app f a => exact two f a (.inl rfl)
  | lam f a => exact two f a (.inr (.inl rfl))
  | forallE f a => exact two f a (.inr (.inr rfl))
  | letE t w b =>
    obtain ⟨h1, h2, h3, -, -, -⟩ := dec_let hv hd
    rw [crGo_let hn hv h1 h2 h3]; simp only [kidsE, goL, as]; rfl
  | fvar i t =>
    rw [crGo_fvar hn hv (dec_fvar hv hd).1]; simp only [kidsE, goL, as]; rfl
  | proj sn i e =>
    rw [crGo_proj hn hv (dec_proj hv hd).1]; simp only [kidsE, goL, as, ownE]; rfl
  | const c us => rw [crGo_const hn hv]; rfl
  | natLit w => rw [crGo_nat hn hv]; rfl
  | strLit w => rw [crGo_str hn hv]; rfl
  | bvar i => rw [crGo_bvar hn hv]; rfl
  | sort u => rw [crGo_sort hn hv]; rfl

/-- **`crGo` by reach.** -/
theorem crGo_reach : ∀ (h : Handle), (st.decodeE h).isSome = true → ∀ vis : HSet, Says st V lN lS vis (Rch st vis h) (crGo st V lN lS {} h vis) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro hd vis
    cases hn : vis.contains h with
    | true =>
      refine .inl ⟨vis, crGo_vis hn, fun y => ⟨.inl, fun hy => hy.elim id fun hy => ?_⟩, fun y v hy => ?_⟩
      · rw [hy.root] at hn; cases hn
      · rw [hy.root] at hn; cases hn
    | false =>
      obtain ⟨v, hv⟩ := viewE_of_decodeE hd
      rw [crGo_node hn hv hd]
      have node : ∀ {y}, Rch st vis h y ↔ y = h ∨ ∃ k ∈ kidsE v, Rch st vis k y := fun {y} => by
        constructor
        · intro hy
          cases hy with
          | here _ => exact .inl rfl
          | kid a b c d => rw [hv] at b; cases b; exact .inr ⟨_, c, d⟩
        · rintro (rfl | ⟨k, hk, hy⟩)
          · exact .here hn
          · exact .kid hn hv hk hy
      cases ho : ownE st V lN lS v with
      | false => exact .inr ⟨vis, rfl, h, v, .here hn, hv, ho⟩
      | true =>
        rw [ite_eq_left rfl]
        rcases goL_says (fun k hk vis => ih k (kidsE_dec hv hd hk).1 (kidsE_dec hv hd hk).2 vis) vis with ⟨v1, g1, g2, g3⟩ | ⟨v1, g1, y, w, g2, g3⟩
        · refine .inl ⟨v1.insert h, by rw [g1]; rfl, fun y => ?_, fun y w hy hw => ?_⟩
          · rw [Std.HashSet.contains_insert, Bool.or_eq_true, g2, node, beq_iff_eq]
            constructor
            · rintro (rfl | h | h)
              · exact .inr (.inl rfl)
              · exact .inl h
              · exact .inr (.inr h)
            · rintro (h | rfl | h)
              · exact .inr (.inl h)
              · exact .inl rfl
              · exact .inr (.inr h)
          · rcases node.mp hy with rfl | hy
            · rw [hv] at hw; cases hw; exact ho
            · exact g3 y w hy hw
        · exact .inr ⟨v1, by rw [g1]; rfl, y, w, node.mpr (.inr g2), g3⟩

/-! ## A walk that marks a node before its children -/

/-- **The walk's law**: `M` the marks, `W` the nodes that wait, `P` those that the present turn has still to look at. -/
structure Inv (st : Store) (V : EnvV) (lN : Bool) (lS : Bool × Bool) (h : Handle) (vis M : HSet) (W P : List Handle) : Prop where
  sub : ∀ y : Handle, vis.contains y = true → M.contains y = true
  reach : ∀ y : Handle, M.contains y = true → vis.contains y = true ∨ Rch st vis h y
  done : ∀ y v, M.contains y = true → vis.contains y = false → st.viewE? y = some v → ownE st V lN lS v = true ∧ ∀ k ∈ kidsE v, M.contains k = true ∨ k ∈ W ∨ k ∈ P
  todo : ∀ k, k ∈ W ∨ k ∈ P → (M.contains k = true ∨ Rch st vis h k) ∧ (st.decodeE k).isSome = true ∧ k ≤ h
  low : ∀ k ∈ W, k < h

variable {M : HSet} {W P : List Handle}

theorem Inv.start (hn : vis.contains h = false) (hd : (st.decodeE h).isSome = true) : Inv st V lN lS h vis vis [] [h] where
  sub _ hy := hy
  reach _ hy := .inl hy
  done _ _ h1 h2 := by rw [h1] at h2; cases h2
  todo k hk := by
    rcases hk with hk | hk
    · cases hk
    · rw [List.mem_singleton.mp hk]; exact ⟨.inr (.here hn), hd, Nat.le_refl _⟩
  low _ hk := by cases hk

/-- **A node's turn**: it gets its mark, its children are to be looked at. -/
theorem Inv.step (hI : Inv st V lN lS h vis M W [k]) (hn : M.contains k = false) (hv : st.viewE? k = some v) (ho : ownE st V lN lS v = true) :
    Inv st V lN lS h vis (M.insert k) W (kidsE v) := by
  obtain ⟨hr, hd, hle⟩ := hI.todo k (.inr List.mem_cons_self)
  have hr : Rch st vis h k := hr.resolve_left (by rw [hn]; decide)
  have ins : ∀ y : Handle, (M.insert k).contains y = true ↔ k = y ∨ M.contains y = true := fun y => by rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]
  refine ⟨fun y hy => (ins y).mpr (.inr (hI.sub y hy)), fun y hy => ?_, fun y w hy hny hw => ?_, fun k' hk' => ?_, hI.low⟩
  · rcases (ins y).mp hy with rfl | hy
    · exact .inr hr
    · exact hI.reach y hy
  · rcases (ins y).mp hy with rfl | hy
    · rw [hv] at hw; cases hw
      exact ⟨ho, fun k' hk' => .inr (.inr hk')⟩
    · obtain ⟨h1, h2⟩ := hI.done y w hy hny hw
      refine ⟨h1, fun k' hk' => ?_⟩
      rcases h2 k' hk' with h | h | h
      · exact .inl ((ins k').mpr (.inr h))
      · exact .inr (.inl h)
      · exact .inl ((ins k').mpr (.inl (List.mem_singleton.mp h).symm))
  · rcases hk' with hk' | hk'
    · obtain ⟨h1, h2⟩ := hI.todo k' (.inl hk')
      exact ⟨h1.imp (fun h => (ins k').mpr (.inr h)) id, h2⟩
    · obtain ⟨h1, h2⟩ := kidsE_dec hv hd hk'
      refine ⟨?_, h2, Nat.le_trans (Nat.le_of_lt h1) hle⟩
      cases hc : vis.contains k' with
      | true => exact .inl ((ins k').mpr (.inr (hI.sub k' hc)))
      | false => exact .inr (hr.next hv hk' hc)

/-- The nodes to be looked at in another order, or fewer where the others are marked. -/
theorem Inv.sel {P' : List Handle} (hI : Inv st V lN lS h vis M W P) (h1 : ∀ k ∈ P, M.contains k = true ∨ k ∈ P') (h2 : ∀ k ∈ P', k ∈ P) : Inv st V lN lS h vis M W P' :=
  ⟨hI.sub, hI.reach, fun y v a b c => ⟨(hI.done y v a b c).1, fun k hk => by
      rcases (hI.done y v a b c).2 k hk with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact (h1 k h).imp id .inr⟩, fun k hk => hI.todo k (hk.imp id (h2 k)), hI.low⟩

/-- A node is put aside. -/
theorem Inv.push (hI : Inv st V lN lS h vis M W (k :: P)) (hl : k < h) : Inv st V lN lS h vis M (k :: W) P :=
  ⟨hI.sub, hI.reach, fun y v a b c => ⟨(hI.done y v a b c).1, fun k' hk => by
      rcases (hI.done y v a b c).2 k' hk with h | h | h
      · exact .inl h
      · exact .inr (.inl (List.mem_cons_of_mem _ h))
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inr (.inl List.mem_cons_self)
        · exact .inr (.inr h)⟩,
    fun k' hk => hI.todo k' (by
      rcases hk with hk | hk
      · rcases List.mem_cons.mp hk with rfl | hk
        · exact .inr List.mem_cons_self
        · exact .inl hk
      · exact .inr (List.mem_cons_of_mem _ hk)),
    fun k' hk => (List.mem_cons.mp hk).elim (fun e => e ▸ hl) (hI.low k')⟩

/-- A node that waits is taken. -/
theorem Inv.pop (hI : Inv st V lN lS h vis M (k :: W) []) : Inv st V lN lS h vis M W [k] :=
  ⟨hI.sub, hI.reach, fun y v a b c => ⟨(hI.done y v a b c).1, fun k' hk => by
      rcases (hI.done y v a b c).2 k' hk with h | h | h
      · exact .inl h
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inr (.inr List.mem_cons_self)
        · exact .inr (.inl h)
      · cases h⟩,
    fun k' hk => hI.todo k' (.inl (by
      rcases hk with hk | hk
      · exact List.mem_cons_of_mem _ hk
      · rw [List.mem_singleton.mp hk]; exact List.mem_cons_self)),
    fun k' hk => hI.low k' (List.mem_cons_of_mem _ hk)⟩

/-- **Nothing is left: `crGo`'s yes**, and its marks are these. -/
theorem Inv.yes (hI : Inv st V lN lS h vis M [] []) (hm : M.contains h = true) (hd : (st.decodeE h).isSome = true) :
    ∃ v1, crGo st V lN lS {} h vis = some (true, v1) ∧ ∀ y : Handle, v1.contains y = M.contains y := by
  have hall : ∀ y : Handle, ∀ z, M.contains y = true → Rch st vis y z → M.contains z = true := fun y z hy hr => by
    induction hr with
    | here _ => exact hy
    | kid a b c _ ih =>
      rcases (hI.done _ _ hy a b).2 _ c with h | h | h
      · exact ih h
      · cases h
      · cases h
  rcases crGo_reach (V := V) (lN := lN) (lS := lS) h hd vis with ⟨v1, h1, h2, -⟩ | ⟨v1, h1, y, v, h2, h3, h4⟩
  · refine ⟨v1, h1, fun y => Bool.eq_iff_iff.mpr ((h2 y).trans ⟨fun hy => hy.elim (hI.sub y) (hall h y hm), hI.reach y⟩)⟩
  · have := (hI.done y v (hall h y hm h2) h2.last h3).1
    rw [h4] at this; cases this

/-- **A node to be looked at says no: `crGo`'s no.** -/
theorem Inv.no (hI : Inv st V lN lS h vis M W [k]) (hn : M.contains k = false) (hv : st.viewE? k = some v) (ho : ownE st V lN lS v = false) (hd : (st.decodeE h).isSome = true) :
    ∃ v1, crGo st V lN lS {} h vis = some (false, v1) := by
  have hr : Rch st vis h k := (hI.todo k (.inr List.mem_cons_self)).1.resolve_left (by rw [hn]; decide)
  rcases crGo_reach (V := V) (lN := lN) (lS := lS) h hd vis with ⟨v1, -, -, h3⟩ | ⟨v1, h1, -⟩
  · rw [h3 k v hr hv] at ho; cases ho
  · exact ⟨v1, h1⟩

/-! ## The turns are counted -/

/-- How many handles below `n` have no mark. -/
def left (M : HSet) : Nat → Nat
  | 0 => 0
  | n + 1 => left M n + if M.contains n then 0 else 1

theorem left_le (M : HSet) (k : Handle) (n : Nat) : left (M.insert k) n ≤ left M n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    unfold left
    have : (if (M.insert k).contains n then 0 else 1) ≤ (if M.contains n then 0 else 1) := by
      rw [Std.HashSet.contains_insert]
      cases M.contains n <;> cases (k == n) <;> decide
    omega

/-- A new mark is one less. -/
theorem left_insert {n : Nat} (hk : k < n) (hn : M.contains k = false) : left (M.insert k) n + 1 ≤ left M n := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero _)
  | succ n ih =>
    unfold left
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
    · have h1 := ih h
      have : (if (M.insert k).contains n then 0 else 1) ≤ (if M.contains n then 0 else 1) := by
        rw [Std.HashSet.contains_insert]
        cases M.contains n <;> cases (k == n) <;> decide
      omega
    · subst h
      have h1 := left_le M k k
      have h2 : (M.insert k).contains k = true := Std.HashSet.contains_insert_self
      rw [h2, hn]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      omega

end ConLecheX86.Hand.F2.Prove.Kept.ResMark
