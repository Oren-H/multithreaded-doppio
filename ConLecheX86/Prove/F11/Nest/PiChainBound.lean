import ConLecheX86.M3a.RedLink

namespace ConLecheX86.Prove.F11.Nest.PiChainBound

open ConLeche ConLecheX86.Model ConLecheX86.Link

/-- One `forallE` node: its handle and words. -/
private theorem forall_node {st : Store} {h : Handle} {t b : Handle}
    (hv : st.viewE? h = some (.forallE t b)) :
    ∃ ent : Entry, st.nodes[h]? = some ent ∧ ent.node = .e (.forallE t b) := by
  unfold Store.viewE? Store.node? at hv
  cases he : st.nodes[h]? with
  | none => rw [he] at hv; cases hv
  | some ent =>
    rw [he] at hv
    simp only [Option.map_some] at hv
    refine ⟨ent, rfl, ?_⟩
    revert hv
    cases ent.node with
    | e w => intro hv; cases hv; rfl
    | _ => intro hv; cases hv

/-- A peel of at least one binder starts at a `forallE` node. -/
private theorem peel_head {st : Store} {n : Nat} {h b : Handle}
    (hp : Red.peelPisS st (n + 1) h = some b) :
    ∃ t b₁, st.viewE? h = some (.forallE t b₁) ∧ Red.peelPisS st n b₁ = some b := by
  unfold Red.peelPisS at hp
  split at hp
  · rename_i t b₁ hv; exact ⟨t, b₁, hv, hp⟩
  · cases hp

/-- The arithmetic of one step, over `Nat` (a `Handle`-typed `+` is not read by `omega`). -/
private theorem step_arith {n b h top : Nat} (h1 : 3 * n + 1 ≤ b) (h2 : b + 3 ≤ h) (h3 : h + 3 ≤ top) :
    3 * (n + 1) + 1 ≤ h ∧ h + 3 ≤ top := ⟨by omega, h3⟩

private theorem top_arith {n h top : Nat} (h1 : 3 * n + 1 ≤ h) (h2 : h + 3 ≤ top) :
    3 * (n + 1) + 1 ≤ top := by omega

/-- The chain's invariant: after `n + 1` binders from `h`, `h` sits at least `3 * n` words above `1`, and its
node ends below `top`. -/
private theorem peel_chain {st : Store} (hwf : st.WF) :
    ∀ (n : Nat) {h b : Handle}, Red.peelPisS st (n + 1) h = some b → 3 * n + 1 ≤ h ∧ h + 3 ≤ st.top := by
  intro n
  induction n with
  | zero =>
    intro h b hp
    obtain ⟨t, b₁, hv, -⟩ := peel_head hp
    obtain ⟨ent, he, hn⟩ := forall_node hv
    have hs := hwf.span h ent he
    rw [hn] at hs
    simp only [Node.words] at hs
    omega
  | succ n ih =>
    intro h b hp
    obtain ⟨t, b₁, hv, hp₁⟩ := peel_head hp
    obtain ⟨ent, he, hn⟩ := forall_node hv
    have hs := hwf.span h ent he
    rw [hn] at hs
    simp only [Node.words] at hs
    obtain ⟨hlo, -⟩ := ih hp₁
    obtain ⟨t₁, b₂, hv₁, -⟩ := peel_head hp₁
    obtain ⟨ent₁, he₁, hn₁⟩ := forall_node hv₁
    have hlt : b₁ < h := by
      have hnode : st.node? h = some ent.node := by simp [Store.node?, he]
      rw [hn] at hnode
      exact hwf.kids_lt hnode b₁ (by simp [Node.kids])
    have hap := hwf.apart b₁ ent₁ h ent he₁ he hlt
    rw [hn₁] at hap
    simp only [Node.words] at hap
    exact step_arith hlo hap hs.2

/-- (1) `n` peeled binders take `3 * n` words of the arena: `3 * n + 1 ≤ top`. -/
theorem peelPisS_top {st : Store} (hwf : st.WF) {n : Nat} {h b : Handle}
    (hp : Red.peelPisS st n h = some b) : 3 * n + 1 ≤ st.top := by
  cases n with
  | zero => have := hwf.top_pos; omega
  | succ n =>
    obtain ⟨e1, e2⟩ := peel_chain hwf n hp
    exact top_arith e1 e2

/-- (2) `n` peeled binders: `3 * n < 2^32`. -/
theorem peelPisS_lt {st : Store} (hwf : st.WF) {n : Nat} {h b : Handle}
    (hp : Red.peelPisS st n h = some b) : 3 * n < 2 ^ 32 := by
  have h1 := peelPisS_top hwf hp
  have h2 := hwf.top_le
  have h3 := hwf.cap_le
  omega

/-- (3) The decoded form: a type in the store with `n` syntactic `∀` binders has `3 * n < 2^32`. -/
theorem peelPis_lt {st : Store} (hwf : st.WF) {h : Handle} {E : Expr} (hd : st.decodeE h = some E)
    {n : Nat} (hp : (Expr.peelPis n E).isSome) : 3 * n < 2 ^ 32 := by
  rw [← peelPisS_isSome hwf n hd] at hp
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hp
  exact peelPisS_lt hwf hb

/-- `Expr.stripPis` finds a telescope exactly when `Expr.peelPis` does. -/
theorem stripPis_isSome : ∀ (n : Nat) (E : Expr),
    (Expr.stripPis n E).isSome = (Expr.peelPis n E).isSome := by
  intro n
  induction n with
  | zero => intro E; rfl
  | succ n ih =>
    intro E
    cases E with
    | forallE ty b => simp only [Expr.stripPis, Expr.peelPis, Option.isSome_map]; exact ih b
    | _ => rfl

/-- (4) The same for `Expr.stripPis` (the form the model's `stripPis` spec hands back). -/
theorem stripPis_lt {st : Store} (hwf : st.WF) {h : Handle} {E : Expr} (hd : st.decodeE h = some E)
    {n : Nat} {r : List Expr × Expr} (hp : Expr.stripPis n E = some r) : 3 * n < 2 ^ 32 :=
  peelPis_lt hwf hd (by rw [← stripPis_isSome, hp]; rfl)

end ConLecheX86.Prove.F11.Nest.PiChainBound
