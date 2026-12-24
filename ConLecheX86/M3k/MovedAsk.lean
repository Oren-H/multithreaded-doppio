module

public import ConLecheX86.M3k.ContextRen

@[expose] public section

namespace ConLecheX86.Link.Moved

open ConLeche ConLeche.Expr ConLecheX86.Model ConLecheX86.Names

/-- `j` in the place of `i`. -/
def move (i j : Nat) (n : Nat) : Nat := if n = i then j else n

theorem move_at (i j : Nat) : move i j i = j := ite_eq_left rfl

theorem move_ne {i j n : Nat} (h : n ≠ i) : move i j n = n := ite_eq_right h

/-- **The question can be asked about `j` in the place of `i`**: `i` has the type `T` wherever it occurs, it occurs in no variable's type, and `j` does not occur. -/
structure Moves (i j : Nat) (T : Expr) (e : Expr) : Prop where
  type : ∀ l ∈ e.fvarLeaves, l.1 = i → l.2 = T
  inner : ∀ l ∈ e.fvarLeaves, ¬ Occ l.2 i
  fresh : ¬ Occ e j

variable {i j : Nat} {T e : Expr}

/-- A term with fewer variables. -/
theorem Moves.sub {e' : Expr} (h : Moves i j T e) (hs : ∀ l ∈ e'.fvarLeaves, l ∈ e.fvarLeaves) : Moves i j T e' :=
  ⟨fun l hl => h.type l (hs l hl), fun l hl => h.inner l (hs l hl), fun ⟨l, hl, he⟩ => h.fresh ⟨l, hs l hl, he⟩⟩

/-- `j` does not occur, so the two numbers are told apart. -/
theorem move_apart {P : Nat → Prop} (h : ¬ P j) : Apart (move i j) P := by
  intro a b ha hb he
  unfold move at he
  split at he <;> split at he
  · next h1 h2 => rw [h1, h2]
  · next h1 h2 => subst he; exact absurd hb h
  · next h1 h2 => subst he; exact absurd ha h
  · exact he

theorem ren_move_none (h : ¬ Occ e i) : ren (move i j) e = e := ren_id_on fun _ hn => move_ne fun he => h (he ▸ hn)

/-- **`x` taken out and `x'` put in.** -/
theorem ren_move : ∀ {e : Expr} (k : Nat), Moves i j T e → e.looseBVarsBounded k = true →
    ren (move i j) e = (e.abstract1 i k).instantiate1 (.fvar j T) k := by
  intro e
  induction e with
  | bvar n =>
    intro k _ hb
    have hn : n < k := of_decide_eq_true hb
    simp only [ren, abstract1, instantiate1, Nat.ne_of_lt hn, ite_false, Nat.not_lt.mpr (Nat.le_of_lt hn)]
  | fvar n ty _ =>
    intro k h _
    have hl : (n, ty) ∈ (Expr.fvar n ty).fvarLeaves := by rw [fvarLeaves]; exact List.mem_cons_self
    have hty : ren (move i j) ty = ty := ren_move_none (h.inner _ hl)
    rw [ren_fvar, hty]
    by_cases hn : n = i
    · subst hn
      rw [move_at, show ty = T from h.type _ hl rfl]
      simp only [abstract1, instantiate1, ite_true]
    · rw [move_ne hn]
      simp only [abstract1, hn, ite_false, instantiate1]
  | sort u => intros; rfl
  | const n us => intros; rfl
  | lit l => intros; rfl
  | app f a hf ha =>
    intro k h hb
    simp only [looseBVarsBounded, Bool.and_eq_true] at hb
    have h1 := hf k (h.sub fun l hl => by rw [fvarLeaves]; exact List.mem_append_left _ hl) hb.1
    have h2 := ha k (h.sub fun l hl => by rw [fvarLeaves]; exact List.mem_append_right _ hl) hb.2
    simp only [ren, abstract1, instantiate1, h1, h2]
  | lam t b ht hb' =>
    intro k h hb
    simp only [looseBVarsBounded, Bool.and_eq_true] at hb
    have h1 := ht k (h.sub fun l hl => by rw [fvarLeaves]; exact List.mem_append_left _ hl) hb.1
    have h2 := hb' (k + 1) (h.sub fun l hl => by rw [fvarLeaves]; exact List.mem_append_right _ hl) hb.2
    simp only [ren, abstract1, instantiate1, h1, h2]
  | forallE t b ht hb' =>
    intro k h hb
    simp only [looseBVarsBounded, Bool.and_eq_true] at hb
    have h1 := ht k (h.sub fun l hl => by rw [fvarLeaves]; exact List.mem_append_left _ hl) hb.1
    have h2 := hb' (k + 1) (h.sub fun l hl => by rw [fvarLeaves]; exact List.mem_append_right _ hl) hb.2
    simp only [ren, abstract1, instantiate1, h1, h2]
  | letE t v b ht hv hb' =>
    intro k h hb
    simp only [looseBVarsBounded, Bool.and_eq_true] at hb
    have h1 := ht k (h.sub fun l hl => by rw [fvarLeaves]; exact List.mem_append_left _ (List.mem_append_left _ hl)) hb.1.1
    have h2 := hv k (h.sub fun l hl => by rw [fvarLeaves]; exact List.mem_append_left _ (List.mem_append_right _ hl)) hb.1.2
    have h3 := hb' (k + 1) (h.sub fun l hl => by rw [fvarLeaves]; exact List.mem_append_right _ hl) hb.2
    simp only [ren, abstract1, instantiate1, h1, h2, h3]
  | proj s n e he =>
    intro k h hb
    have h1 := he k (h.sub fun l hl => by rw [fvarLeaves]; exact hl) hb
    simp only [ren, abstract1, instantiate1, h1]

/-- The question about `x'` is in scope where `x'` and its type are. -/
theorem wscoped_move : ∀ {e : Expr} {d : Nat}, Moves i j T e → WScoped d e → j < d → WScoped j T → WScoped d (ren (move i j) e) := by
  intro e
  induction e with
  | bvar n => intro d _ h _ _; exact h
  | fvar n ty _ =>
    intro d h hw hj hT
    have hl : (n, ty) ∈ (Expr.fvar n ty).fvarLeaves := by rw [fvarLeaves]; exact List.mem_cons_self
    rw [ren_fvar, ren_move_none (h.inner _ hl)]
    by_cases hn : n = i
    · subst hn
      rw [move_at, show ty = T from h.type _ hl rfl]
      rw [WScoped]; exact ⟨hj, hT⟩
    · rw [move_ne hn]; exact hw
  | sort u => intro d _ h _ _; exact h
  | const n us => intro d _ h _ _; exact h
  | lit l => intro d _ h _ _; exact h
  | app f a hf ha =>
    intro d h hw hj hT
    simp only [ren, WScoped] at hw ⊢
    exact ⟨hf (h.sub fun l hl => by rw [fvarLeaves]; exact List.mem_append_left _ hl) hw.1 hj hT,
      ha (h.sub fun l hl => by rw [fvarLeaves]; exact List.mem_append_right _ hl) hw.2 hj hT⟩
  | lam f a hf ha =>
    intro d h hw hj hT
    simp only [ren, WScoped] at hw ⊢
    exact ⟨hf (h.sub fun l hl => by rw [fvarLeaves]; exact List.mem_append_left _ hl) hw.1 hj hT,
      ha (h.sub fun l hl => by rw [fvarLeaves]; exact List.mem_append_right _ hl) hw.2 hj hT⟩
  | forallE f a hf ha =>
    intro d h hw hj hT
    simp only [ren, WScoped] at hw ⊢
    exact ⟨hf (h.sub fun l hl => by rw [fvarLeaves]; exact List.mem_append_left _ hl) hw.1 hj hT,
      ha (h.sub fun l hl => by rw [fvarLeaves]; exact List.mem_append_right _ hl) hw.2 hj hT⟩
  | letE t v b ht hv hb =>
    intro d h hw hj hT
    simp only [ren, WScoped] at hw ⊢
    exact ⟨ht (h.sub fun l hl => by rw [fvarLeaves]; exact List.mem_append_left _ (List.mem_append_left _ hl)) hw.1 hj hT,
      hv (h.sub fun l hl => by rw [fvarLeaves]; exact List.mem_append_left _ (List.mem_append_right _ hl)) hw.2.1 hj hT,
      hb (h.sub fun l hl => by rw [fvarLeaves]; exact List.mem_append_right _ hl) hw.2.2 hj hT⟩
  | proj s n e he =>
    intro d h hw hj hT
    simp only [ren, WScoped] at hw ⊢
    exact he (h.sub fun l hl => by rw [fvarLeaves]; exact hl) hw hj hT

/-- The variables of a variable's type are the term's. -/
theorem leaves_inner {l n : Nat × Expr} : ∀ {e : Expr}, l ∈ e.fvarLeaves → n ∈ l.2.fvarLeaves → n ∈ e.fvarLeaves := by
  intro e
  induction e with
  | bvar _ => intro h; simp [fvarLeaves] at h
  | sort _ => intro h; simp [fvarLeaves] at h
  | const _ _ => intro h; simp [fvarLeaves] at h
  | lit _ => intro h; simp [fvarLeaves] at h
  | fvar i ty ih =>
    intro h hn
    rw [fvarLeaves] at h ⊢
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_of_mem _ hn
    · exact List.mem_cons_of_mem _ (ih h hn)
  | app f a hf ha =>
    intro h hn
    rw [fvarLeaves] at h ⊢
    exact List.mem_append.mpr ((List.mem_append.mp h).imp (hf · hn) (ha · hn))
  | lam f a hf ha =>
    intro h hn
    rw [fvarLeaves] at h ⊢
    exact List.mem_append.mpr ((List.mem_append.mp h).imp (hf · hn) (ha · hn))
  | forallE f a hf ha =>
    intro h hn
    rw [fvarLeaves] at h ⊢
    exact List.mem_append.mpr ((List.mem_append.mp h).imp (hf · hn) (ha · hn))
  | letE t v b ht hv hb =>
    intro h hn
    rw [fvarLeaves] at h ⊢
    exact List.mem_append.mpr ((List.mem_append.mp h).imp (fun h => List.mem_append.mpr ((List.mem_append.mp h).imp (ht · hn) (hv · hn))) (hb · hn))
  | proj _ _ e he =>
    intro h hn
    rw [fvarLeaves] at h ⊢
    exact he h hn

section Ask
variable {env : Env} {eager : Bool} {d : Nat}

/-- **A COMPARISON, THE YES AND THE NO, ASKED ABOUT ANOTHER VARIABLE OF THE SAME TYPE.** One change on both sides. -/
theorem moved_defeq (henv : EnvWF env) {a b : Expr} (ha : Moves i j T a) (hb : Moves i j T b) (hwa : WScoped d a) (hwb : WScoped d b) (hj : j < d)
    (hT : WScoped j T) :
    isDefEqCore .verified eager env d (ren (move i j) a) (ren (move i j) b) = isDefEqCore .verified eager env d a b :=
  isDefEqCore_ren henv (move_apart (P := fun n => Occ a n ∨ Occ b n) fun h => h.elim ha.fresh hb.fresh) hwa hwb (wscoped_move ha hwa hj hT) (wscoped_move hb hwb hj hT)

/-! ## The variables that are left with `x` taken out -/

/-- **A variable of a term is `x`, or one of its type, or one that is left with `x` taken out.** -/
theorem leaves_out : ∀ {e : Expr} (k : Nat), (∀ l ∈ e.fvarLeaves, l.1 = i → l.2 = T) → ∀ l ∈ e.fvarLeaves,
    l = (i, T) ∨ l ∈ T.fvarLeaves ∨ l ∈ (e.abstract1 i k).fvarLeaves := by
  intro e k hty
  induction e generalizing k with
    | bvar _ => intro l hl; simp [fvarLeaves] at hl
    | sort _ => intro l hl; simp [fvarLeaves] at hl
    | const _ _ => intro l hl; simp [fvarLeaves] at hl
    | lit _ => intro l hl; simp [fvarLeaves] at hl
    | fvar n ty _ =>
      intro l hl
      by_cases hn : n = i
      · subst hn
        obtain rfl : ty = T := hty (n, ty) (by rw [fvarLeaves]; exact List.mem_cons_self) rfl
        rw [fvarLeaves] at hl
        exact (List.mem_cons.mp hl).imp_right .inl
      · right; right
        rw [show (Expr.fvar n ty).abstract1 i k = .fvar n ty by simp only [abstract1, hn, ite_false]]
        exact hl
    | app f a hf ha =>
      intro l hl
      rw [fvarLeaves] at hl hty
      simp only [abstract1, fvarLeaves, List.mem_append]
      rcases List.mem_append.mp hl with hl | hl
      · exact (hf k (fun l hl => hty l (List.mem_append_left _ hl)) l hl).imp_right (Or.imp_right .inl)
      · exact (ha k (fun l hl => hty l (List.mem_append_right _ hl)) l hl).imp_right (Or.imp_right .inr)
    | lam f a hf ha =>
      intro l hl
      rw [fvarLeaves] at hl hty
      simp only [abstract1, fvarLeaves, List.mem_append]
      rcases List.mem_append.mp hl with hl | hl
      · exact (hf k (fun l hl => hty l (List.mem_append_left _ hl)) l hl).imp_right (Or.imp_right .inl)
      · exact (ha (k + 1) (fun l hl => hty l (List.mem_append_right _ hl)) l hl).imp_right (Or.imp_right .inr)
    | forallE f a hf ha =>
      intro l hl
      rw [fvarLeaves] at hl hty
      simp only [abstract1, fvarLeaves, List.mem_append]
      rcases List.mem_append.mp hl with hl | hl
      · exact (hf k (fun l hl => hty l (List.mem_append_left _ hl)) l hl).imp_right (Or.imp_right .inl)
      · exact (ha (k + 1) (fun l hl => hty l (List.mem_append_right _ hl)) l hl).imp_right (Or.imp_right .inr)
    | letE t v b ht hv hb =>
      intro l hl
      rw [fvarLeaves] at hl hty
      simp only [abstract1, fvarLeaves, List.mem_append]
      rcases List.mem_append.mp hl with hl | hl
      · rcases List.mem_append.mp hl with hl | hl
        · exact (ht k (fun l hl => hty l (List.mem_append_left _ (List.mem_append_left _ hl))) l hl).imp_right (Or.imp_right fun h => .inl (.inl h))
        · exact (hv k (fun l hl => hty l (List.mem_append_left _ (List.mem_append_right _ hl))) l hl).imp_right (Or.imp_right fun h => .inl (.inr h))
      · exact (hb (k + 1) (fun l hl => hty l (List.mem_append_right _ hl)) l hl).imp_right (Or.imp_right .inr)
    | proj _ _ e he =>
      intro l hl
      rw [fvarLeaves] at hl hty
      simp only [abstract1, fvarLeaves]
      exact he k hty l hl

def Aside (j : Nat) (r : Expr) : Prop := ∀ l ∈ r.fvarLeaves, l.2.hasFvar = false ∧ l.1 ≠ j

theorem Aside.of_none {r : Expr} (h : r.hasFvar = false) : Aside j r := by
  intro l hl
  rw [fvarLeaves_eq_nil_of_not_hasFvar h] at hl
  exact nomatch hl

theorem Moves.of_aside {e : Expr} (k : Nat) (hty : ∀ l ∈ e.fvarLeaves, l.1 = i → l.2 = T) (h : Aside j (e.abstract1 i k)) (hi : WScoped i T) (hj : WScoped j T)
    (hne : j ≠ i) : Moves i j T e := by
  have hout := leaves_out k hty
  have below : ∀ {n : Nat}, WScoped n T → ¬ Occ T n := fun hn ⟨l, hl, he⟩ => absurd (WScoped_leaves _ hn l hl).1 (by rw [he]; exact Nat.lt_irrefl _)
  refine ⟨hty, fun l hl hoc => ?_, fun ⟨l, hl, he⟩ => ?_⟩
  · obtain ⟨n, hn, hni⟩ := hoc
    rcases hout l hl with rfl | hl' | hl'
    · exact below hi ⟨n, hn, hni⟩
    · exact below hi ⟨n, leaves_inner hl' hn, hni⟩
    · rw [fvarLeaves_eq_nil_of_not_hasFvar (h l hl').1] at hn; exact nomatch hn
  · rcases hout l hl with rfl | hl' | hl'
    · exact hne he.symm
    · exact below hj ⟨l, hl', he⟩
    · exact (h l hl').2 he

/-- **A COMPARISON ASKED ABOUT `x'` IN THE PLACE OF `x`**, the yes and the no. A side without `x` stays as it is. -/
theorem aside_defeq (henv : EnvWF env) {a b : Expr} (hwa : WScoped d a) (hwb : WScoped d b) (hba : a.looseBVarsBounded 0 = true) (hbb : b.looseBVarsBounded 0 = true)
    (hta : ∀ l ∈ a.fvarLeaves, l.1 = i → l.2 = T) (htb : ∀ l ∈ b.fvarLeaves, l.1 = i → l.2 = T) (ha : Aside j (a.abstract1 i)) (hb : Aside j (b.abstract1 i))
    (hi : WScoped i T) (hj : j < d) (hT : WScoped j T) (hne : j ≠ i) :
    isDefEqCore .verified eager env d ((a.abstract1 i).instantiate1 (.fvar j T)) ((b.abstract1 i).instantiate1 (.fvar j T)) =
      isDefEqCore .verified eager env d a b := by
  have hma := Moves.of_aside 0 hta ha hi hT hne
  have hmb := Moves.of_aside 0 htb hb hi hT hne
  rw [← ren_move 0 hma hba, ← ren_move 0 hmb hbb]
  exact moved_defeq henv hma hmb hwa hwb hj hT

end Ask

end ConLecheX86.Link.Moved
