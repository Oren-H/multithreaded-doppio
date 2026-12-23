-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M5.LinkEntries

@[expose] public section

namespace ConLecheX86.Link.Parse

open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse
open ConLecheX86.Link.Parse.Entries

namespace Ind

/-! ## Lists related pointwise -/

/-- Two lists related pointwise. -/
inductive PW {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : PW R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → PW R as bs → PW R (a :: as) (b :: bs)

theorem PW.refl_eq {α : Type} : ∀ l : List α, PW (· = ·) l l
  | [] => .nil
  | _ :: l => .cons rfl (PW.refl_eq l)

theorem PW.length_eq {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, PW R l l' → l.length = l'.length
  | _, _, .nil => rfl
  | _, _, .cons _ t => by simp [PW.length_eq t]

theorem PW.append {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β} {xs' : List α} {ys' : List β}, PW R xs ys → PW R xs' ys' →
      PW R (xs ++ xs') (ys ++ ys')
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons a t, h => .cons a (PW.append t h)

theorem PW.flatten {α β : Type} {R : α → β → Prop} :
    ∀ {l : List (List α)} {l' : List (List β)}, PW (PW R) l l' → PW R l.flatten l'.flatten
  | _, _, .nil => .nil
  | _, _, .cons a t => by simpa using PW.append a (PW.flatten t)

theorem PW.zip {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} :
    ∀ {a : List α} {a' : List β} {b : List γ} {b' : List δ}, PW R a a' → PW S b b' →
      PW (fun x y => R x.1 y.1 ∧ S x.2 y.2) (a.zip b) (a'.zip b')
  | _, _, _, _, .nil, _ => by simpa using PW.nil
  | _, _, _, _, .cons _ _, .nil => by simpa using PW.nil
  | _, _, _, _, .cons r t, .cons s u => by simpa using PW.cons ⟨r, s⟩ (PW.zip t u)

theorem mapM_some_of_pw {α β : Type} {d : α → Option β} :
    ∀ {l : List α} {l' : List β}, PW (fun a b => d a = some b) l l' → l.mapM d = some l'
  | _, _, .nil => rfl
  | _, _, .cons h t => by rw [List.mapM_cons, h, mapM_some_of_pw t]; rfl

/-! ## Simulations of `mapM` and of `forIn` -/

/-- Two `mapM`s over lists related pointwise, where each step of the first that succeeds has a
step of the second that succeeds with a related value. -/
theorem mapM_sim {α α' β γ ε ε' : Type} {Q : α → α' → Prop} {R : β → γ → Prop}
    {f : α → Except ε β} {g : α' → Except ε' γ}
    (hfg : ∀ a a' b, Q a a' → f a = .ok b → ∃ c, g a' = .ok c ∧ R b c) :
    ∀ {l : List α} {l' : List α'}, PW Q l l' → ∀ {bs : List β}, l.mapM f = .ok bs →
      ∃ cs, l'.mapM g = .ok cs ∧ PW R bs cs
  | _, _, .nil, bs, h => by
    simp only [List.mapM_nil, epure_eq_ok] at h; subst h; exact ⟨[], rfl, .nil⟩
  | _, _, .cons hq t, bs, h => by
    simp only [List.mapM_cons, ebind_eq_ok, epure_eq_ok] at h
    obtain ⟨b, hb, bs', hbs, rfl⟩ := h
    obtain ⟨c, hc, hr⟩ := hfg _ _ _ hq hb
    obtain ⟨cs, hcs, hrs⟩ := mapM_sim hfg t hbs
    exact ⟨c :: cs, by rw [List.mapM_cons, hc, eok_bind, hcs, eok_bind]; rfl, .cons hr hrs⟩

/-- The `bind` form of `mapM_sim`, for a goal `l'.mapM g >>= k = .ok res`. -/
theorem mapM_sim_bind {α α' β γ ε ε' δ : Type} {Q : α → α' → Prop} {R : β → γ → Prop}
    {f : α → Except ε β} {g : α' → Except ε' γ} {k : List γ → Except ε' δ} {res : δ}
    {l : List α} {l' : List α'} {bs : List β} (hq : PW Q l l') (hf : l.mapM f = .ok bs)
    (hfg : ∀ a a' b, Q a a' → f a = .ok b → ∃ c, g a' = .ok c ∧ R b c)
    (hk : ∀ cs, PW R bs cs → k cs = .ok res) : (l'.mapM g >>= k) = .ok res := by
  obtain ⟨cs, hcs, hr⟩ := mapM_sim hfg hq hf
  rw [hcs, eok_bind]; exact hk cs hr

/-- A loop of the model (no early exit: every step that succeeds goes on) against a loop of
con-leche with an early exit (`forIn` over `Option γ × τ`, `none` = no exit yet): where every step
of the model that succeeds has a step of con-leche that goes on, without exit, in related states,
con-leche's loop ends without exit in a related state. -/
theorem forIn_sim {α α' σ τ γ ε ε' : Type} {Q : α → α' → Prop} {S : σ → τ → Prop}
    {f : α → σ → Except ε (ForInStep σ)} {g : α' → Option γ × τ → Except ε' (ForInStep (Option γ × τ))}
    (hfg : ∀ a a' s t r, Q a a' → S s t → f a s = .ok r →
      ∃ s' t', r = .yield s' ∧ g a' (none, t) = .ok (.yield (none, t')) ∧ S s' t') :
    ∀ {l : List α} {l' : List α'}, PW Q l l' → ∀ {s : σ} {t : τ} {r : σ}, S s t → forIn l s f = .ok r →
      ∃ t', forIn l' (none, t) g = .ok (none, t') ∧ S r t'
  | _, _, .nil, s, t, r, hs, h => by
    simp only [List.forIn_nil, epure_eq_ok] at h; subst h; exact ⟨t, rfl, hs⟩
  | _, _, .cons hq tl, s, t, r, hs, h => by
    simp only [List.forIn_cons, ebind_eq_ok] at h
    obtain ⟨x, hx, h⟩ := h
    obtain ⟨s', t', rfl, hg, hs'⟩ := hfg _ _ _ _ _ hq hs hx
    obtain ⟨t'', hl, hs''⟩ := forIn_sim hfg tl hs' h
    exact ⟨t'', by rw [List.forIn_cons, hg, eok_bind]; exact hl, hs''⟩

/-- The `bind` form of `forIn_sim`. -/
theorem forIn_sim_bind {α α' σ τ γ ε ε' δ : Type} {Q : α → α' → Prop} {S : σ → τ → Prop}
    {f : α → σ → Except ε (ForInStep σ)} {g : α' → Option γ × τ → Except ε' (ForInStep (Option γ × τ))}
    {k : Option γ × τ → Except ε' δ} {res : δ}
    {l : List α} {l' : List α'} {s : σ} {t : τ} {r : σ} (hq : PW Q l l') (hs : S s t)
    (hf : forIn l s f = .ok r)
    (hfg : ∀ a a' s t r, Q a a' → S s t → f a s = .ok r →
      ∃ s' t', r = .yield s' ∧ g a' (none, t) = .ok (.yield (none, t')) ∧ S s' t')
    (hk : ∀ t', S r t' → k (none, t') = .ok res) : (forIn l' (none, t) g >>= k) = .ok res := by
  obtain ⟨t', h1, h2⟩ := forIn_sim hfg hq hs hf
  rw [h1, eok_bind]; exact hk t' h2

/-! ## Names compared through their handles -/

section
variable {st : Store} (hwf : st.WF)
include hwf

theorem pw_eq_iff : ∀ {a : List Handle} {an : List Name} {b : List Handle} {bn : List Name},
    PW (fun h n => st.decodeN h = some n) a an → PW (fun h n => st.decodeN h = some n) b bn →
      (a = b ↔ an = bn)
  | _, _, _, _, .nil, .nil => by simp
  | _, _, _, _, .nil, .cons _ _ => by simp
  | _, _, _, _, .cons _ _, .nil => by simp
  | _, _, _, _, .cons h1 t1, .cons h2 t2 => by
    simp only [List.cons.injEq]
    refine and_congr ⟨?_, ?_⟩ (pw_eq_iff t1 t2)
    · rintro rfl; rw [h1] at h2; exact Option.some.inj h2
    · rintro rfl; exact decodeN_inj hwf h1 h2

theorem pw_beq {a : List Handle} {an : List Name} {b : List Handle} {bn : List Name}
    (ha : PW (fun h n => st.decodeN h = some n) a an) (hb : PW (fun h n => st.decodeN h = some n) b bn) :
    (a == b) = (an == bn) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact pw_eq_iff hwf ha hb

theorem pw_mem_iff {h : Handle} {n : Name} (hn : st.decodeN h = some n) :
    ∀ {l : List Handle} {ln : List Name}, PW (fun h n => st.decodeN h = some n) l ln → (h ∈ l ↔ n ∈ ln)
  | _, _, .nil => by simp
  | _, _, .cons hx t => by
    simp only [List.mem_cons]
    refine or_congr ⟨?_, ?_⟩ (pw_mem_iff hn t)
    · rintro rfl; rw [hn] at hx; exact Option.some.inj hx
    · rintro rfl; exact decodeN_inj hwf hn hx

theorem pw_nodup_iff : ∀ {l : List Handle} {ln : List Name},
    PW (fun h n => st.decodeN h = some n) l ln → (l.Nodup ↔ ln.Nodup)
  | _, _, .nil => by simp
  | _, _, .cons hx t => by
    simp only [List.nodup_cons]
    exact and_congr (not_congr (pw_mem_iff hwf hx t)) (pw_nodup_iff t)

/-- con-leche's constructor index (a `HashMap`, later names overwriting) is the model's `lastIdx`. -/
theorem ctorIx_fold {h : Handle} {n : Name} (hn : st.decodeN h = some n) :
    ∀ {l : List Handle} {ln : List Name}, PW (fun h n => st.decodeN h = some n) l ln →
      ∀ (m : Std.HashMap Name Nat) (i : Nat) (acc : Option Nat), m[n]? = acc →
      (ln.foldl (fun (mi : Std.HashMap Name Nat × Nat) n => (mi.1.insert n mi.2, mi.2 + 1)) (m, i)).1[n]? =
        (l.zipIdx i).foldl (fun acc x => if x.1 == h then some x.2 else acc) acc
  | _, _, .nil, m, i, acc, hm => by simpa using hm
  | _, _, .cons hx t, m, i, acc, hm => by
    simp only [List.foldl_cons, List.zipIdx_cons]
    apply ctorIx_fold hn t
    rw [Std.HashMap.getElem?_insert, beq_decodeN hwf hx hn, hm]

theorem ctorIx_link {h : Handle} {n : Name} (hn : st.decodeN h = some n)
    {l : List Handle} {ln : List Name} (hl : PW (fun h n => st.decodeN h = some n) l ln) :
    (ln.foldl (fun (mi : Std.HashMap Name Nat × Nat) n => (mi.1.insert n mi.2, mi.2 + 1)) (∅, 0)).1[n]? =
      lastIdx l h := by
  unfold lastIdx
  exact ctorIx_fold hwf hn hl ∅ 0 none (by simp)

/-! ## The telescope counts -/

theorem piTeleLenH_spec : ∀ (h : Handle) (acc k : Nat) (e : Expr), piTeleLenH st h acc = .ok k →
    st.decodeE h = some e → indPiTeleLen e + acc = k := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro acc k e hk he
  rw [piTeleLenH] at hk
  split at hk
  · rename_i ty b hv
    split at hk
    · rename_i hb
      rw [decodeE_of_view hwf hv] at he
      obtain ⟨et, eb, -, heb, rfl⟩ := opt2_eq_some.1 he
      have := ih b hb (acc + 1) k eb hk heb
      simp only [indPiTeleLen]; omega
    · cases hk
  · rename_i v hne hv
    simp only [Except.ok.injEq] at hk; subst hk
    cases e with
    | forallE et eb =>
      obtain ⟨ty, b, hv', -⟩ := decodeE_forallE_inv he
      rw [hv] at hv'; exact absurd (Option.some.inj hv') (hne ty b)
    | _ => simp [indPiTeleLen]
  · cases hk

theorem piSortTeleLenH_spec : ∀ (h : Handle) (acc : Nat) (k : Option Nat) (e : Expr),
    piSortTeleLenH st h acc = .ok k → st.decodeE h = some e → k = e.piSortTeleLen?.map (· + acc) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro acc k e hk he
  rw [piSortTeleLenH] at hk
  split at hk
  · rename_i ty b hv
    split at hk
    · rename_i hb
      rw [decodeE_of_view hwf hv] at he
      obtain ⟨et, eb, -, heb, rfl⟩ := opt2_eq_some.1 he
      have := ih b hb (acc + 1) k eb hk heb
      rw [this, Expr.piSortTeleLen?, Option.map_map]
      congr 1; funext x; simp [Function.comp]; omega
    · cases hk
  · rename_i u hv
    simp only [Except.ok.injEq] at hk; subst hk
    rw [decodeE_of_view hwf hv] at he
    obtain ⟨lu, -, rfl⟩ := Option.map_eq_some_iff.1 he
    simp [Expr.piSortTeleLen?]
  · rename_i v hne1 hne2 hv
    simp only [Except.ok.injEq] at hk; subst hk
    cases e with
    | forallE et eb =>
      obtain ⟨ty, b, hv', -⟩ := decodeE_forallE_inv he
      rw [hv] at hv'; exact absurd (Option.some.inj hv') (hne1 ty b)
    | sort u =>
      obtain ⟨uh, hv', -⟩ := decodeE_sort_inv he
      rw [hv] at hv'; exact absurd (Option.some.inj hv') (hne2 uh)
    | _ => simp [Expr.piSortTeleLen?]
  · cases hk

end

/-! ## Goal-directed forms: a con-leche computation that succeeds with a property -/

theorem ok_ex {ε α δ : Type} {m : Except ε α} {k : α → Except ε δ} {P : δ → Prop} {a : α}
    (hm : m = .ok a) (hk : ∃ x, k a = .ok x ∧ P x) : ∃ x, (m >>= k) = .ok x ∧ P x := by
  rw [hm]; exact hk

theorem mapM_sim_ex {α α' β γ ε ε' δ : Type} {Q : α → α' → Prop} {R : β → γ → Prop}
    {f : α → Except ε β} {g : α' → Except ε' γ} {k : List γ → Except ε' δ} {P : δ → Prop}
    {l : List α} {l' : List α'} {bs : List β} (hq : PW Q l l') (hf : l.mapM f = .ok bs)
    (hfg : ∀ a a' b, Q a a' → f a = .ok b → ∃ c, g a' = .ok c ∧ R b c)
    (hk : ∀ cs, PW R bs cs → ∃ x, k cs = .ok x ∧ P x) : ∃ x, (l'.mapM g >>= k) = .ok x ∧ P x := by
  obtain ⟨cs, hcs, hr⟩ := mapM_sim hfg hq hf
  rw [hcs]; exact hk cs hr

theorem forIn_sim_ex {α α' σ τ γ ε ε' δ : Type} {Q : α → α' → Prop} {S : σ → τ → Prop}
    {f : α → σ → Except ε (ForInStep σ)} {g : α' → Option γ × τ → Except ε' (ForInStep (Option γ × τ))}
    {k : Option γ × τ → Except ε' δ} {P : δ → Prop}
    {l : List α} {l' : List α'} {s : σ} {t : τ} {r : σ} (hq : PW Q l l') (hs : S s t)
    (hf : forIn l s f = .ok r)
    (hfg : ∀ a a' s t r, Q a a' → S s t → f a s = .ok r →
      ∃ s' t', r = .yield s' ∧ g a' (none, t) = .ok (.yield (none, t')) ∧ S s' t')
    (hk : ∀ t', S r t' → ∃ x, k (none, t') = .ok x ∧ P x) :
    ∃ x, (forIn l' (none, t) g >>= k) = .ok x ∧ P x := by
  obtain ⟨t', h1, h2⟩ := forIn_sim hfg hq hs hf
  rw [h1]; exact hk t' h2

/-- A step that goes on, from a computation whose value is such a step. -/
theorem step_of_ex {σ τ γ ε : Type} {S : σ → τ → Prop} {m : Except ε (ForInStep (Option γ × τ))} {s' : σ}
    (h : ∃ x, m = .ok x ∧ ∃ t', x = .yield (none, t') ∧ S s' t') :
    ∃ s'' t', ForInStep.yield s' = .yield s'' ∧ m = .ok (.yield (none, t')) ∧ S s'' t' := by
  obtain ⟨x, hx, t', rfl, hs⟩ := h
  exact ⟨s', t', rfl, hx, hs⟩

/-! ## Lookups -/

section
variable {p : PState} {s : StateD} (hr : Rel p s)
include hr

theorem lkN {i : Nat} {h : Handle} (hl : lk p.names i = .ok h) :
    ∃ n, s.name i = .ok n ∧ p.st.decodeN h = some n := by
  obtain ⟨x, gx, dx⟩ := tbl_lookup hr.names hr.namesDec (lk_eq_ok.1 hl)
  exact ⟨x, StateD.name_eq_ok.2 gx, dx⟩

theorem lkE {i : Nat} {h : Handle} (hl : lk p.exprs i = .ok h) :
    ∃ e, s.expr i = .ok e ∧ p.st.decodeE h = some e := by
  obtain ⟨x, gx, dx⟩ := tbl_lookup hr.exprs hr.exprsDec (lk_eq_ok.1 hl)
  exact ⟨x, StateD.expr_eq_ok.2 gx, dx⟩

theorem mapM_lkN {l : List Nat} {hs : List Handle} (hl : l.mapM (lk p.names) = .ok hs) :
    ∃ ns, l.mapM s.name = .ok ns ∧ PW (fun h n => p.st.decodeN h = some n) hs ns :=
  mapM_sim (fun a a' b hq hb => by subst hq; exact lkN hr hb) (PW.refl_eq l) hl

/-! ## The block assembled -/

theorem indBlock_link {tys : List IndTypeRec}
    {ctsH : List (IndCtorRec × Handle)} {ctsN : List (IndCtorRec × Name)} {rcs : List IndRecRec} {nPd : Nat}
    (hc : PW (fun a b => a.1 = b.1 ∧ p.st.decodeN a.2 = some b.2) ctsH ctsN) {dh : DeclH}
    (h : indBlockH p tys ctsH rcs nPd = .ok dh) :
    ∃ x, indBlockOfF s.name s.level s.expr tys ctsN rcs nPd = .ok x ∧ p.st.decD dh = some x := by
  simp only [indBlockH, ebind_eq_ok, epure_eq_ok] at h
  obtain ⟨types, htypes, ctors, hctors, recs, hrecs, rfl⟩ := h
  unfold indBlockOfF
  refine mapM_sim_ex (R := fun ci x => p.st.decCI ci = some x) (PW.refl_eq tys) htypes ?_ ?_
  · intro a a' b hq hb; subst hq
    simp only [ebind_eq_ok, epure_eq_ok] at hb
    obtain ⟨cv, hcv, rfl⟩ := hb
    obtain ⟨x, hx, hdx⟩ := cvLink p s a.cv cv hr hcv
    refine ⟨_, by rw [hx]; rfl, ?_⟩
    simp [Store.decCI, hdx, Store.decCaps, Store.decNs]
  intro typesN ptN
  refine mapM_sim_ex (R := fun ci x => p.st.decCI ci = some x) hc hctors ?_ ?_
  · rintro ⟨c, T⟩ ⟨c', N⟩ b ⟨rfl, hT⟩ hb
    simp only [ebind_eq_ok, epure_eq_ok] at hb
    obtain ⟨cv, hcv, rfl⟩ := hb
    obtain ⟨x, hx, hdx⟩ := cvLink p s c.cv cv hr hcv
    refine ⟨_, by simp only; rw [hx]; rfl, ?_⟩
    simp only at hT
    simp [Store.decCI, hdx, hT]
  intro ctorsN pcN
  refine mapM_sim_ex (R := fun ci x => p.st.decCI ci = some x) (PW.refl_eq rcs) hrecs ?_ ?_
  · intro a a' b hq hb; subst hq
    simp only [ebind_eq_ok, epure_eq_ok] at hb
    obtain ⟨rules, hrules, cv, hcv, rfl⟩ := hb
    obtain ⟨x, hx, hdx⟩ := cvLink p s a.cv cv hr hcv
    obtain ⟨rulesN, hrN, prN⟩ := mapM_sim (R := fun rh ru => p.st.decRule rh = some ru)
      (g := ruleOfF s.name s.level s.expr) (by
        intro ru ru' b hq hb; subst hq
        simp only [ebind_eq_ok, epure_eq_ok] at hb
        obtain ⟨hc, hc', hx, hx', rfl⟩ := hb
        obtain ⟨n, gn, dn⟩ := lkN hr hc'
        obtain ⟨e, ge, de⟩ := lkE hr hx'
        refine ⟨_, by simp only [ruleOfF, gn, ge, eok_bind]; rfl, ?_⟩
        simp [Store.decRule, dn, de, Store.decFire]) (PW.refl_eq a.rules) hrules
    refine ⟨_, by rw [hrN, eok_bind, hx]; rfl, ?_⟩
    simp [Store.decCI, hdx, mapM_some_of_pw prN]
  intro recsN prcN
  refine ⟨_, rfl, ?_⟩
  simp [Store.decD, mapM_some_of_pw ptN, mapM_some_of_pw pcN, mapM_some_of_pw prcN]

/-! ## The block validated -/

theorem validate_link {tys : List IndTypeRec} {cts : List IndCtorRec} {rcs : List IndRecRec}
    {ctsH : List (IndCtorRec × Handle)} {nPd : Nat} (h : validateIndH p tys cts rcs = .ok (ctsH, nPd)) :
    ∃ v, validateIndF s.name s.level s.expr tys cts rcs = .ok v ∧
      ∃ ctsN, v = .inr (ctsN, nPd) ∧
        PW (fun a b => a.1 = b.1 ∧ p.st.decodeN a.2 = some b.2) ctsH ctsN := by
  have hwf := hr.wf
  unfold validateIndH at h
  unfold validateIndF
  cases hu : tys.any (·.isUnsafe)
  case true => simp [hu, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  cases hf : flagsBad tys
  case true => simp [hu, hf, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  have hf' : blockFlagsErr tys = none := by simpa [flagsBad] using hf
  simp only [hu, hf, hf', Bool.false_eq_true, ite_false] at h ⊢
  cases hp : ((tys.map (·.numParams)).all fun x => x == (tys.map (·.numParams)).head?.getD 0)
  case false => simp only [hp, Bool.false_eq_true, ite_false] at h; cases h
  simp only [hp, ite_true] at h ⊢
  obtain ⟨tyNamesH, h1, h⟩ := ebind_eq_ok.1 h
  refine mapM_sim_ex (PW.refl_eq tys) h1 (fun a a' b hq hb => by subst hq; exact lkN hr hb) ?_
  intro tyNamesN ptN
  obtain ⟨u1, hl1, h⟩ := ebind_eq_ok.1 h
  obtain ⟨u2, hl2, h⟩ := ebind_eq_ok.1 h
  have ham : allMismatchF s.name tyNamesN tys rcs = .ok none := by
    unfold allMismatchF
    refine forIn_sim_bind (S := fun _ _ => True) (PW.refl_eq tys) trivial hl1 ?_ ?_
    · intro a a' _ _ r hq _ hb; subst hq
      obtain ⟨an, han, hb⟩ := ebind_eq_ok.1 hb
      obtain ⟨anN, hanN, pan⟩ := mapM_lkN hr han
      cases hc : (an == tyNamesH)
      case false => simp only [hc, Bool.false_eq_true, ite_false] at hb; cases hb
      simp only [hc, ite_true, epure_eq_ok] at hb
      subst hb
      refine ⟨_, (), rfl, ?_, trivial⟩
      rw [hanN, eok_bind, ← pw_beq hwf pan ptN, hc]; rfl
    intro t' _
    dsimp only
    refine forIn_sim_bind (S := fun _ _ => True) (PW.refl_eq rcs) trivial hl2 ?_ ?_
    · intro a a' _ _ r hq _ hb; subst hq
      obtain ⟨an, han, hb⟩ := ebind_eq_ok.1 hb
      obtain ⟨anN, hanN, pan⟩ := mapM_lkN hr han
      cases hc : (an == tyNamesH)
      case false => simp only [hc, Bool.false_eq_true, ite_false] at hb; cases hb
      simp only [hc, ite_true, epure_eq_ok] at hb
      subst hb
      refine ⟨_, (), rfl, ?_, trivial⟩
      rw [hanN, eok_bind, ← pw_beq hwf pan ptN, hc]; rfl
    intro t' _
    rfl
  refine ok_ex ham ?_
  dsimp only
  obtain ⟨tyTypesH, h2, h⟩ := ebind_eq_ok.1 h
  obtain ⟨listedH, h3, h⟩ := ebind_eq_ok.1 h
  obtain ⟨ctorNamesH, h4, h⟩ := ebind_eq_ok.1 h
  refine mapM_sim_ex (PW.refl_eq tys) h2 (fun a a' b hq hb => by subst hq; exact lkE hr hb) ?_
  intro tyTypesN ptT
  refine mapM_sim_ex (PW.refl_eq tys) h3 (fun a a' b hq hb => by subst hq; exact mapM_lkN hr hb) ?_
  intro listedN ptL
  refine mapM_sim_ex (PW.refl_eq cts) h4 (fun a a' b hq hb => by subst hq; exact lkN hr hb) ?_
  intro ctorNamesN ptC
  have pfl := PW.flatten ptL
  by_cases hn : listedH.flatten.Nodup
  case neg => simp only [hn, ↓reduceIte] at h; cases h
  simp only [hn, ↓reduceIte] at h
  simp only [(pw_nodup_iff hwf pfl).1 hn, ↓reduceIte]
  cases hl : (listedH.flatten.length == cts.length)
  case false => simp only [hl, Bool.false_eq_true, ite_false] at h; cases h
  simp only [hl, ite_true] at h
  simp only [← pfl.length_eq, hl, ite_true]
  obtain ⟨orderedH, h5, h⟩ := ebind_eq_ok.1 h
  refine forIn_sim_ex
    (S := fun (oH : Array (IndCtorRec × Handle)) (oN : Array (IndCtorRec × Name)) =>
      PW (fun a b => a.1 = b.1 ∧ p.st.decodeN a.2 = some b.2) oH.toList oN.toList)
    (PW.zip ptN ptL) PW.nil h5 ?_ ?_
  · rintro ⟨T, ns⟩ ⟨TN, nsN⟩ oH oN r ⟨hT, hns⟩ hS hb
    simp only at hT hns hb
    obtain ⟨si, hsi, hb⟩ := ebind_eq_ok.1 hb
    simp only [epure_eq_ok] at hb; subst hb
    refine step_of_ex ?_
    refine forIn_sim_ex
      (S := fun (a : Array (IndCtorRec × Handle) × Nat) (b : Array (IndCtorRec × Name) × Nat) =>
        PW (fun a b => a.1 = b.1 ∧ p.st.decodeN a.2 = some b.2) a.1.toList b.1.toList ∧ a.2 = b.2)
      hns ⟨hS, rfl⟩ hsi ?_ ?_
    · rintro n nN ⟨oH', j⟩ ⟨oN', j'⟩ r hn ⟨hSi, hj⟩ hb
      simp only at hSi hj; subst hj
      cases hk : lastIdx ctorNamesH n with
      | none => simp only [hk] at hb; cases hb
      | some k =>
      cases hc : cts.toArray[k]? with
      | none => simp only [hk, hc] at hb; cases hb
      | some c =>
      rw [ctorIx_link hwf hn ptC, hk]
      have hcid : ∀ ci, c.cidx = some ci → (ci == j) = true := by
        intro ci hci; cases hcj : (ci == j)
        · simp only [hk, hc, hci, hcj, Bool.false_eq_true, ite_false] at hb; cases hb
        · rfl
      simp only [hk, hc] at hb
      simp only [hc]
      cases hci : c.cidx
      all_goals simp only [hci] at hb ⊢
      all_goals try simp only [hcid _ hci, ite_true] at hb ⊢
      all_goals
        cases hind : c.induct
        all_goals simp only [hind] at hb ⊢
        rotate_left
        obtain ⟨iwn, hiwn, hb⟩ := ebind_eq_ok.1 hb
        obtain ⟨iwnN, hiwnN, diwn⟩ := lkN hr hiwn
        cases hiT : (iwn == T)
        case false => simp only [hiT, Bool.false_eq_true, ite_false] at hb; cases hb
        simp only [hiT, ite_true] at hb
        rw [hiwnN, eok_bind, beq_decodeN hwf diwn hT, hiT]
        simp only [ite_true]
        all_goals
          obtain ⟨cty, hcty, hb⟩ := ebind_eq_ok.1 hb
          obtain ⟨len, hlen, hb⟩ := ebind_eq_ok.1 hb
          obtain ⟨ctyE, hctyE, dcty⟩ := lkE hr hcty
          have hpl := piTeleLenH_spec hwf cty 0 len ctyE hlen dcty
          simp only [Nat.add_zero] at hpl; subst hpl
          cases hfl : ((List.map (fun x => x.numParams) tys).head?.getD 0 + c.numFields == indPiTeleLen ctyE)
          case false => simp only [hfl, Bool.false_eq_true, ite_false] at hb; cases hb
          simp only [hfl, ite_true, epure_eq_ok] at hb; subst hb
          rw [hctyE, eok_bind]; simp only [hfl, ite_true]
          refine ⟨_, _, rfl, rfl, ?_, rfl⟩
          rw [Array.toList_push, Array.toList_push]
          exact hSi.append (.cons ⟨rfl, hT⟩ .nil)
    · rintro t' ⟨h1, -⟩
      exact ⟨_, rfl, _, rfl, h1⟩
  · intro oN hO
    dsimp only
    obtain ⟨u3, h6, h⟩ := ebind_eq_ok.1 h
    simp only [epure_eq_ok, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine forIn_sim_ex (S := fun _ _ => True) (PW.refl_eq _) trivial h6 ?_ ?_
    · intro r r' _ _ x hq _ hb; subst hq
      obtain ⟨u, hrc, hb⟩ := ebind_eq_ok.1 hb
      simp only [epure_eq_ok] at hb; subst hb
      refine ⟨_, (), rfl, ?_, trivial⟩
      unfold recCheck at hrc
      obtain ⟨rn, hrn, hrc⟩ := ebind_eq_ok.1 hrc
      obtain ⟨rnN, hrnN, drn⟩ := lkN hr hrn
      rw [hrnN, eok_bind]
      cases hq1 : (r.numParams == (List.map (fun x => x.numParams) tys).head?.getD 0)
      case false => simp only [hq1, Bool.false_eq_true, ite_false] at hrc; cases hrc
      cases hq2 : (r.numMotives == tys.length)
      case false => simp only [hq1, hq2, Bool.false_eq_true, ite_false] at hrc; cases hrc
      cases hq3 : (r.numMinors == orderedH.toList.length)
      case false => simp only [hq1, hq2, hq3, Bool.false_eq_true, ite_false] at hrc; cases hrc
      simp only [hq1, hq2, hq3, ite_true] at hrc
      simp only [← hO.length_eq, hq3, ite_true]
      split
      · rename_i TN
        obtain ⟨ph, xh, hv, -, -, dph, dxh⟩ := decodeN_inv drn
        simp only [hv, dxh, beq_self_eq_true, ite_true] at hrc
        obtain ⟨u, hloop, -⟩ := ebind_eq_ok.1 hrc
        refine forIn_sim_bind (S := fun _ _ => True) (PW.zip ptN ptT) trivial hloop ?_ ?_
        · rintro ⟨a, b⟩ ⟨aN, bN⟩ _ _ x ⟨ha, hb'⟩ _ hbody
          simp only at ha hb' hbody ⊢
          rw [beq_decodeN hwf ha dph]
          cases hat : (a == ph)
          · simp only [hat, Bool.false_eq_true, ite_false, epure_eq_ok] at hbody
            subst hbody; refine ⟨_, (), rfl, ?_, trivial⟩
            simp only [Bool.false_eq_true, ite_false] <;> rfl
          · simp only [hat, ite_true] at hbody
            obtain ⟨o, ho, hbody⟩ := ebind_eq_ok.1 hbody
            have hps := piSortTeleLenH_spec hwf b 0 o bN ho hb'
            simp only [Nat.add_zero, Option.map_id'] at hps
            subst hps
            cases hpn : bN.piSortTeleLen? with
            | none =>
              simp only [hpn, epure_eq_ok] at hbody
              subst hbody
              refine ⟨_, (), rfl, ?_, trivial⟩
              simp only [ite_true] <;> rfl
            | some n =>
              simp only [hpn] at hbody
              cases hni : ((List.map (fun x => x.numParams) tys).head?.getD 0 + r.numIndices == n)
              · simp only [hni, Bool.false_eq_true, ite_false] at hbody; cases hbody
              · simp only [hni, ite_true, epure_eq_ok] at hbody
                subst hbody
                refine ⟨_, (), rfl, ?_, trivial⟩
                simp only [ite_true, hni] <;> rfl
        · intro _ _; rfl
      · rfl
    · intro _ _
      exact ⟨_, rfl, _, rfl, hO⟩

end

end Ind

open Ind

theorem declLinkInd : DeclLinkInd := by
  intro tys cts rcs p s dh hr h
  simp only [declOfH, ebind_eq_ok] at h
  obtain ⟨⟨ctsH, nPd⟩, hv, h⟩ := h
  obtain ⟨v, hvF, ctsN, rfl, hpw⟩ := validate_link hr hv
  obtain ⟨x, hx, hdx⟩ := indBlock_link hr hpw h
  refine ⟨x, ?_, hdx⟩
  simp only [declOfF, hvF, eok_bind, hx] <;> rfl

end ConLecheX86.Link.Parse
