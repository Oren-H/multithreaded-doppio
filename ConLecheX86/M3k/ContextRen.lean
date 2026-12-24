module

public import ConLecheX86.M1.LinkHC
public import ConLecheX86.M2.Resolves
public import ConLecheX86.M3k.Model
public import ConLecheX86.Names.RenMain

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLeche.Expr ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Names

/-! ## The renaming between the terms of a node under two contexts -/

def phi (G : List Handle) (n : Nat) : Nat :=
  if n < 2 ^ 29 then numIn G 0 n
  else if (n - 2 ^ 29) % 2 = 0 then
    if n = 2 ^ 29 then 2 ^ 29 + G.length else numIn G ((n - 2 ^ 29) / 2) (2 ^ 29)
  else 2 ^ 29 + (G.length + (2 * (2 ^ 29 + n) + 1))

theorem phi_numIn (G : List Handle) {h idx : Nat} (h0 : 0 < h) : phi G (numIn [] h idx) = numIn G h idx := by
  by_cases hi : idx < 2 ^ 29
  · rw [numIn_nil hi]
    unfold phi
    rw [ite_eq_left hi, numIn_plain hi]
  · have e : numIn [] h idx = 2 ^ 29 + 2 * h := by simp [numIn, hi]
    rw [e]
    unfold phi
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), show (2 ^ 29 + 2 * h - 2 ^ 29) / 2 = h by omega]
    simp only [numIn, hi, ite_false, Nat.lt_irrefl]

/-- A named variable's number: its place, or a number behind all places that is even over them. -/
theorem numIn_named (G : List Handle) (h : Nat) {i : Nat} (hi : ¬ i < 2 ^ 29) :
    (∃ p, G.idxOf? h = some p ∧ numIn G h i = p ∧ p < G.length ∧ G[p]?.getD 0 = h ∧ ∀ q, q < p → G[q]?.getD 0 ≠ h ∨ h = 0) ∨
      numIn G h i = 2 ^ 29 + (G.length + 2 * h) := by
  cases hp : G.idxOf? h with
  | none => right; simp only [numIn, hi, ite_false, hp]
  | some p =>
    left
    refine ⟨p, rfl, by simp only [numIn, hi, ite_false, hp], ?_⟩
    rw [List.idxOf?_eq_some_iff] at hp
    obtain ⟨hlt, hx, hq⟩ := hp
    refine ⟨hlt, by rw [List.getElem?_eq_getElem hlt, Option.getD_some]; simpa using hx, fun q hqp => ?_⟩
    left
    rw [List.getElem?_eq_getElem (Nat.lt_trans hqp hlt), Option.getD_some]
    simpa using hq q hqp

/-- A plain variable's number: itself at a free place, else a number behind all places that is odd over them. -/
theorem numIn_low (G : List Handle) (h : Nat) {i : Nat} (hi : i < 2 ^ 29) :
    (G[i]?.getD 0 = 0 ∧ numIn G h i = i) ∨ (G[i]?.getD 0 ≠ 0 ∧ numIn G h i = 2 ^ 29 + (G.length + (2 * i + 1))) := by
  by_cases h0 : G[i]?.getD 0 = 0
  · left; exact ⟨h0, by simp only [numIn, hi, ite_true, h0]⟩
  · right; exact ⟨h0, by simp only [numIn, hi, ite_true, h0, ite_false]⟩

/-- **`phi G` is one to one.** -/
theorem phi_inj (G : List Handle) {i j : Nat} (h : phi G i = phi G j) : i = j := by
  have kind : ∀ n, (n < 2 ^ 29 ∧ phi G n = numIn G 1 n) ∨
      (∃ k, 0 < k ∧ n = 2 ^ 29 + 2 * k ∧ phi G n = numIn G k (2 ^ 29)) ∨ (n = 2 ^ 29 ∧ phi G n = 2 ^ 29 + G.length) ∨
      (2 ^ 29 < n ∧ phi G n = 2 ^ 29 + (G.length + (2 * (2 ^ 29 + n) + 1))) := by
    intro n
    unfold phi
    by_cases h1 : n < 2 ^ 29
    · left; rw [ite_eq_left h1]; exact ⟨h1, numIn_plain h1⟩
    · right
      by_cases h2 : (n - 2 ^ 29) % 2 = 0
      · by_cases h3 : n = 2 ^ 29
        · right; left; rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3]; exact ⟨h3, rfl⟩
        · left; rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3]; exact ⟨(n - 2 ^ 29) / 2, by omega, by omega, rfl⟩
      · right; right; rw [ite_eq_right h1, ite_eq_right h2]; exact ⟨by omega, rfl⟩
  have low := fun n hn => numIn_low G 1 (i := n) hn
  have nam := fun k => numIn_named G k (i := 2 ^ 29) (Nat.lt_irrefl _)
  rcases kind i with ⟨a1, a2⟩ | ⟨k, a0, a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases kind j with ⟨b1, b2⟩ | ⟨m, b0, b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> rw [a2, b2] at h
  · rcases numIn_inj (by omega) (by omega) h with h | h <;> omega
  · rcases numIn_inj (by omega) b0 h with h | h <;> omega
  · rcases low i a1 with x | x <;> omega
  · rcases low i a1 with x | x <;> omega
  · rcases numIn_inj a0 (by omega) h with h | h <;> omega
  · rcases numIn_inj a0 b0 h with h | h <;> omega
  · rcases nam k with ⟨p, -, x, y, -⟩ | x <;> omega
  · rcases nam k with ⟨p, -, x, y, -⟩ | x <;> omega
  · rcases low j b1 with x | x <;> omega
  · rcases nam m with ⟨p, -, x, y, -⟩ | x <;> omega
  · omega
  · omega
  · rcases low j b1 with x | x <;> omega
  · rcases nam m with ⟨p, -, x, y, -⟩ | x <;> omega
  · omega
  · omega

theorem phi_apart (G : List Handle) (P : Nat → Prop) : Apart (phi G) P := fun _ _ h => phi_inj G h

/-! ## Decoding under a context -/

section Decode
variable {st : Store}

theorem decodeN_withCtx (G : List Handle) (h : Handle) : (st.withCtx G).decodeN h = st.decodeN h := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    rw [decodeN.eq_def, decodeN.eq_def st, show (st.withCtx G).viewN? h = st.viewN? h from rfl]
    cases st.viewN? h with
    | none => rfl
    | some v =>
      cases v with
      | anonymous => rfl
      | str p x =>
        dsimp only
        split
        case isFalse => rfl
        rename_i hp; rw [ih _ hp]; rfl
      | num p k =>
        dsimp only
        split
        case isFalse => rfl
        rename_i hp; rw [ih _ hp]

theorem decodeL_withCtx (G : List Handle) (h : Handle) : (st.withCtx G).decodeL h = st.decodeL h := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    rw [decodeL.eq_def, decodeL.eq_def st, show (st.withCtx G).viewL? h = st.viewL? h from rfl]
    cases st.viewL? h with
    | none => rfl
    | some v =>
      cases v with
      | zero => rfl
      | succ u =>
        dsimp only
        split
        case isFalse => rfl
        rename_i hu; rw [ih _ hu]
      | max u v =>
        dsimp only
        split
        case isFalse => rfl
        split
        case isFalse => rfl
        rename_i hu hv; rw [ih _ hu, ih _ hv]
      | imax u v =>
        dsimp only
        split
        case isFalse => rfl
        split
        case isFalse => rfl
        rename_i hu hv; rw [ih _ hu, ih _ hv]
      | param n => dsimp only; rw [decodeN_withCtx]

theorem decodeLList_withCtx (G : List Handle) : ∀ us : List Handle, (st.withCtx G).decodeLList us = st.decodeLList us
  | [] => rfl
  | u :: us => by rw [decodeLList, decodeLList, decodeL_withCtx, decodeLList_withCtx G us]

theorem decodeLs_withCtx (G : List Handle) (h : Handle) : (st.withCtx G).decodeLs h = st.decodeLs h := by
  rw [decodeLs, decodeLs, show (st.withCtx G).viewLs? h = st.viewLs? h from rfl]
  cases st.viewLs? h with
  | none => rfl
  | some us => dsimp only; rw [decodeLList_withCtx]

theorem pos_of_viewE (hwf : st.WF) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) : 0 < h := by
  obtain ⟨ent, he, -⟩ : ∃ ent, st.nodes[h]? = some ent ∧ True := by
    unfold viewE? node? at hv
    cases hn : st.nodes[h]? with
    | none => simp [hn] at hv
    | some ent => exact ⟨ent, rfl, trivial⟩
  exact (hwf.span h ent he).1

theorem decodeE_ren (hwf : st.WF) (G : List Handle) (h : Handle) :
    (st.withCtx G).decodeE h = ((st.withCtx []).decodeE h).map (ren (phi G)) := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    rw [decodeE.eq_def, decodeE.eq_def (st.withCtx []), show (st.withCtx G).viewE? h = st.viewE? h from rfl,
      show (st.withCtx []).viewE? h = st.viewE? h from rfl]
    cases hv : st.viewE? h with
    | none => rfl
    | some v =>
      have h0 := pos_of_viewE hwf hv
      cases v with
      | bvar i => rfl
      | fvar idx ty =>
        dsimp only
        split
        case isFalse => rfl
        rename_i ht
        rw [ih _ ht, Option.map_map, Option.map_map]
        congr 1
        funext e
        simp only [Function.comp, ren, withCtx_ctx, phi_numIn G h0]
      | sort u =>
        dsimp only
        rw [decodeL_withCtx, decodeL_withCtx]
        cases below h u (st.decodeL u) <;> rfl
      | const n us =>
        dsimp only
        rw [decodeN_withCtx, decodeN_withCtx, decodeLs_withCtx, decodeLs_withCtx]
        cases below h n (st.decodeN n) <;> cases below h us (st.decodeLs us) <;> rfl
      | app f a =>
        dsimp only
        split
        case isFalse => rfl
        split
        case isFalse => rfl
        rename_i h1 h2
        rw [ih _ h1, ih _ h2]
        cases (st.withCtx []).decodeE f <;> cases (st.withCtx []).decodeE a <;> rfl
      | lam ty b =>
        dsimp only
        split
        case isFalse => rfl
        split
        case isFalse => rfl
        rename_i h1 h2
        rw [ih _ h1, ih _ h2]
        cases (st.withCtx []).decodeE ty <;> cases (st.withCtx []).decodeE b <;> rfl
      | forallE ty b =>
        dsimp only
        split
        case isFalse => rfl
        split
        case isFalse => rfl
        rename_i h1 h2
        rw [ih _ h1, ih _ h2]
        cases (st.withCtx []).decodeE ty <;> cases (st.withCtx []).decodeE b <;> rfl
      | letE ty v b =>
        dsimp only
        split
        case isFalse => rfl
        split
        case isFalse => rfl
        split
        case isFalse => rfl
        rename_i h1 h2 h3
        rw [ih _ h1, ih _ h2, ih _ h3]
        cases (st.withCtx []).decodeE ty <;> cases (st.withCtx []).decodeE v <;> cases (st.withCtx []).decodeE b <;> rfl
      | natLit v => rfl
      | strLit x =>
        dsimp only
        split
        · show Option.map _ (below h x (st.decodeS x)) = Option.map _ (Option.map _ (below h x (st.decodeS x)))
          cases below h x (st.decodeS x) <;> rfl
        · show Option.map _ (below h _ (st.decodeB _)) = Option.map _ (Option.map _ (below h _ (st.decodeB _)))
          cases below h (x - byteMark) (st.decodeB (x - byteMark)) <;> rfl
      | proj sn i e =>
        dsimp only
        split
        case isFalse => rfl
        rename_i h1
        rw [ih _ h1, decodeN_withCtx, decodeN_withCtx]
        cases below h sn (st.decodeN sn) <;> cases (st.withCtx []).decodeE e <;> rfl

/-- The term with names behind a term under `G`. -/
theorem decodeE_names (hwf : st.WF) {G : List Handle} {h : Handle} {e : Expr} (hd : (st.withCtx G).decodeE h = some e) :
    ∃ n, (st.withCtx []).decodeE h = some n ∧ ren (phi G) n = e := by
  rw [decodeE_ren hwf] at hd
  exact Option.map_eq_some_iff.1 hd

/-- A node that has a term under one context has one under every other. -/
theorem decodeE_some (hwf : st.WF) {G : List Handle} {h : Handle} {e : Expr} (hd : (st.withCtx G).decodeE h = some e) (G' : List Handle) :
    ∃ e', (st.withCtx G').decodeE h = some e' := by
  obtain ⟨n, hn, -⟩ := decodeE_names hwf hd
  exact ⟨_, by rw [decodeE_ren hwf, hn]; rfl⟩

/-! ## (4) Terms without variables, constants, kept instantiations -/

/-- **A term without variables is the same under every context.** -/
theorem decode_closed (hwf : st.WF) {G : List Handle} {h : Handle} {e : Expr} (hd : (st.withCtx G).decodeE h = some e)
    (hf : e.hasFvar = false) (G' : List Handle) : (st.withCtx G').decodeE h = some e := by
  obtain ⟨n, hn, rfl⟩ := decodeE_names hwf hd
  rw [hasFvar_ren] at hf
  rw [decodeE_ren hwf, hn, Option.map_some, ren_eq_self_of_not_hasFvar hf, ren_eq_self_of_not_hasFvar hf]

theorem hasFvar_withCtx (hwf : st.WF) {G G' : List Handle} {h : Handle} {e e' : Expr} (hd : (st.withCtx G).decodeE h = some e)
    (hd' : (st.withCtx G').decodeE h = some e') : e'.hasFvar = e.hasFvar := by
  obtain ⟨n, hn, rfl⟩ := decodeE_names hwf hd
  obtain ⟨n', hn', rfl⟩ := decodeE_names hwf hd'
  obtain rfl := Option.some.inj (hn.symm.trans hn')
  rw [hasFvar_ren, hasFvar_ren]

theorem resolves_ren {env : Env} {ρ : Nat → Nat} : ∀ e : Expr, resolves env (ren ρ e) = resolves env e := by
  intro e
  induction e with
  | lit l => rfl
  | bvar i => rfl
  | sort u => rfl
  | const n us => rfl
  | _ => simp_all [ren, resolves]

/-- The constants of a term do not depend on the context. -/
theorem resT_ren (hwf : st.WF) {P : Env} {G G' : List Handle} {h : Handle} {e e' : Expr} (hd : (st.withCtx G).decodeE h = some e)
    (hd' : (st.withCtx G').decodeE h = some e') (hr : ResT P e) : ResT P e' := by
  obtain ⟨n, hn, rfl⟩ := decodeE_names hwf hd
  obtain ⟨n', hn', rfl⟩ := decodeE_names hwf hd'
  obtain rfl := Option.some.inj (hn.symm.trans hn')
  exact (resolves_ren n).trans ((resolves_ren n).symm.trans hr)

theorem mapM_ren {f g : Handle → Option Expr} {ρ : Nat → Nat} (h : ∀ x, g x = (f x).map (ren ρ)) :
    ∀ l : List Handle, l.mapM g = (l.mapM f).map (List.map (ren ρ)) := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, List.mapM_cons, h, ih]
    cases f a <;> cases l.mapM f <;> rfl

theorem decodeList_ren (hwf : st.WF) (G : List Handle) (vs : List Handle) :
    (st.withCtx G).decodeList vs = ((st.withCtx []).decodeList vs).map (List.map (ren (phi G))) :=
  mapM_ren (decodeE_ren hwf G) vs

/-- **A kept instantiation holds under every context.** -/
theorem keptInst (hwf : st.WF) {G : List Handle} {k r : Handle} {vs : List Handle} {c : Nat} {e : Expr} {es : List Expr}
    (hk : (st.withCtx G).decodeE k = some e) (hv : (st.withCtx G).decodeList vs = some es)
    (hr : (st.withCtx G).decodeE r = some (e.instantiateList es c)) (G' : List Handle) :
    ∃ e' es', (st.withCtx G').decodeE k = some e' ∧ (st.withCtx G').decodeList vs = some es' ∧
      (st.withCtx G').decodeE r = some (e'.instantiateList es' c) := by
  obtain ⟨n, hn, rfl⟩ := decodeE_names hwf hk
  obtain ⟨m, hm, e2⟩ := decodeE_names hwf hr
  rw [decodeList_ren hwf] at hv
  obtain ⟨ns, hns, rfl⟩ := Option.map_eq_some_iff.1 hv
  rw [← ren_instantiateList] at e2
  obtain rfl := ren_injective (phi_inj G) e2
  exact ⟨ren (phi G') n, ns.map (ren (phi G')), by rw [decodeE_ren hwf, hn]; rfl, by rw [decodeList_ren hwf, hns]; rfl,
    by rw [decodeE_ren hwf, hm, ← ren_instantiateList]; rfl⟩

/-! ## (5) What is read of the context -/

/-- **Only the places below a term's depth are read.** -/
theorem decode_agree (hwf : st.WF) {G G' : List Handle} {d : Nat} (hd : d ≤ 2 ^ 29) (ha : ∀ p, p < d → G'[p]?.getD 0 = G[p]?.getD 0)
    {h : Handle} {e : Expr} (he : (st.withCtx G).decodeE h = some e) (hw : WScoped d e) : (st.withCtx G').decodeE h = some e := by
  obtain ⟨n, hn, rfl⟩ := decodeE_names hwf he
  rw [decodeE_ren hwf, hn, Option.map_some, Option.some.injEq]
  refine ren_congr fun l hl => ?_
  have hlt : phi G l.1 < d := occ_low hw l.1 ⟨l, hl, rfl⟩
  generalize l.1 = i at hlt ⊢
  unfold phi at hlt ⊢
  by_cases h1 : i < 2 ^ 29
  · rw [ite_eq_left h1] at hlt ⊢
    rw [ite_eq_left h1]
    rcases numIn_low G 0 h1 with ⟨x, y⟩ | ⟨-, y⟩
    · rw [y] at hlt
      rw [y]
      rcases numIn_low G' 0 h1 with ⟨-, z⟩ | ⟨x', -⟩
      · exact z
      · exact absurd ((ha i hlt).trans x) x'
    · omega
  · rw [ite_eq_right h1] at hlt ⊢
    rw [ite_eq_right h1]
    by_cases h2 : (i - 2 ^ 29) % 2 = 0
    · rw [ite_eq_left h2] at hlt ⊢
      rw [ite_eq_left h2]
      by_cases h3 : i = 2 ^ 29
      · rw [ite_eq_left h3] at hlt; omega
      · rw [ite_eq_right h3] at hlt ⊢
        rw [ite_eq_right h3]
        have hk : (i - 2 ^ 29) / 2 ≠ 0 := by omega
        generalize (i - 2 ^ 29) / 2 = k at hk hlt ⊢
        rcases numIn_named G k (i := 2 ^ 29) (Nat.lt_irrefl _) with ⟨p, -, y, hp, hx, hq⟩ | y
        · rw [y] at hlt ⊢
          have hx' : G'[p]?.getD 0 = k := (ha p hlt).trans hx
          have hp' : p < G'.length := by
            refine Nat.lt_of_not_le fun hle => hk ?_
            rw [← hx', List.getElem?_eq_none hle]; rfl
          have hi : G'.idxOf? k = some p := by
            rw [List.idxOf?_eq_some_iff]
            refine ⟨hp', ?_, fun q hqp => ?_⟩
            · rw [List.getElem?_eq_getElem hp', Option.getD_some] at hx'
              simpa using hx'
            · have h5 := (hq q hqp).resolve_right hk
              rw [← ha q (Nat.lt_trans hqp hlt), List.getElem?_eq_getElem (Nat.lt_trans hqp hp'), Option.getD_some] at h5
              simpa using h5
          simp only [numIn, Nat.lt_irrefl, ite_false, hi]
        · omega
    · rw [ite_eq_right h2] at hlt; omega

end Decode

/-! ## (2), (3) Kept answers -/

/-- con-leche's pure entry point of a unary memo slot, at `.verified` and the tower's flag. -/
def _root_.ConLecheX86.Model.Slot.op (eager : Bool) (env : Env) : Slot → Nat → Expr → CheckM Expr
  | .whnfCore => fun d e => whnfCore .verified eager env d e
  | .whnfCoreCheap => fun d e => whnfCore .verified eager env d e true
  | .whnf => whnf .verified eager env
  | .infer => inferTypeCore .verified eager env
  | .inferIO => inferTypeIO .verified eager env

section Kept
variable {st : Store} {env : Env} {eager : Bool}

/-- One answer with names for both contexts, for every slot. -/
theorem slot_two_op (henv : EnvWF env) (sl : Slot) {ρ₁ ρ₂ : Nat → Nat} {d₁ d₂ : Nat} {n : Expr} (h₁ : Apart ρ₁ (Occ n)) (h₂ : Apart ρ₂ (Occ n))
    (hw₁ : WScoped d₁ (ren ρ₁ n)) (hw₂ : WScoped d₂ (ren ρ₂ n)) :
    ∃ x : CheckM Expr, (∀ t, x = .ok t → ∀ i, Occ t i → Occ n i) ∧
      sl.op eager env d₁ (ren ρ₁ n) = x.map (ren ρ₁) ∧ sl.op eager env d₂ (ren ρ₂ n) = x.map (ren ρ₂) := by
  cases sl with
  | whnfCore => exact whnfCore_two henv h₁ h₂ hw₁ hw₂
  | whnfCoreCheap => exact whnfCore_two henv h₁ h₂ hw₁ hw₂
  | whnf => exact whnf_two henv h₁ h₂ hw₁ hw₂
  | infer => exact inferTypeCore_two henv h₁ h₂ hw₁ hw₂
  | inferIO => exact inferTypeIO_two henv h₁ h₂ hw₁ hw₂

/-- **(2) A kept answer of a slot is con-leche's answer under every context, at every depth where the key is well scoped.** -/
theorem keptU (hwf : st.WF) (henv : EnvWF env) (sl : Slot) {k v : Handle} {a b : Expr} {G : List Handle} {d : Nat}
    (hk : (st.withCtx G).decodeE k = some a) (hv : (st.withCtx G).decodeE v = some b) (hw : WScoped d a)
    (hop : sl.op eager env d a = .ok b) (G' : List Handle) :
    ∃ a' b', (st.withCtx G').decodeE k = some a' ∧ (st.withCtx G').decodeE v = some b' ∧ (∀ P, ResT P a → ResT P a') ∧
      ∀ d', wscopedB d' a' = true → sl.op eager env d' a' = .ok b' := by
  obtain ⟨n, hn, rfl⟩ := decodeE_names hwf hk
  obtain ⟨m, hm, rfl⟩ := decodeE_names hwf hv
  refine ⟨ren (phi G') n, ren (phi G') m, by rw [decodeE_ren hwf, hn]; rfl, by rw [decodeE_ren hwf, hm]; rfl,
    fun P hr => (resolves_ren n).trans ((resolves_ren n).symm.trans hr), fun d' hw' => ?_⟩
  obtain ⟨x, -, e1, e2⟩ := slot_two_op (eager := eager) henv sl (fun _ _ => phi_inj G) (fun _ _ => phi_inj G') hw (WScoped.of_wscopedB hw')
  rw [hop] at e1
  cases x with
  | error err => exact nomatch e1
  | ok t =>
    obtain rfl : m = t := ren_injective (phi_inj G) (Except.ok.inj e1)
    exact e2

/-- **(3) A kept comparison, yes or no, is con-leche's under every context.** -/
theorem keptB (hwf : st.WF) (henv : EnvWF env) {i j : Handle} {ea eb : Expr} {r : Bool} {G : List Handle} {d : Nat}
    (hi : (st.withCtx G).decodeE i = some ea) (hj : (st.withCtx G).decodeE j = some eb) (hwa : WScoped d ea) (hwb : WScoped d eb)
    (hop : isDefEqCore .verified eager env d ea eb = .ok r) (G' : List Handle) :
    ∃ a' b', (st.withCtx G').decodeE i = some a' ∧ (st.withCtx G').decodeE j = some b' ∧ (∀ P, ResT P ea → ResT P a') ∧
      (∀ P, ResT P eb → ResT P b') ∧
      ∀ d', wscopedB d' a' = true → wscopedB d' b' = true → isDefEqCore .verified eager env d' a' b' = .ok r := by
  obtain ⟨n, hn, rfl⟩ := decodeE_names hwf hi
  obtain ⟨m, hm, rfl⟩ := decodeE_names hwf hj
  refine ⟨ren (phi G') n, ren (phi G') m, by rw [decodeE_ren hwf, hn]; rfl, by rw [decodeE_ren hwf, hm]; rfl,
    fun P hr => (resolves_ren n).trans ((resolves_ren n).symm.trans hr), fun P hr => (resolves_ren m).trans ((resolves_ren m).symm.trans hr),
    fun d' ha hb => ?_⟩
  exact (isDefEqCore_two henv (fun _ _ => phi_inj G) (fun _ _ => phi_inj G') hwa hwb (WScoped.of_wscopedB ha) (WScoped.of_wscopedB hb)).symm.trans hop

end Kept

end ConLecheX86.Link
