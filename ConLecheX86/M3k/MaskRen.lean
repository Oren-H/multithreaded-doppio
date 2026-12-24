-- Follows con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE) in part.
module

public import ConLecheX86.M3k.MaskTrace
public import ConLecheX86.M3k.ContextRen
import ConLeche.Verify.InstLevels

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLeche.Expr ConLecheX86.Model ConLecheX86.Names

mutual
/-- The value with other numbers of the variables. -/
def XV.ren (ρ : Nat → Nat) : XV → XV
  | .hole j => .hole j
  | .clo T V => .clo (Names.ren ρ T) (XV.renL ρ V)
/-- The same for a list. -/
def XV.renL (ρ : Nat → Nat) : List XV → List XV
  | [] => []
  | v :: V => v.ren ρ :: XV.renL ρ V
end

theorem renL_eq (ρ : Nat → Nat) : ∀ V : List XV, XV.renL ρ V = V.map (XV.ren ρ)
  | [] => rfl
  | v :: V => by rw [XV.renL, renL_eq ρ V]; rfl

theorem ren_clo (ρ : Nat → Nat) (T : Expr) (V : List XV) : (XV.clo T V).ren ρ = .clo (Names.ren ρ T) (V.map (XV.ren ρ)) := by
  rw [XV.ren, renL_eq]

theorem ren_get {ρ : Nat → Nat} {V : List XV} {i : Nat} {v : XV} (h : V[i]? = some v) : (V.map (XV.ren ρ))[i]? = some (v.ren ρ) := by
  rw [List.getElem?_map, h]; rfl

theorem ren_getC {ρ : Nat → Nat} {V W : List XV} {i : Nat} {T : Expr} (h : V[i]? = some (.clo T W)) :
    (V.map (XV.ren ρ))[i]? = some (.clo (Names.ren ρ T) (W.map (XV.ren ρ))) := by
  rw [ren_get h, ren_clo]

/-- With the other numbers the term stands under some number of binders. -/
def Sd (ρ : Nat → Nat) (e : Expr) : Prop := ∃ d, WScoped d (Names.ren ρ e)

/-- So does every term of the value. -/
inductive XV.Sd (ρ : Nat → Nat) : XV → Prop
  | hole {j : Nat} : XV.Sd ρ (.hole j)
  | clo {T : Expr} {V : List XV} : Link.Sd ρ T → (∀ v ∈ V, XV.Sd ρ v) → XV.Sd ρ (.clo T V)

variable {ρ : Nat → Nat} {env : Env}

theorem Sd.app {F B : Expr} (h : Sd ρ (.app F B)) : Sd ρ F ∧ Sd ρ B := by
  obtain ⟨d, h⟩ := h; simp only [Names.ren, WScoped] at h; exact ⟨⟨d, h.1⟩, ⟨d, h.2⟩⟩

theorem Sd.lam {F B : Expr} (h : Sd ρ (.lam F B)) : Sd ρ B := by
  obtain ⟨d, h⟩ := h; simp only [Names.ren, WScoped] at h; exact ⟨d, h.2⟩

theorem Sd.proj {sn : Name} {i : Nat} {F : Expr} (h : Sd ρ F) : Sd ρ (.proj sn i F) := by
  obtain ⟨d, h⟩ := h; exact ⟨d, by simp only [Names.ren, WScoped]; exact h⟩

theorem Sd.shut {e : Expr} (h : e.hasFvar = false) : Sd ρ e := ⟨0, by
  rw [ren_eq_self_of_not_hasFvar h]; exact WScoped.of_not_hasFvar h⟩

theorem HeadE.ren {H : Expr} (h : HeadE H) : HeadE (Names.ren ρ H) := by
  cases H <;> first | exact trivial | exact h

theorem HeadOf.ren {T H : Expr} {V : List XV} (h : HeadOf T V H) : HeadOf (Names.ren ρ T) (V.map (XV.ren ρ)) (Names.ren ρ H) := by
  induction h with
  | here h => exact .here h.ren
  | app _ ih => exact .app ih
  | var hi _ ih => exact .var (ren_getC hi) ih

theorem bounded_ren {T : Expr} {n : Nat} (h : T.looseBVarsBounded n = true) : (Names.ren ρ T).looseBVarsBounded n = true := by
  rw [looseBVarsBounded_ren]; exact h

theorem XV.Shut.ren {v : XV} (h : v.Shut) : (v.ren ρ).Shut := by
  induction h with
  | clo hT hn _ ih =>
    rw [ren_clo]
    refine .clo (bounded_ren hT) (by rw [List.length_map]; exact hn) fun v hv => ?_
    rw [← List.map_take] at hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact ih w hw

theorem shut_map {S : List XV} (h : ∀ v ∈ S, v.Shut) : ∀ v ∈ S.map (XV.ren ρ), v.Shut := fun v hv => by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv; exact (h w hw).ren

theorem RecSays.ren {H : Expr} {b : Bool} (h : RecSays env H b) : RecSays env (Names.ren ρ H) b := by
  obtain ⟨pw, h1, h2⟩ := h
  exact ⟨pw, (proofPW_ren _ _ H).trans h1, h2⟩

theorem Meets.ren {H : Expr} : ∀ {p : MPl}, Meets env H p → Meets env (Names.ren ρ H) p
  | .loop, _ => trivial
  | .new, h => RecSays.ren h
  | .field, h => RecSays.ren h

/-- **What `whnfCore` answers for a closed term goes with the numbers.** -/
theorem KeptW.ren (henv : EnvWF env) (hρ : ∀ {i j : Nat}, ρ i = ρ j → i = j) {e v : Expr} (h : KeptW env e v) (hs : Sd ρ e) :
    KeptW env (Names.ren ρ e) (Names.ren ρ v) ∧ Sd ρ v := by
  obtain ⟨⟨d, hd⟩, h⟩ := h
  obtain ⟨dr, hdr⟩ := hs
  have key : ∀ d', WScoped d' (Names.ren ρ e) → whnfCore .verified false env d' (Names.ren ρ e) = .ok (Names.ren ρ v) := fun d' hd' => by
    rw [whnfCore_ren henv (fun _ _ => hρ) (WScoped.of_wscopedB hd) hd', h d hd]; rfl
  exact ⟨⟨⟨dr, hdr.to_wscopedB⟩, fun d' hd' => key d' (WScoped.of_wscopedB hd')⟩, dr, whnfCore_WScoped henv (key dr hdr) hdr⟩

theorem Stands.ren (henv : EnvWF env) (hρ : ∀ {i j : Nat}, ρ i = ρ j → i = j) {T : Expr} {S : List XV} (hT : Sd ρ T) (h : Stands env T S) :
    Stands env (Names.ren ρ T) (S.map (XV.ren ρ)) := by
  cases h with
  | const hf hr => exact .const hf hr
  | fvar => exact .fvar
  | proj hF hK => exact .proj (bounded_ren hF) (hK.ren henv hρ hT).1
  | lam => exact .lam
  | forallE => exact .forallE
  | sort => exact .sort
  | lit => exact .lit

theorem ren_ne {S : List XV} (h : S ≠ []) : S.map (XV.ren ρ) ≠ [] := fun h' => h (List.map_eq_nil_iff.mp h')

theorem value_shut (henv : EnvWF env) {K : Name} {cv : ConstantVal} {v : Expr} {h : ReducibilityHint} (hf : env.find? K = some (.defnInfo cv v h))
    (us : List Level) : (v.instantiateLevelParams cv.levelParams us).hasFvar = false := by
  obtain ⟨-, -, -, -, h5, -⟩ := henv.consts _ (Env.find?_mem hf)
  rw [hasFvar_instantiateLevelParams]; exact (h5 cv v h rfl).1

theorem sd_headOf {T H : Expr} {V : List XV} (h : HeadOf T V H) : Sd ρ T → (∀ v ∈ V, XV.Sd ρ v) → Sd ρ H := by
  induction h with
  | here _ => exact fun h _ => h
  | app _ ih => exact fun h hV => ih h.app.1 hV
  | var hi _ ih =>
    intro _ hV
    cases hV _ (List.mem_of_getElem? hi) with
    | clo hT hW => exact ih hT hW

mutual
/-- **A trace goes with the numbers.** -/
theorem MT.ren {A : Nat → Prop} (henv : EnvWF env) (hρ : ∀ {i j : Nat}, ρ i = ρ j → i = j) : ∀ {p : MPl} {k : Nat} {T : Expr} {V S : List XV}, MT env A p k T V S → Sd ρ T →
    (∀ v ∈ V, XV.Sd ρ v) → (∀ v ∈ S, XV.Sd ρ v) → MT env A p k (Names.ren ρ T) (V.map (XV.ren ρ)) (S.map (XV.ren ρ))
  | _, _, _, _, _, .app h, hT, hV, hS => by
    have := MT.ren henv hρ h hT.app.1 hV (List.forall_mem_cons.mpr ⟨.clo hT.app.2 hV, hS⟩)
    rw [List.map_cons, ren_clo] at this
    exact .app this
  | _, _, _, _, _, .appShut hb h, hT, hV, hS => by
    have := MT.ren henv hρ h hT.app.1 hV (List.forall_mem_cons.mpr ⟨.clo hT.app.2 (fun _ h => nomatch h), hS⟩)
    rw [List.map_cons, ren_clo] at this
    exact .appShut (bounded_ren hb) this
  | _, _, _, _, _, .appVar hi h, hT, hV, hS =>
    .appVar (ren_get hi) (MT.ren henv hρ h hT.app.1 hV (List.forall_mem_cons.mpr ⟨hV _ (List.mem_of_getElem? hi), hS⟩))
  | _, _, _, _, _, .bvar hi h, _, hV, hS => by
    cases hV _ (List.mem_of_getElem? hi) with
    | clo hT hW => exact .bvar (ren_getC hi) (MT.ren henv hρ h hT hW hS)
  | _, _, _, _, _, .lam h, hT, hV, hS => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp hS
    exact .lam (MT.ren henv hρ h hT.lam (List.forall_mem_cons.mpr ⟨h1, hV⟩) h2)
  | _, _, _, _, _, .take hb hn h, hT, hV, hS => by
    have := MT.ren henv hρ h hT (fun v hv => hV v (List.mem_of_mem_take hv)) hS
    rw [List.map_take] at this
    exact .take (bounded_ren hb) (by rw [List.length_map]; exact hn) this
  | _, _, _, _, _, .shut h1 h2 h3, hT, _, _ => .shut (by rw [← ren_clo]; exact h1.ren) (shut_map h2) (h3.ren henv hρ hT)
  | _, _, _, _, _, .projVar hi hF h, _, hV, hS => by
    cases hV _ (List.mem_of_getElem? hi) with
    | clo hT' hW => exact .projVar (ren_getC hi) (bounded_ren hF) (MT.ren henv hρ h hT'.proj (fun _ h => nomatch h) hS)
  | _, _, _, _, _, .field hF hK hne hR h, hT, _, hS => by
    obtain ⟨k1, k2⟩ := hK.ren henv hρ hT
    exact .field (bounded_ren hF) k1 (fun he => hne (ren_injective hρ he)) (bounded_ren hR) (MT.ren henv hρ h k2 (fun _ h => nomatch h) hS)
  | _, _, _, _, _, .proof h1 h2 h3 h4 h5, hT, _, _ => .proof h1.ren (bounded_ren h2) (h3.ren henv hρ hT) (ren_ne h4) h5.ren
  | _, _, _, _, _, .stuck hF hK hm hn h, hT, _, hS => .stuck (bounded_ren hF) (hK.ren henv hρ hT).1 hm.ren (ren_ne hn) (MTs.ren henv hρ h hS)
  | _, _, _, _, _, .fvar hm hn h, _, _, hS => .fvar hm.ren (ren_ne hn) (MTs.ren henv hρ h hS)
  | _, _, _, _, _, .inert hf h1 h2 h3 hm hn h, _, _, hS => .inert hf h1 h2 h3 (hm.ren (ρ := ρ)) (ren_ne hn) (MTs.ren henv hρ h hS)
  | _, _, _, _, _, .regular hf hl h3 hm hn h, _, _, hS => .regular hf hl h3 (hm.ren (ρ := ρ)) (ren_ne hn) (MTs.ren henv hρ h hS)
  | _, _, _, _, _, .value hf hl h3 hm hn hb h, _, _, hS => by
    have hv := value_shut henv hf
    have := MT.ren henv hρ h (.shut (hv _)) (fun _ h => nomatch h) hS
    rw [ren_eq_self_of_not_hasFvar (hv _)] at this
    exact .value hf hl h3 (hm.ren (ρ := ρ)) (ren_ne hn) hb this
  | _, _, _, _, _, .projFn hf hl h3 hm ht hF hn h, _, _, hS => by
    obtain ⟨-, h2⟩ := List.forall_mem_append.mp hS
    obtain ⟨h4, h5⟩ := List.forall_mem_cons.mp h2
    cases h4 with
    | clo hT' _ =>
      rw [List.map_append, List.map_cons, ren_clo]
      exact .projFn hf hl h3 (hm.ren (ρ := ρ)) (by rw [List.length_map]; exact ht) (bounded_ren hF) (ren_ne hn) (MT.ren henv hρ h hT'.proj (fun _ h => nomatch h) h5)
theorem MTs.ren {A : Nat → Prop} (henv : EnvWF env) (hρ : ∀ {i j : Nat}, ρ i = ρ j → i = j) : ∀ {S : List XV}, MTs env A S → (∀ v ∈ S, XV.Sd ρ v) →
    MTs env A (S.map (XV.ren ρ))
  | _, .nil, _ => .nil
  | _, .hole h hs, hS => .hole h (MTs.ren henv hρ hs (List.forall_mem_cons.mp hS).2)
  | _, .shut h hs, hS => .shut h.ren (MTs.ren henv hρ hs (List.forall_mem_cons.mp hS).2)
  | _, .proof hh hr hs, hS => by
    rw [List.map_cons, ren_clo]
    exact .proof hh.ren hr.ren (MTs.ren henv hρ hs (List.forall_mem_cons.mp hS).2)
  | _, .place hh hr hk h hs, hS => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp hS
    cases h1 with
    | clo hT hV =>
      rw [List.map_cons, ren_clo]
      exact .place hh.ren hr.ren hk (MT.ren henv hρ h hT hV (fun _ h => nomatch h)) (MTs.ren henv hρ hs h2)
end

theorem MaskRow.ren (henv : EnvWF env) (hρ : ∀ {i j : Nat}, ρ i = ρ j → i = j) {W : Expr} {m : Nat} {r : List Nat} (h : MaskRow env W m r) (hs : Sd ρ W) :
    MaskRow env (Names.ren ρ W) m r where
  closed := bounded_ren h.closed
  lt := h.lt
  len := h.len
  trace := by
    obtain ⟨k, hk, ht⟩ := h.trace
    have := ht.ren henv hρ hs (fun _ h => nomatch h) fun v hv => by obtain ⟨j, -, rfl⟩ := List.mem_map.mp hv; exact .hole
    rw [List.map_map] at this
    exact ⟨k, hk, this⟩

/-- **A term with names, two contexts**: a row that is right for its term in the one is right for its term in the other. -/
theorem MaskRow.two (henv : EnvWF env) {ρ₁ ρ₂ : Nat → Nat} (h₁ : ∀ {i j : Nat}, ρ₁ i = ρ₁ j → i = j) (h₂ : ∀ {i j : Nat}, ρ₂ i = ρ₂ j → i = j) {n : Expr} {m : Nat} {r : List Nat}
    (h : MaskRow env (Names.ren ρ₁ n) m r) (hs₁ : Sd ρ₁ n) (hs₂ : Sd ρ₂ n) : MaskRow env (Names.ren ρ₂ n) m r := by
  obtain ⟨d₁, hs₁⟩ := hs₁
  obtain ⟨d₂, hs₂⟩ := hs₂
  have ha : Apart (fun k => ρ₂ (back ρ₁ (Occ n) k)) (Occ (Names.ren ρ₁ n)) := across_apart (fun _ _ => h₁) (fun _ _ => h₂)
  have he : Names.ren (fun k => ρ₂ (back ρ₁ (Occ n) k)) (Names.ren ρ₁ n) = Names.ren ρ₂ n := across (fun _ _ => h₁)
  have hg := widen_good (d := d₁) (dr := d₂) ha fun i hi _ => occ_low (by rw [he]; exact hs₂) i hi
  have hw := ren_widen (ρ := fun k => ρ₂ (back ρ₁ (Occ n) k)) (dr := d₂) (P := Occ (Names.ren ρ₁ n)) (fun _ h => h) hs₁
  rw [he] at hw
  have := h.ren henv (fun h => hg.inj h) ⟨d₂, by rw [hw]; exact hs₂⟩
  rwa [hw] at this

/-- **A kept word that is right under one context is right under every one.** -/
theorem MaskWordOK.ctx {P : Env} (henv : EnvWF P) {st : Store} (hwf : st.WF) {G : List Handle} {x : BitVec 64} {W : Expr} {d : Nat}
    (hW : (st.withCtx G).decodeE (x.toNat % 2 ^ 32) = some W) (hs : W.WScoped d) (h : MaskWordOK P (st.withCtx G) x) (G' : List Handle) : MaskWordOK P (st.withCtx G') x := by
  rcases h with h0 | ⟨W', hW', hr, hm⟩
  · exact .inl h0
  · rw [hW] at hW'; cases hW'
    obtain ⟨W₂, hW₂⟩ := decodeE_some hwf hW G'
    refine .inr ⟨W₂, hW₂, resT_ren hwf hW hW₂ hr, fun r hx hs₂ => ?_⟩
    obtain ⟨n, hn, rfl⟩ := decodeE_names hwf hW
    obtain ⟨n', hn', rfl⟩ := decodeE_names hwf hW₂
    obtain rfl := Option.some.inj (hn.symm.trans hn')
    exact (hm r hx ⟨d, hs⟩).two henv (fun h => phi_inj G h) (fun h => phi_inj G' h) ⟨d, hs⟩ hs₂

end ConLecheX86.Link
