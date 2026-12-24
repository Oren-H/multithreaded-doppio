module

public import ConLecheX86.M2.ExtKeep
public import ConLecheX86.M3k.MaskTrace
import ConLeche.Verify.EnvExt.Reads
import ConLeche.Verify.InstLevels

public section

namespace ConLecheX86.Link

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Link.Kept

variable {P P' : Env}

/-- The constants of the value stand in `P`, its environment's too. -/
inductive XV.Res (P : Env) : XV → Prop
  | hole {j : Nat} : XV.Res P (.hole j)
  | clo {T : Expr} {V : List XV} : ResT P T → (∀ v ∈ V, XV.Res P v) → XV.Res P (.clo T V)

theorem res_const {K : Name} {us : List Level} (h : ResT P (.const K us)) : (P.find? K).isSome = true := by
  simpa only [ResT, resolves] using h

theorem find_of {K : Name} {ci : ConstantInfo} (hx : EnvExtT P P') (h : P.find? K = some ci) : P'.find? K = some ci := hx.find K ci h

theorem KeptW.ext {e v : Expr} (hx : EnvExtT P P') (he : ResT P e) (h : KeptW P e v) : KeptW P' e v ∧ ResT P v := by
  have K := knot_extT .verified hx false
  obtain ⟨⟨d, hd⟩, h⟩ := h
  refine ⟨⟨⟨d, hd⟩, fun d' hd' => ?_⟩, ?_⟩
  · have := (K.whnfCore false d' he).1
    exact (show whnfCore .verified false P' d' e = whnfCore .verified false P d' e by simpa [pureFns] using this).trans (h d' hd')
  · exact (K.whnfCore false d he).2 v (h d hd)

theorem RecSays.ext {H : Expr} {b : Bool} (hx : EnvExtT P P') (hH : ResT P H) (h : RecSays P H b) : RecSays P' H b := by
  obtain ⟨pw, h1, h2⟩ := h
  exact ⟨pw, (ExtT.proofPW_ext hx hH).trans h1, h2⟩

theorem Meets.ext {H : Expr} (hx : EnvExtT P P') (hH : ResT P H) : ∀ {p : MPl}, Meets P H p → Meets P' H p
  | .loop, _ => trivial
  | .new, h => RecSays.ext hx hH h
  | .field, h => RecSays.ext hx hH h

theorem Stands.ext {T : Expr} {S : List XV} (hx : EnvExtT P P') (hT : ResT P T) (h : Stands P T S) : Stands P' T S := by
  cases h with
  | const hf hr => exact .const (find_of hx hf) hr
  | fvar => exact .fvar
  | proj hF hK => exact .proj hF (hK.ext hx hT).1
  | lam => exact .lam
  | forallE => exact .forallE
  | sort => exact .sort
  | lit => exact .lit

theorem res_stored (hx : EnvExtT P P') {K : Name} {cv : ConstantVal} {v : Expr} {h : ReducibilityHint} (hf : P.find? K = some (.defnInfo cv v h)) : ResT P v := by
  obtain ⟨-, -, -, -, h5, -⟩ := hx.facts.wf.consts _ (Env.find?_mem hf)
  exact (h5 cv v h rfl).2.2.1

/-- The structure's name of a projection function stands in `P` with its value. -/
theorem res_lams {sn : Name} {i : Nat} {e : Expr} : ∀ ts : List Expr, ResT P (lamsE ts (.proj sn i e)) → (P.find? sn).isSome = true
  | [], h => by
    have h' : ResT P (.proj sn i e) := h
    simp only [ResT, resolves, Bool.and_eq_true] at h'; exact h'.1
  | t :: ts, h => by
    have h' : ResT P (.lam t (lamsE ts (.proj sn i e))) := h
    simp only [ResT, resolves, Bool.and_eq_true] at h'; exact res_lams ts h'.2

/-- A stored definition's value at levels stands in `P`. -/
theorem res_value (hx : EnvExtT P P') {K : Name} {cv : ConstantVal} {v : Expr} {h : ReducibilityHint} (hf : P.find? K = some (.defnInfo cv v h))
    (us : List Level) : ResT P (v.instantiateLevelParams cv.levelParams us) := by
  exact ExtT.res_inst _ _ (res_stored hx hf)

theorem res_headOf {T H : Expr} {V : List XV} (h : HeadOf T V H) : ResT P T → (∀ v ∈ V, XV.Res P v) → ResT P H := by
  induction h with
  | here _ => exact fun h _ => h
  | app _ ih =>
    intro h hV
    simp only [ResT, resolves, Bool.and_eq_true] at h
    exact ih h.1 hV
  | var hi _ ih =>
    intro _ hV
    cases hV _ (List.mem_of_getElem? hi) with
    | clo hT hW => exact ih hT hW

mutual
/-- **A trace stays one over a later environment.** -/
theorem MT.ext {A : Nat → Prop} (hx : EnvExtT P P') : ∀ {p : MPl} {k : Nat} {T : Expr} {V S : List XV}, MT P A p k T V S → ResT P T → (∀ v ∈ V, XV.Res P v) →
    (∀ v ∈ S, XV.Res P v) → MT P' A p k T V S
  | _, _, _, _, _, .app h, hT, hV, hS => by
    simp only [ResT, resolves, Bool.and_eq_true] at hT
    exact .app (MT.ext hx h hT.1 hV (List.forall_mem_cons.mpr ⟨.clo hT.2 hV, hS⟩))
  | _, _, _, _, _, .appShut hb h, hT, hV, hS => by
    simp only [ResT, resolves, Bool.and_eq_true] at hT
    exact .appShut hb (MT.ext hx h hT.1 hV (List.forall_mem_cons.mpr ⟨.clo hT.2 (fun _ h => nomatch h), hS⟩))
  | _, _, _, _, _, .appVar hi h, hT, hV, hS => by
    simp only [ResT, resolves, Bool.and_eq_true] at hT
    exact .appVar hi (MT.ext hx h hT.1 hV (List.forall_mem_cons.mpr ⟨hV _ (List.mem_of_getElem? hi), hS⟩))
  | _, _, _, _, _, .bvar hi h, _, hV, hS => by
    cases hV _ (List.mem_of_getElem? hi) with
    | clo hT hW => exact .bvar hi (MT.ext hx h hT hW hS)
  | _, _, _, _, _, .lam h, hT, hV, hS => by
    simp only [ResT, resolves, Bool.and_eq_true] at hT
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp hS
    exact .lam (MT.ext hx h hT.2 (List.forall_mem_cons.mpr ⟨h1, hV⟩) h2)
  | _, _, _, _, _, .take hb hn h, hT, hV, hS => .take hb hn (MT.ext hx h hT (fun v hv => hV v (List.mem_of_mem_take hv)) hS)
  | _, _, _, _, _, .shut h1 h2 h3, hT, _, _ => .shut h1 h2 (h3.ext hx hT)
  | _, _, _, _, _, .projVar hi hF h, hT, hV, hS => by
    simp only [ResT, resolves, Bool.and_eq_true] at hT
    cases hV _ (List.mem_of_getElem? hi) with
    | clo hT' hW => exact .projVar hi hF (MT.ext hx h (by simp only [ResT, resolves, Bool.and_eq_true]; exact ⟨hT.1, hT'⟩) (fun _ h => nomatch h) hS)
  | _, _, _, _, _, .field hF hK hne hR h, hT, _, hS => by
    obtain ⟨k1, k2⟩ := hK.ext hx hT
    exact .field hF k1 hne hR (MT.ext hx h k2 (fun _ h => nomatch h) hS)
  | _, _, _, _, _, .proof h1 h2 h3 h4 h5, hT, _, _ => .proof h1 h2 (h3.ext hx hT) h4 (h5.ext hx hT)
  | _, _, _, _, _, .stuck hF hK hm hn h, hT, _, hS => .stuck hF (hK.ext hx hT).1 (hm.ext hx hT) hn (MTs.ext hx h hS)
  | _, _, _, _, _, .fvar hm hn h, hT, _, hS => .fvar (hm.ext hx hT) hn (MTs.ext hx h hS)
  | _, _, _, _, _, .inert hf h1 h2 h3 hm hn h, hT, _, hS => .inert (find_of hx hf) h1 h2 h3 (hm.ext hx hT) hn (MTs.ext hx h hS)
  | _, _, _, _, _, .regular hf hl h3 hm hn h, hT, _, hS => .regular (find_of hx hf) hl h3 (hm.ext hx hT) hn (MTs.ext hx h hS)
  | _, _, _, _, _, .value hf hl h3 hm hn hb h, hT, _, hS =>
    .value (find_of hx hf) hl h3 (hm.ext hx hT) hn hb (MT.ext hx h (res_value hx hf _) (fun _ h => nomatch h) hS)
  | _, _, _, _, _, .projFn (ts := ts) (i := i) (sn := sn) hf hl h3 hm ht hF hn h, hT, _, hS => by
    obtain ⟨-, h2⟩ := List.forall_mem_append.mp hS
    obtain ⟨h4, h5⟩ := List.forall_mem_cons.mp h2
    have hv := res_lams ts (res_stored hx hf)
    cases h4 with
    | clo hT' _ =>
      exact .projFn (find_of hx hf) hl h3 (hm.ext hx hT) ht hF hn (MT.ext hx h (by simp only [ResT, resolves, Bool.and_eq_true]; exact ⟨hv, hT'⟩) (fun _ h => nomatch h) h5)
theorem MTs.ext {A : Nat → Prop} (hx : EnvExtT P P') : ∀ {S : List XV}, MTs P A S → (∀ v ∈ S, XV.Res P v) → MTs P' A S
  | _, .nil, _ => .nil
  | _, .hole h hs, hS => .hole h (MTs.ext hx hs (List.forall_mem_cons.mp hS).2)
  | _, .shut h hs, hS => .shut h (MTs.ext hx hs (List.forall_mem_cons.mp hS).2)
  | _, .proof hh hr hs, hS => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp hS
    cases h1 with
    | clo hT hV =>
      simp only [ResT, resolves, Bool.and_eq_true] at hT
      exact .proof hh (hr.ext hx (res_headOf hh hT.1 hV)) (MTs.ext hx hs h2)
  | _, .place hh hr hk h hs, hS => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp hS
    cases h1 with
    | clo hT hV =>
      have hT' := hT
      simp only [ResT, resolves, Bool.and_eq_true] at hT'
      exact .place hh (hr.ext hx (res_headOf hh hT'.1 hV)) hk (MT.ext hx h hT hV (fun _ h => nomatch h)) (MTs.ext hx hs h2)
end

theorem MaskRow.ext {W : Expr} {m : Nat} {r : List Nat} (hx : EnvExtT P P') (hW : ResT P W) (h : MaskRow P W m r) : MaskRow P' W m r where
  closed := h.closed
  lt := h.lt
  len := h.len
  trace := by
    obtain ⟨k, hk, ht⟩ := h.trace
    exact ⟨k, hk, ht.ext hx hW (fun _ h => nomatch h) fun v hv => by obtain ⟨j, -, rfl⟩ := List.mem_map.mp hv; exact .hole⟩

/-- **A kept word stays right over a later environment.** -/
theorem MaskWordOK.kept {st : Store} {x : BitVec 64} (h : MaskWordOK P st x) (hx : EnvExtT P P') : MaskWordOK P' st x := by
  rcases h with h0 | ⟨W, hW, hr, hm⟩
  · exact .inl h0
  · exact .inr ⟨W, hW, resolves_mono (fun n hn => by obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hn; rw [hx.find n c hc]; rfl) hr, fun r h hs => (hm r h hs).ext hx hr⟩

end ConLecheX86.Link
