module

public import ConLecheX86.F2.Models.Head.MaskH
public import ConLecheX86.M3k.MaskTrace
public import ConLecheX86.F2.Models.Head.NumLink
public import ConLecheX86.F2.Models.Head.FieldLink
public import ConLecheX86.F2.Models.Head.ForceLink
public import ConLecheX86.M3a.IotaRecLink
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.InferLeaves

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Link.M3c

/-! ## Traces that ask more -/

section Mono

variable {env : Env} {A A' : Nat → Prop}

mutual
theorem MT.mono (hA : ∀ j, A j → A' j) : ∀ {p : MPl} {k : Nat} {T : Expr} {V S : List XV}, MT env A p k T V S → MT env A' p k T V S
  | _, _, _, _, _, .app h => .app (MT.mono hA h)
  | _, _, _, _, _, .appShut hb h => .appShut hb (MT.mono hA h)
  | _, _, _, _, _, .appVar hi h => .appVar hi (MT.mono hA h)
  | _, _, _, _, _, .bvar hi h => .bvar hi (MT.mono hA h)
  | _, _, _, _, _, .lam h => .lam (MT.mono hA h)
  | _, _, _, _, _, .take hb hn h => .take hb hn (MT.mono hA h)
  | _, _, _, _, _, .shut h1 h2 h3 => .shut h1 h2 h3
  | _, _, _, _, _, .projVar hi hb h => .projVar hi hb (MT.mono hA h)
  | _, _, _, _, _, .field hb hk hn hR h => .field hb hk hn hR (MT.mono hA h)
  | _, _, _, _, _, .proof hE hb hs hS hr => .proof hE hb hs hS hr
  | _, _, _, _, _, .stuck hb hk hm hS h => .stuck hb hk hm hS (MTs.mono hA h)
  | _, _, _, _, _, .fvar hm hS h => .fvar hm hS (MTs.mono hA h)
  | _, _, _, _, _, .inert hf h1 h2 hN hm hS h => .inert hf h1 h2 hN hm hS (MTs.mono hA h)
  | _, _, _, _, _, .regular hf hl hN hm hS h => .regular hf hl hN hm hS (MTs.mono hA h)
  | _, _, _, _, _, .value hf hl hN hm hS hb h => .value hf hl hN hm hS hb (MT.mono hA h)
  | _, _, _, _, _, .projFn hf hl hN hm ht hb hS h => .projFn hf hl hN hm ht hb hS (MT.mono hA h)
theorem MTs.mono (hA : ∀ j, A j → A' j) : ∀ {S : List XV}, MTs env A S → MTs env A' S
  | _, .nil => .nil
  | _, .hole hj h => .hole (hA _ hj) (MTs.mono hA h)
  | _, .shut hv h => .shut hv (MTs.mono hA h)
  | _, .proof hh hr h => .proof hh hr (MTs.mono hA h)
  | _, .place hh hr hk ht h => .place hh hr hk (MT.mono hA ht) (MTs.mono hA h)
end

theorem MTs.append : ∀ {S S' : List XV}, MTs env A S → MTs env A S' → MTs env A (S ++ S')
  | _, _, .nil, h' => h'
  | _, _, .hole hj h, h' => .hole hj (MTs.append h h')
  | _, _, .shut hv h, h' => .shut hv (MTs.append h h')
  | _, _, .proof hh hr h, h' => .proof hh hr (MTs.append h h')
  | _, _, .place hh hr hk ht h, h' => .place hh hr hk ht (MTs.append h h')

/-- The order in which the arguments are asked says nothing for the trace. -/
theorem MTs.reverse : ∀ {S : List XV}, MTs env A S → MTs env A S.reverse
  | _, .nil => .nil
  | _, .hole hj h => by rw [List.reverse_cons]; exact MTs.append (MTs.reverse h) (.hole hj .nil)
  | _, .shut hv h => by rw [List.reverse_cons]; exact MTs.append (MTs.reverse h) (.shut hv .nil)
  | _, .proof hh hr h => by rw [List.reverse_cons]; exact MTs.append (MTs.reverse h) (.proof hh hr .nil)
  | _, .place hh hr hk ht h => by rw [List.reverse_cons]; exact MTs.append (MTs.reverse h) (.place hh hr hk ht .nil)

end Mono

/-! ## The values -/

mutual
/-- **A value of the walk and its value of the trace.** -/
inductive MVR (st : Store) (d m : Nat) : MV → XV → Prop
  | hole {j : Nat} : j < m → MVR st d m (.hole j) (.hole j)
  | clo {t : Handle} {V : List MV} {o : Bool} {T : Expr} {X : List XV} : st.decodeE t = some T → T.WScoped d → T.looseBVarsBounded X.length = true →
      X.length ≤ maskEnvCap → MVRs st d m V X → (o = false → XV.Shut (.clo T X)) → MVR st d m (.clo t V o) (.clo T X)
inductive MVRs (st : Store) (d m : Nat) : List MV → List XV → Prop
  | nil : MVRs st d m [] []
  | cons {v : MV} {x : XV} {V : List MV} {X : List XV} : MVR st d m v x → MVRs st d m V X → MVRs st d m (v :: V) (x :: X)
end

section Values

variable {st st' : Store} {d m : Nat}

mutual
theorem MVR.ext (hx : st.Ext st') : ∀ {v : MV} {x : XV}, MVR st d m v x → MVR st' d m v x
  | _, _, .hole hj => .hole hj
  | _, _, .clo ht hs hb hl hV ho => .clo (decodeE_ext hx ht) hs hb hl (MVRs.ext hx hV) ho
theorem MVRs.ext (hx : st.Ext st') : ∀ {V : List MV} {X : List XV}, MVRs st d m V X → MVRs st' d m V X
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (MVR.ext hx h) (MVRs.ext hx hs)
end

theorem MVRs.length : ∀ {V : List MV} {X : List XV}, MVRs st d m V X → V.length = X.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by rw [List.length_cons, List.length_cons, h.length]

theorem MVRs.get : ∀ {V : List MV} {X : List XV}, MVRs st d m V X → ∀ {i : Nat} {v : MV}, V[i]? = some v → ∃ x, X[i]? = some x ∧ MVR st d m v x
  | _, _, .nil, i, v, h => by simp at h
  | _, _, .cons h _, 0, v, hv => by simp only [List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv; exact ⟨_, rfl, h⟩
  | _, _, .cons _ h, i + 1, v, hv => by simp only [List.getElem?_cons_succ] at hv ⊢; exact h.get hv

theorem MVRs.take : ∀ {V : List MV} {X : List XV}, MVRs st d m V X → ∀ n : Nat, MVRs st d m (V.take n) (X.take n)
  | _, _, .nil, n => by simp only [List.take_nil]; exact .nil
  | _, _, .cons _ _, 0 => .nil
  | _, _, .cons h hs, n + 1 => .cons h (hs.take n)

theorem MVRs.drop : ∀ {V : List MV} {X : List XV}, MVRs st d m V X → ∀ n : Nat, MVRs st d m (V.drop n) (X.drop n)
  | _, _, .nil, n => by simp only [List.drop_nil]; exact .nil
  | _, _, .cons h hs, 0 => .cons h hs
  | _, _, .cons _ hs, n + 1 => hs.drop n

theorem MVRs.append : ∀ {V V' : List MV} {X X' : List XV}, MVRs st d m V X → MVRs st d m V' X' → MVRs st d m (V ++ V') (X ++ X')
  | _, _, _, _, .nil, h' => h'
  | _, _, _, _, .cons h hs, h' => .cons h (hs.append h')

theorem MVRs.reverse : ∀ {V : List MV} {X : List XV}, MVRs st d m V X → MVRs st d m V.reverse X.reverse
  | _, _, .nil => .nil
  | _, _, .cons h hs => by rw [List.reverse_cons, List.reverse_cons]; exact hs.reverse.append (.cons h .nil)

theorem MVR.shut {v : MV} {x : XV} (h : MVR st d m v x) (ho : v.isOpen = false) : x.Shut := by
  cases h with
  | hole _ => cases ho
  | clo _ _ _ _ _ hs => exact hs ho

/-- None of the values is open. -/
theorem MVRs.shut : ∀ {V : List MV} {X : List XV}, MVRs st d m V X → anyOpen V = false → ∀ x ∈ X, XV.Shut x
  | _, _, .nil, _, x, hx => by simp at hx
  | _, _, .cons h hs, ho, x, hx => by
    simp only [anyOpen, List.any_cons, Bool.or_eq_false_iff] at ho
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.shut ho.1
    · exact hs.shut ho.2 x hx

theorem MVRs.ne_nil {V : List MV} {X : List XV} (h : MVRs st d m V X) (ho : anyOpen V = true) : X ≠ [] := by
  cases h with
  | nil => cases ho
  | cons _ _ => exact fun e => nomatch e

theorem holes_rel : ∀ {l : List Nat}, (∀ j ∈ l, j < m) → MVRs st d m (l.map .hole) (l.map .hole)
  | [], _ => .nil
  | j :: l, h => .cons (.hole (h j (by simp))) (holes_rel fun i hi => h i (by simp [hi]))

theorem shut_closed {T : Expr} {X : List XV} (hb : T.looseBVarsBounded 0 = true) : XV.Shut (.clo T X) := .clo hb (Nat.zero_le _) (by simp)

/-- **The environment is cut to the stored range.** A stored range of 65,535 is above every environment's length. -/
theorem cut {t : Handle} {T : Expr} {X : List XV} (hwf : st.WF) (ht : st.decodeE t = some T) (hb : T.looseBVarsBounded X.length = true) (hl : X.length ≤ maskEnvCap) :
    ∃ n, n ≤ X.length ∧ T.looseBVarsBounded n = true ∧ X.take n = X.take (st.lbr t) := by
  obtain ⟨h1, h2⟩ := lbr_spec hwf ht
  by_cases h : st.lbr t ≤ X.length
  · refine ⟨st.lbr t, h, bounded_iff.mpr ?_, rfl⟩
    rw [h2 (by have : maskEnvCap < satLbr := by decide
               omega)]
    exact Nat.le_refl _
  · exact ⟨X.length, Nat.le_refl _, hb, by rw [List.take_of_length_le (Nat.le_refl _), List.take_of_length_le (by omega)]⟩

theorem closed_of_lbr {t : Handle} {T : Expr} (hwf : st.WF) (ht : st.decodeE t = some T) (h0 : st.lbr t = 0) : T.looseBVarsBounded 0 = true := by
  rw [bounded_iff, ← (lbr_spec hwf ht).2 (by rw [h0]; decide), h0]; exact Nat.le_refl _

end Values

/-! ## One turn of the dispatcher -/

/-- The place, as the trace names it. -/
def MF.pl : MF → MPl
  | .loop => .loop
  | .new => .new
  | .field => .field

theorem MF.pl_next (p : MF) : p.next.pl = p.pl.next := by cases p <;> rfl

/-- **What the end of one turn says**: a trace of what is left there, with `k` unfoldings, is one of what `G` speaks of, with at most `c` more. -/
def Says (P : Env) (d m : Nat) (w : MW) (G : (Nat → Prop) → Nat → Prop) (c : Nat) (st : Store) : MNext → Prop
  | .disp t V A p w' => w'.row = w.row ∧ w'.steps = w.steps ∧ A.length ≤ 31 ∧ ∃ T X S, MVR st d m (.clo t V true) (.clo T X) ∧ MVRs st d m A S ∧
      ∀ B k, MT P B p.pl k T X S → ∃ k', k' ≤ k + c ∧ G B k'
  | .q A w' => w'.row = w.row ∧ w'.steps = w.steps ∧ ∃ S, MVRs st d m A S ∧ ∀ B, MTs P B S → ∃ k', k' ≤ c ∧ G B k'
  | .ret b w' => b = true → w'.row = w.row ∧ w'.steps = w.steps ∧ ∀ B, ∃ k', k' ≤ c ∧ G B k'

theorem Says.mono {P : Env} {d m : Nat} {w : MW} {G G' : (Nat → Prop) → Nat → Prop} {c e : Nat} {st : Store} {r : MNext} (h : Says P d m w G c st r)
    (hG : ∀ B k, G B k → ∃ k', k' ≤ k + e ∧ G' B k') : Says P d m w G' (c + e) st r := by
  cases r with
  | disp t V A p w' =>
    obtain ⟨h1, h2, h3, T, X, S, h4, h5, h6⟩ := h
    refine ⟨h1, h2, h3, T, X, S, h4, h5, fun B k ht => ?_⟩
    obtain ⟨k₁, g1, g2⟩ := h6 B k ht
    obtain ⟨k₂, g3, g4⟩ := hG B k₁ g2
    exact ⟨k₂, by omega, g4⟩
  | q A w' =>
    obtain ⟨h1, h2, S, h3, h4⟩ := h
    refine ⟨h1, h2, S, h3, fun B hq => ?_⟩
    obtain ⟨k₁, g1, g2⟩ := h4 B hq
    obtain ⟨k₂, g3, g4⟩ := hG B k₁ g2
    exact ⟨k₂, by omega, g4⟩
  | ret b w' =>
    intro hb
    obtain ⟨h1, h2, h3⟩ := h hb
    refine ⟨h1, h2, fun B => ?_⟩
    obtain ⟨k₁, g1, g2⟩ := h3 B
    obtain ⟨k₂, g3, g4⟩ := hG B k₁ g2
    exact ⟨k₂, by omega, g4⟩

theorem says_no {P : Env} {d m : Nat} {w : MW} {G : (Nat → Prop) → Nat → Prop} {c : Nat} {st : Store} : Says P d m w G c st w.no := fun h => nomatch h
theorem says_waits {P : Env} {d m : Nat} {w : MW} {G : (Nat → Prop) → Nat → Prop} {c : Nat} {st : Store} : Says P d m w G c st w.waits := fun h => nomatch h

section Step

variable {P : Env} {fe : EnvV} {d m : Nat} {s : RState}

theorem bind_lbr {β : Type} {t : Handle} {g : Nat → RM β} {Q : Store → β → Prop} (h : Runs P P fe s (g (s.store.lbr t)) Q) : Runs P P fe s (lbrM t >>= g) Q :=
  fun r s' hr => h r s' hr

theorem ite_runs {α : Type} {c : Prop} [Decidable c] {x y : RM α} {Q : Store → α → Prop} (hx : c → Runs P P fe s x Q) (hy : ¬ c → Runs P P fe s y Q) :
    Runs P P fe s (if c then x else y) Q := by
  by_cases h : c
  · rw [ite_eq_left h]; exact hx h
  · rw [ite_eq_right h]; exact hy h

theorem bind_getS {β : Type} {g : RState → RM β} {Q : Store → β → Prop} (h : Runs P P fe s (g s) Q) : Runs P P fe s (get >>= g) Q := fun r s' hr => h r s' hr

theorem bind_link {β : Type} {n : Handle} {g : Option CInfoH → RM β} {Q : Store → β → Prop} (h : Runs P P fe s (g (fe.base.findH s.store n)) Q) :
    Runs P P fe s (linkC fe n >>= g) Q := fun r s' hr => h r s' hr

theorem bind_kept {β : Type} {t : Handle} {g : Option Handle → RM β} {Q : Store → β → Prop} (h : Runs P P fe s (g (s.constVal.get? t)) Q) :
    Runs P P fe s (keptVal t >>= g) Q := fun r s' hr => h r s' hr

/-- **The record of a head.** -/
theorem maskKnown_runs (hs : KOKL P P fe s) {t : Handle} {H : Expr} (ht : s.store.decodeE t = some H) :
    Runs P P fe s (maskKnown fe t) (fun _ r => ∀ b, r = some b → RecSays P H b) := by
  unfold maskKnown
  refine Runs.bind (proofPWLH_spec hs ht) fun o s₁ _ hs₁ _ ho => Runs.pure' hs₁ fun b hb => ?_
  subst ho
  cases hp : proofPW P.find? P.findTable? H with
  | none => rw [hp] at hb; cases hb
  | some pw => rw [hp] at hb; exact ⟨pw, hp, Option.some.inj hb⟩

theorem maskMeet_runs (hs : KOKL P P fe s) {t : Handle} {H : Expr} (ht : s.store.decodeE t = some H) (p : MF) :
    Runs P P fe s (maskMeet fe t p) (fun _ r => (r = some true → p = .new ∧ RecSays P H true) ∧ (r = some false → Meets P H p.pl)) := by
  cases p with
  | loop => exact Runs.pure' hs ⟨(fun h => nomatch h), fun _ => trivial⟩
  | new => exact (maskKnown_runs hs ht).mono fun _ r _ h => ⟨fun e => ⟨rfl, h _ e⟩, fun e => h _ e⟩
  | field =>
    unfold maskMeet
    refine Runs.bind (maskKnown_runs hs ht) fun o s₁ _ hs₁ _ ho => ?_
    cases o with
    | none => exact Runs.pure' hs₁ ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
    | some b =>
      cases b with
      | true => exact Runs.pure' hs₁ ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
      | false => exact Runs.pure' hs₁ ⟨(fun h => nomatch h), fun _ => ho _ rfl⟩

/-- **A head that stands**, a free variable or a projection. -/
theorem maskStuck_runs (hs : KOKL P P fe s) {u : Handle} {A : List MV} {p : MF} {w : MW} {H : Expr} {X S : List XV} (hu : s.store.decodeE u = some H)
    (hA : MVRs s.store d m A S) (hE : HeadE H) (hb : H.looseBVarsBounded 0 = true) (hst : ∀ S, Stands P H S)
    (hq : ∀ B, Meets P H p.pl → S ≠ [] → MTs P B S → MT P B p.pl 0 H X S) :
    Runs P P fe s (maskStuck fe u A p w) (fun st r => Says P d m w (fun B k => MT P B p.pl k H X S) 0 st r) := by
  unfold maskStuck
  refine ite_runs (fun ho => ?_) fun ho => Runs.pure' hs fun _ => ⟨rfl, rfl, fun B => ⟨0, Nat.le_refl _, .shut (shut_closed hb) (hA.shut (by simpa using ho)) (hst S)⟩⟩
  refine Runs.bind (maskMeet_runs hs hu p) fun o s₁ _ hs₁ hx ho' => ?_
  cases o with
  | none => exact Runs.pure' hs₁ says_no
  | some b =>
    cases b with
    | true =>
      obtain ⟨rfl, hr⟩ := ho'.1 rfl
      exact Runs.pure' hs₁ fun _ => ⟨rfl, rfl, fun B => ⟨0, Nat.le_refl _, .proof hE hb (hst S) (hA.ne_nil ho) hr⟩⟩
    | false => exact Runs.pure' hs₁ ⟨rfl, rfl, S, hA.ext hx, fun B h => ⟨0, Nat.le_refl _, hq B (ho'.2 rfl) (hA.ne_nil ho) h⟩⟩

/-- **A closed value in the head's place.** -/
theorem maskClosed_runs (hs : KOKL P P fe s) {r : Handle} {A : List MV} {p : MF} {w : MW} {R : Expr} {S : List XV} (hr : s.store.decodeE r = some R) (hR : R.WScoped d)
    (hA : MVRs s.store d m A S) (hl : A.length ≤ 31) :
    Runs P P fe s (maskClosed r A p w) (fun st o => Says P d m w (fun B k => R.looseBVarsBounded 0 = true ∧ MT P B p.pl k R [] S) 0 st o) := by
  unfold maskClosed
  refine bind_lbr (ite_runs (fun h0 => ?_) fun _ => Runs.pure' hs says_no)
  have hb := closed_of_lbr hs.wf hr h0
  exact Runs.pure' hs ⟨rfl, rfl, hl, R, [], S, .clo hr hR hb (Nat.zero_le _) .nil (fun h => nomatch h), hA, fun B k h => ⟨k, Nat.le_refl _, hb, h⟩⟩

/-- **A closed projection**: its kept answer. -/
theorem maskField_runs (henv : EnvWF P) (hs : KOKL P P fe s) {u : Handle} {A : List MV} {p : MF} {w : MW} {SN : Name} {i : Nat} {F : Expr} {X S : List XV}
    (hu : s.store.decodeE u = some (.proj SN i F)) (hF : (Expr.proj SN i F).WScoped d) (hb : F.looseBVarsBounded 0 = true) (hA : MVRs s.store d m A S)
    (hl : A.length ≤ 31) : Runs P P fe s (maskField fe u A p w) (fun st o => Says P d m w (fun B k => MT P B p.pl k (.proj SN i F) X S) 0 st o) := by
  unfold maskField
  refine bind_getS ?_
  cases hr : s.t2.get? u with
  | none => exact Runs.pure' hs says_waits
  | some r =>
    obtain ⟨a, R, h1, h2, -, h3⟩ := hs.plain.slotAt .whnfCore u r hr
    rw [hu] at h1; cases h1
    have hk : KeptW P (.proj SN i F) R := ⟨⟨d, Expr.WScoped.to_wscopedB hF⟩, h3⟩
    by_cases hru : r = u
    · subst hru
      rw [hu] at h2; cases h2
      simp only [↓reduceIte]
      exact maskStuck_runs hs hu hA trivial hb (fun _ => .proj hb hk) (fun B hm hS h => .stuck hb hk hm hS h)
    · simp only [hru, ↓reduceIte]
      have hR : R.WScoped d := whnfCore_WScoped henv (h3 d (Expr.WScoped.to_wscopedB hF)) hF
      refine (maskClosed_runs hs h2 hR hA hl).mono fun st o _ h => h.mono (e := 0) fun B k ⟨g1, g2⟩ => ⟨k, Nat.le_refl _, .field hb hk ?_ g1 ?_⟩
      · rintro rfl; exact hru (decodeE_inj hs.wf h2 hu)
      · rw [← MF.pl_next]; exact g2

/-- **A head that takes nothing.** -/
theorem maskOther_runs (hs : KOKL P P fe s) {t : Handle} {V A : List MV} {p : MF} {w : MW} {T : Expr} {X S : List XV}
    (hT : MVR s.store d m (.clo t V true) (.clo T X)) (hA : MVRs s.store d m A S) (hst : Stands P T S) :
    Runs P P fe s (maskOther t V A w) (fun st o => Says P d m w (fun B k => MT P B p.pl k T X S) 0 st o) := by
  unfold maskOther
  refine bind_lbr (ite_runs (fun _ => Runs.pure' hs says_no) fun ho => Runs.pure' hs fun _ => ⟨rfl, rfl, fun B => ⟨0, Nat.le_refl _, ?_⟩⟩)
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at ho
  cases hT with
  | clo ht _ hb hl hV _ =>
    obtain ⟨n, h1, h2, h3⟩ := cut hs.wf ht hb hl
    exact .shut (.clo h2 h1 (by rw [h3]; exact (hV.take _).shut ho.1)) (hA.shut ho.2) hst

/-- **The structure of a projection.** -/
theorem maskStruct_runs (hs : KOKL P P fe s) {e : Handle} {V : List MV} {E : Expr} {X : List XV} (he : s.store.decodeE e = some E) (hE : E.WScoped d)
    (hV : MVRs s.store d m V X) : Runs P P fe s (maskStruct e V) (fun st r => ∀ f, r = some f → ∃ F, st.decodeE f = some F ∧ F.WScoped d ∧
      F.looseBVarsBounded 0 = true ∧ (E = F ∨ ∃ j W, E = .bvar j ∧ X[j]? = some (.clo F W))) := by
  unfold maskStruct
  refine bind_lbr (ite_runs (fun h0 => ?_) fun _ => ?_)
  · exact Runs.pure' hs fun f hf => by cases hf; exact ⟨E, he, hE, closed_of_lbr hs.wf he h0, .inl rfl⟩
  obtain ⟨Y, hY⟩ := rd_view_some he
  refine rd_bind_view hY ?_
  have sY := rd_shape hY he
  cases Y with
  | bvar j =>
    dsimp only
    cases hj : V[j]? with
    | none => exact Runs.pure' hs fun _ h => nomatch h
    | some v =>
      obtain ⟨x, hx, hv⟩ := hV.get hj
      cases hv with
      | hole _ => exact Runs.pure' hs fun _ h => nomatch h
      | @clo t' V' o F W ht hF hb hl hW ho =>
        refine bind_lbr (ite_runs (fun h0 => ?_) fun _ => Runs.pure' hs fun _ h => nomatch h)
        exact Runs.pure' hs fun f hf => by cases hf; exact ⟨F, ht, hF, closed_of_lbr hs.wf ht h0, .inr ⟨j, W, sY, hx⟩⟩
  | _ => exact Runs.pure' hs fun _ h => nomatch h

/-- **An argument goes to the stack.** -/
theorem maskArg_runs (hs : KOKL P P fe s) {a : Handle} {V : List MV} {B : Expr} {X : List XV} (ha : s.store.decodeE a = some B) (hB : B.WScoped d)
    (hb : B.looseBVarsBounded X.length = true) (hl : X.length ≤ maskEnvCap) (hV : MVRs s.store d m V X) :
    Runs P P fe s (maskArg a V) (fun st r => ∀ v, r = some v → ∃ x, MVR st d m v x ∧ ∀ C p k F S, MT P C p k F X (x :: S) → MT P C p k (.app F B) X S) := by
  unfold maskArg
  refine bind_lbr (ite_runs (fun h0 => ?_) fun _ => ?_)
  · have hb0 := closed_of_lbr hs.wf ha h0
    exact Runs.pure' hs fun v hv => by
      cases hv
      exact ⟨.clo B [], .clo ha hB hb0 (Nat.zero_le _) .nil (fun _ => shut_closed hb0), fun _ _ _ _ _ h => .appShut hb0 h⟩
  have hopen : ∀ v, some (MV.clo a V (anyOpen (V.take (s.store.lbr a)))) = some v → ∃ x, MVR s.store d m v x ∧
      ∀ C p k F S, MT P C p k F X (x :: S) → MT P C p k (.app F B) X S := fun v hv => by
    cases hv
    refine ⟨.clo B X, .clo ha hB hb hl hV fun ho => ?_, fun _ _ _ _ _ h => .app h⟩
    obtain ⟨n, h1, h2, h3⟩ := cut hs.wf ha hb hl
    exact .clo h2 h1 (by rw [h3]; exact (hV.take _).shut ho)
  obtain ⟨Y, hY⟩ := rd_view_some ha
  refine rd_bind_view hY ?_
  have sY := rd_shape hY ha
  cases Y with
  | bvar i =>
    refine Runs.pure' hs fun v hv => ?_
    obtain ⟨x, hx, hr⟩ := hV.get hv
    have hE : B = .bvar i := sY
    subst hE
    exact ⟨x, hr, fun _ _ _ _ _ h => .appVar hx h⟩
  | _ => exact Runs.pure' hs hopen

/-- **Lambdas take their arguments.** -/
theorem maskBeta_runs (hs : KOKL P P fe s) : ∀ (n : Nat) {t : Handle} {V A : List MV} {T : Expr} {X S : List XV}, MVR s.store d m (.clo t V true) (.clo T X) →
    MVRs s.store d m A S → X.length + A.length ≤ maskEnvCap → Runs P P fe s (maskBeta n t V A) (fun st r => r.2.2.length ≤ A.length ∧ ∃ T' X' S',
      MVR st d m (.clo r.1 r.2.1 true) (.clo T' X') ∧ MVRs st d m r.2.2 S' ∧ ∀ C p k, MT P C p k T' X' S' → MT P C p k T X S)
  | 0, t, V, A, T, X, S, hT, hA, _ => Runs.pure' hs ⟨Nat.le_refl _, T, X, S, hT, hA, fun _ _ _ h => h⟩
  | n + 1, t, V, [], T, X, S, hT, hA, _ => Runs.pure' hs ⟨Nat.le_refl _, T, X, S, hT, hA, fun _ _ _ h => h⟩
  | n + 1, t, V, v :: A, T, X, S, hT, hA, hl => by
    unfold maskBeta
    cases hT with
    | clo ht hs' hb hlX hV ho =>
      cases hA with
      | @cons _ x _ S' hv hA =>
        obtain ⟨Y, hY⟩ := rd_view_some ht
        refine rd_bind_view hY ?_
        have sY := rd_shape hY ht
        cases Y with
        | lam t₁ b =>
          obtain ⟨T₁, B, -, hB, rfl⟩ := sY
          simp only [Expr.WScoped] at hs'
          simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
          simp only [List.length_cons] at hl
          refine (maskBeta_runs hs n (.clo hB hs'.2 (by simpa only [List.length_cons] using hb.2) (by simp only [List.length_cons]; omega) (.cons hv hV) (fun h => nomatch h)) hA
            (by simp only [List.length_cons]; omega)).mono fun st r _ ⟨h1, T', X', S'', h2, h3, h4⟩ => ?_
          exact ⟨by simp only [List.length_cons]; omega, T', X', S'', h2, h3, fun C p k h => .lam (h4 C p k h)⟩
        | _ => exact Runs.pure' hs ⟨Nat.le_refl _, T, X, _, .clo ht hs' hb hlX hV ho, .cons hv hA, fun _ _ _ h => h⟩

/-- **A definition at the head.** -/
theorem maskDefn_runs (henv : EnvWF P) (hs : KOKL P P fe s) {t us v : Handle} {cv : CValH} {hint : ReducibilityHint} {A : List MV} {p : MF} {w : MW} {K : Name}
    {US : List Level} {CV : ConstantVal} {val : Expr} {X S : List XV} (ht : s.store.decodeE t = some (.const K US)) (hus : s.store.decodeLs us = some US)
    (hcv : s.store.decCV cv = some CV) (hv : s.store.decodeE v = some val) (hf : P.find? K = some (.defnInfo CV val hint)) (hN : NoOpN K)
    (hm : Meets P (.const K US) p.pl) (hA : MVRs s.store d m A S) (hS : S ≠ []) (hl : A.length ≤ 31) :
    Runs P P fe s (maskDefn fe t us cv v hint A w) (fun st o => Says P d m w (fun B k => MT P B p.pl k (.const K US) X S) 1 st o) := by
  unfold maskDefn
  refine Runs.bind_read (fun _ _ h => (rd_readS_ok.mp h).2) fun n hn => ?_
  have hn' : n = US.length := by have := (rd_readS_ok.mp hn).1; rw [lsLen_spec hus] at this; exact (Option.some.inj this).symm
  subst hn'
  refine ite_runs (fun _ => Runs.pure' hs says_no) fun hlen => ?_
  have hlen' : US.length = CV.levelParams.length := by rw [IotaRec.decCV_lps_length hcv]; exact Decidable.of_not_not hlen
  have hval : hint = .abbrev → ∀ {s : RState}, KOKL P P fe s → s.store.decodeE t = some (.const K US) → MVRs s.store d m A S → Runs P P fe s (do
      match ← keptVal t with
      | some r => maskClosed r A .loop w
      | none => pure w.waits) (fun st o => Says P d m w (fun B k => MT P B p.pl k (.const K US) X S) 1 st o) := fun hh s hs ht hA => by
    subst hh
    refine bind_kept ?_
    cases hr : s.constVal.get? t with
    | none => exact Runs.pure' hs says_waits
    | some r =>
      obtain ⟨n, us', cv', v', hint', h1, -, h2, h3, -⟩ := hs.toKOK.constVal t r hr
      rw [ht] at h1; cases h1
      rw [hf] at h2; cases h2
      have hR : (val.instantiateLevelParams CV.levelParams US).WScoped d := Expr.WScoped.of_not_hasFvar (unfoldDefinition_value_wf henv hf US).1
      refine (maskClosed_runs hs h3 hR hA hl).mono fun st o _ h => h.mono (e := 1) fun B k ⟨g1, g2⟩ => ⟨k + 1, Nat.le_refl _, .value hf hlen' hN hm hS g1 g2⟩
  cases hint with
  | regular h =>
    refine Runs.pure' hs ⟨rfl, rfl, S.reverse, hA.reverse, fun B hq => ⟨0, Nat.zero_le _, .regular hf hlen' hN hm hS ?_⟩⟩
    have := MTs.reverse hq
    rwa [List.reverse_reverse] at this
  | «abbrev» =>
    have hval := @hval rfl
    refine Runs.bind (projFnGo_runs _ _ hs hv) fun o s₁ _ hs₁ hx₁ ho => ?_
    have hval₁ := hval hs₁ (decodeE_ext hx₁ ht) (hA.ext hx₁)
    match o, ho with
    | none, _ => exact hval₁
    | some (0, _, _), _ => exact hval₁
    | some (n + 1, sn, i), ho =>
      obtain ⟨ts, SN, rfl, hlen'', hsn⟩ := ho _ _ _ rfl
      dsimp only
      cases hn : A[n]? with
      | none => exact Runs.pure' hs₁ says_no
      | some v₀ =>
        obtain ⟨x₀, hx₀, hv₀⟩ := hA.get hn
        cases hv₀ with
        | hole _ => exact Runs.pure' hs₁ says_no
        | @clo f V' o' F W hF hFs hFb hl' hV' ho' =>
          have hF₁ := decodeE_ext hx₁ hF
          refine ite_runs (fun _ => Runs.pure' hs₁ says_no) fun hne => ?_
          refine bind_lbr (ite_runs (fun h0 => ?_) fun _ => Runs.pure' hs₁ says_no)
          have hFc := closed_of_lbr hs₁.wf hF₁ h0
          refine Runs.bind (runs_of_step (certs_mkProj (i := i) hs₁ hsn hF₁)) fun u s₂ _ hs₂ hx₂ hu => ?_
          have hlt : n < S.length := (List.getElem?_eq_some_iff.mp hx₀).1
          have hS' : S = S.take n ++ .clo F W :: S.drop (n + 1) := by
            rw [← (List.getElem?_eq_some_iff.mp hx₀).2, List.getElem_cons_drop, List.take_append_drop]
          have hAl := hA.length
          refine (maskField_runs henv hs₂ hu (by simp only [Expr.WScoped]; exact hFs) hFc (((hA.ext hx₁).ext hx₂).drop (n + 1)) (X := []) (p := .loop)
            (by rw [List.length_drop]; omega)).mono fun st o _ h => h.mono (e := 1) fun B k g => ⟨k + 1, Nat.le_refl _, ?_⟩
          rw [hS']
          exact .projFn hf hlen' hN hm (by rw [List.length_take]; omega) hFc (fun e => by have := congrArg List.length e; simp at this; omega) g
  | _ => exact Runs.pure' hs says_no

/-- **A constant at the head.** -/
theorem maskConst_runs (henv : EnvWF P) (hs : KOKL P P fe s) (hov : fe.ovl = []) {t c us : Handle} {A : List MV} {p : MF} {w : MW} {K : Name} {US : List Level}
    {X S : List XV} (ht : s.store.decodeE t = some (.const K US)) (hc : s.store.decodeN c = some K) (hus : s.store.decodeLs us = some US) (hA : MVRs s.store d m A S)
    (hl : A.length ≤ 31) : Runs P P fe s (maskConst fe t c us A p w) (fun st o => Says P d m w (fun B k => MT P B p.pl k (.const K US) X S) 1 st o) := by
  unfold maskConst
  refine bind_link ?_
  have hrec := rd_findV hs.view hc
  have hfv : fe.findV s.store c = fe.base.findH s.store c := by unfold EnvV.findV; rw [hov]; rfl
  rw [hfv] at hrec
  cases ho : fe.base.findH s.store c with
  | none => exact Runs.pure' hs says_no
  | some ci =>
    rw [ho] at hrec
    obtain ⟨CI, hci, hf⟩ := hrec
    have hd := rd_decCI hci
    have main : (∀ cv mI rP isK rules, CI ≠ .recInfo cv mI rP isK rules) → ∀ (g : RM MNext),
        (∀ {s₁ : RState}, KOKL P P fe s₁ → s.store.Ext s₁.store → Meets P (.const K US) p.pl → S ≠ [] → NoOpN K →
          Runs P P fe s₁ g (fun st o => Says P d m w (fun B k => MT P B p.pl k (.const K US) X S) 1 st o)) →
        Runs P P fe s (if !anyOpen A then pure (.ret true w) else if 8 ≤ numH fe c then pure w.no else do
          match ← maskMeet fe t p with
          | none => pure w.no
          | some true => pure (.ret true w)
          | some false => g) (fun st o => Says P d m w (fun B k => MT P B p.pl k (.const K US) X S) 1 st o) := fun hnr g hg => by
      have hst : ∀ S, Stands P (.const K US) S := fun S => .const hf hnr
      refine ite_runs (fun ho => Runs.pure' hs fun _ => ⟨rfl, rfl, fun B => ⟨0, Nat.zero_le _, .shut (shut_closed rfl) (hA.shut (by simpa using ho)) (hst S)⟩⟩) fun hop => ?_
      have hop' : anyOpen A = true := by simpa using hop
      refine ite_runs (fun _ => Runs.pure' hs says_no) fun hnum => ?_
      have hNo : NoOpN K := numH_names hs.wf hs.view.wk hc (.inl (by omega))
      refine Runs.bind (maskMeet_runs hs ht p) fun o s₁ _ hs₁ hx₁ ho' => ?_
      cases o with
      | none => exact Runs.pure' hs₁ says_no
      | some b =>
        cases b with
        | true =>
          obtain ⟨rfl, hr⟩ := ho'.1 rfl
          exact Runs.pure' hs₁ fun _ => ⟨rfl, rfl, fun B => ⟨0, Nat.zero_le _, .proof trivial rfl (hst S) (hA.ne_nil hop') hr⟩⟩
        | false => exact hg hs₁ hx₁ (ho'.2 rfl) (hA.ne_nil hop') hNo
    have hinert : (∀ cv mI rP isK rules, CI ≠ .recInfo cv mI rP isK rules) → (∀ cv v h, CI ≠ .defnInfo cv v h) → ∀ {s₁ : RState}, KOKL P P fe s₁ →
        s.store.Ext s₁.store → Meets P (.const K US) p.pl → S ≠ [] → NoOpN K →
        Runs P P fe s₁ (pure (.q A w)) (fun st o => Says P d m w (fun B k => MT P B p.pl k (.const K US) X S) 1 st o) :=
      fun hnr hnd _ hs₁ hx₁ hm hS hN => Runs.pure' hs₁ ⟨rfl, rfl, S, hA.ext hx₁, fun B hq => ⟨0, Nat.zero_le _, .inert hf hnd hnr hN hm hS hq⟩⟩
    cases ci with
    | recInfo _ _ _ _ _ => exact Runs.pure' hs says_no
    | defnInfo cv v hint =>
      obtain ⟨CV, val, hcv, hv, rfl⟩ := hd
      exact main (fun _ _ _ _ _ h => nomatch h) _ fun hs₁ hx₁ hm hS hN =>
        maskDefn_runs henv hs₁ (decodeE_ext hx₁ ht) (decodeLs_ext hx₁ hus) (decCV_ext hx₁ hcv) (decodeE_ext hx₁ hv) hf hN hm (hA.ext hx₁) hS hl
    | axiomInfo _ => obtain ⟨_, _, rfl⟩ := hd; exact main (fun _ _ _ _ _ h => nomatch h) _ (hinert (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h))
    | thmInfo _ => obtain ⟨_, _, rfl⟩ := hd; exact main (fun _ _ _ _ _ h => nomatch h) _ (hinert (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h))
    | indInfo _ _ => obtain ⟨_, _, _, _, rfl⟩ := hd; exact main (fun _ _ _ _ _ h => nomatch h) _ (hinert (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h))
    | ctorInfo _ _ _ _ =>
      obtain ⟨_, _, _, _, rfl⟩ := hd; exact main (fun _ _ _ _ _ h => nomatch h) _ (hinert (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h))

theorem Says.weaken {w : MW} {G : (Nat → Prop) → Nat → Prop} {st : Store} {r : MNext} (h : Says P d m w G 0 st r) : Says P d m w G 1 st r :=
  h.mono (e := 1) fun _ k g => ⟨k, Nat.le_succ k, g⟩

/-- **One turn of the dispatcher.** -/
theorem maskStep_runs (henv : EnvWF P) (hs : KOKL P P fe s) (hov : fe.ovl = []) {t : Handle} {V A : List MV} {p : MF} {w : MW} {T : Expr} {X S : List XV}
    (hT : MVR s.store d m (.clo t V true) (.clo T X)) (hA : MVRs s.store d m A S) (hl : A.length ≤ 31) :
    Runs P P fe s (maskStep fe t V A p w) (fun st o => Says P d m w (fun B k => MT P B p.pl k T X S) 1 st o) := by
  have hT' := hT
  cases hT with
  | clo ht hTs hb hlX hV _ =>
  unfold maskStep
  obtain ⟨Y, hY⟩ := rd_view_some ht
  refine rd_bind_view hY ?_
  have sY := rd_shape hY ht
  cases Y with
  | app f a =>
    obtain ⟨F, B, hF, hB, rfl⟩ := sY
    simp only [Expr.WScoped] at hTs
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    refine ite_runs (fun _ => Runs.pure' hs says_no) fun hle => ?_
    refine Runs.bind (maskArg_runs hs hB hTs.2 hb.2 hlX hV) fun o s₁ _ hs₁ hx₁ ho => ?_
    cases o with
    | none => exact Runs.pure' hs₁ says_no
    | some v =>
      obtain ⟨x, hx, hG⟩ := ho v rfl
      exact Runs.pure' hs₁ ⟨rfl, rfl, by simp only [List.length_cons]; omega, F, X, x :: S, .clo (decodeE_ext hx₁ hF) hTs.1 hb.1 hlX (hV.ext hx₁) (fun h => nomatch h),
        .cons hx (hA.ext hx₁), fun C k h => ⟨k, Nat.le_succ k, hG C p.pl k F S h⟩⟩
  | bvar i =>
    have hE : T = .bvar i := sY
    subst hE
    dsimp only
    cases hi : V[i]? with
    | none => exact Runs.pure' hs says_no
    | some v =>
      obtain ⟨x, hx, hv⟩ := hV.get hi
      cases hv with
      | hole _ => exact Runs.pure' hs says_no
      | clo h1 h2 h3 h4 h5 _ =>
        exact Runs.pure' hs ⟨rfl, rfl, hl, _, _, S, .clo h1 h2 h3 h4 h5 (fun h => nomatch h), hA, fun C k h => ⟨k, Nat.le_succ k, .bvar hx h⟩⟩
  | lam t₁ b =>
    obtain ⟨T₁, B, -, -, rfl⟩ := sY
    cases A with
    | nil =>
      cases hA with
      | nil => exact (maskOther_runs hs hT' .nil .lam).mono fun _ _ _ h => h.weaken
    | cons v A =>
      refine bind_lbr (ite_runs (fun _ => Runs.pure' hs says_no) fun hcap => ?_)
      obtain ⟨n, h1, h2, h3⟩ := cut hs.wf ht hb hlX
      have hXn : (X.take n).length = n := by rw [List.length_take]; omega
      have hnl : n ≤ s.store.lbr t := by
        have := congrArg List.length h3
        rw [hXn, List.length_take] at this
        omega
      have hcut : MVR s.store d m (.clo t (V.take (s.store.lbr t)) true) (.clo (.lam T₁ B) (X.take n)) :=
        .clo ht hTs (by rw [hXn]; exact h2) (by rw [hXn]; omega) (by rw [h3]; exact hV.take _) (fun h => nomatch h)
      refine Runs.bind (maskBeta_runs hs _ hcut hA (by rw [hXn]; omega)) fun r s₁ _ hs₁ hx₁ ⟨g1, T', X', S', g2, g3, g4⟩ => ?_
      obtain ⟨t', V', A'⟩ := r
      exact Runs.pure' hs₁ ⟨rfl, rfl, Nat.le_trans g1 hl, T', X', S', g2, g3, fun C k h => ⟨k, Nat.le_succ k, .take h2 h1 (g4 C p.pl k h)⟩⟩
  | fvar i ty =>
    obtain ⟨TY, -, rfl⟩ := sY
    exact (maskStuck_runs hs ht hA trivial rfl (fun _ => .fvar) fun B hm hS h => .fvar hm hS h).mono fun _ _ _ h => h.weaken
  | letE _ _ _ => exact Runs.pure' hs says_no
  | proj sn i e =>
    obtain ⟨SN, E, hsn, hE, rfl⟩ := sY
    have hEs : E.WScoped d := by simpa only [Expr.WScoped] using hTs
    refine bind_lbr (ite_runs (fun h0 => ?_) fun _ => ?_)
    · exact (maskField_runs henv hs ht hTs (by simpa only [Expr.looseBVarsBounded] using closed_of_lbr hs.wf ht h0) hA hl).mono fun _ _ _ h => h.weaken
    refine Runs.bind (maskStruct_runs hs hE hEs hV) fun o s₁ _ hs₁ hx₁ ho => ?_
    cases o with
    | none => exact Runs.pure' hs₁ says_no
    | some f =>
      obtain ⟨F, hF, hFs, hFb, hEF⟩ := ho f rfl
      refine Runs.bind (runs_of_step (certs_mkProj (i := i) hs₁ (decodeN_ext hx₁ hsn) hF)) fun u s₂ _ hs₂ hx₂ hu => ?_
      have hPs : (Expr.proj SN i F).WScoped d := by simp only [Expr.WScoped]; exact hFs
      rcases hEF with rfl | ⟨j, W, rfl, hj⟩
      · exact (maskField_runs henv hs₂ hu hPs hFb ((hA.ext hx₁).ext hx₂) hl).mono fun _ _ _ h => h.weaken
      · exact (maskField_runs henv hs₂ hu hPs hFb ((hA.ext hx₁).ext hx₂) (X := []) hl).mono fun _ _ _ h =>
          h.mono (e := 1) fun B k g => ⟨k, Nat.le_succ k, .projVar hj hFb g⟩
  | const c us =>
    obtain ⟨K, US, hc, hus, rfl⟩ := sY
    exact maskConst_runs henv hs hov ht hc hus hA hl
  | sort u => obtain ⟨_, _, rfl⟩ := sY; exact (maskOther_runs hs hT' hA .sort).mono fun _ _ _ h => h.weaken
  | forallE _ _ => obtain ⟨_, _, _, _, rfl⟩ := sY; exact (maskOther_runs hs hT' hA .forallE).mono fun _ _ _ h => h.weaken
  | natLit n =>
    have hE : T = .lit (.natVal n) := sY
    subst hE; exact (maskOther_runs hs hT' hA .lit).mono fun _ _ _ h => h.weaken
  | strLit _ => obtain ⟨_, _, rfl⟩ := sY; exact (maskOther_runs hs hT' hA .lit).mono fun _ _ _ h => h.weaken

end Step

/-! ## The walk -/

/-- The walk's words: at most six arguments in the row, each below `m`; at most 1,024 steps left. -/
structure MWOk (m : Nat) (w : MW) : Prop where
  steps : w.steps ≤ maskSteps
  len : w.row.length ≤ 6
  lt : ∀ j ∈ w.row, j < m

/-- **A walk that ends with a yes**: its row holds what was in it, and `G` holds of the arguments in it. -/
def Got (m : Nat) (w : MW) (G : (Nat → Prop) → Prop) (r : Bool × MW) : Prop := r.1 = true → MWOk m r.2 ∧ (∀ j ∈ w.row, j ∈ r.2.row) ∧ G (· ∈ r.2.row)

section Walk

variable {P : Env} {fe : EnvV} {d m : Nat}

variable (P fe d m) in
/-- What the walk of a question place gives, for the arguments behind it too. -/
def PlaceRuns (go : Handle → List MV → MW → RM (Bool × MW)) : Prop := ∀ {s : RState} {t : Handle} {V : List MV} {w : MW} {T : Expr} {X : List XV}, KOKL P P fe s →
  MVR s.store d m (.clo t V true) (.clo T X) → MWOk m w →
  Runs P P fe s (go t V w) (fun _ r => Got m w (fun B => ∀ B' S, (∀ j, B j → B' j) → MTs P B' S → MTs P B' (.clo T X :: S)) r)

/-- **The arguments as question places.** -/
theorem maskAsk_runs {go : Handle → List MV → MW → RM (Bool × MW)} (hgo : PlaceRuns P fe d m go) : ∀ (A : List MV) {s : RState} {w : MW} {S : List XV}, KOKL P P fe s →
    MVRs s.store d m A S → MWOk m w → Runs P P fe s (maskAsk go A w) (fun _ r => Got m w (fun B => MTs P B S) r)
  | [], s, w, _, hs, .nil, hw => Runs.pure' hs fun _ => ⟨hw, fun _ h => h, .nil⟩
  | .hole j :: A, s, w, _, hs, .cons (.hole hj) hA, hw => by
    unfold maskAsk
    refine ite_runs (fun hjm => ?_) fun hjm => ite_runs (fun _ => Runs.pure' hs fun h => nomatch h) fun hlen => ?_
    · exact (maskAsk_runs hgo A hs hA hw).mono fun _ r _ h hr => by obtain ⟨g1, g2, g3⟩ := h hr; exact ⟨g1, g2, .hole (g2 j hjm) g3⟩
    · have hw' : MWOk m { w with row := w.row ++ [j] } := ⟨hw.steps, by
        have h1 := hw.len
        have h2 : w.row.length ≠ 6 := hlen
        rw [List.length_append]; simp only [List.length_cons, List.length_nil]; omega, fun i hi => by
        rcases List.mem_append.mp hi with hi | hi
        · exact hw.lt i hi
        · rw [List.mem_singleton.mp hi]; exact hj⟩
      exact (maskAsk_runs hgo A hs hA hw').mono fun _ r _ h hr => by
        obtain ⟨g1, g2, g3⟩ := h hr
        exact ⟨g1, fun i hi => g2 i (List.mem_append_left _ hi), .hole (g2 j (List.mem_append_right _ (List.mem_singleton.mpr rfl))) g3⟩
  | .clo t V false :: A, s, w, _, hs, .cons (.clo _ _ _ _ _ ho) hA, hw => by
    unfold maskAsk
    exact (maskAsk_runs hgo A hs hA hw).mono fun _ r _ h hr => by obtain ⟨g1, g2, g3⟩ := h hr; exact ⟨g1, g2, .shut (ho rfl) g3⟩
  | .clo t V true :: A, s, w, _, hs, .cons hv@(.clo _ _ _ _ _ _) hA, hw => by
    unfold maskAsk
    refine Runs.bind (hgo hs hv hw) fun r s₁ _ hs₁ hx₁ hr => ?_
    obtain ⟨b, w'⟩ := r
    dsimp only
    refine ite_runs (fun hb => ?_) fun _ => Runs.pure' hs₁ fun h => nomatch h
    obtain ⟨g1, g2, g3⟩ := hr hb
    exact (maskAsk_runs hgo A hs₁ (hA.ext hx₁) g1).mono fun _ r _ h hr => by
      obtain ⟨k1, k2, k3⟩ := h hr
      exact ⟨k1, fun j hj => k2 j (g2 j hj), g3 _ _ k2 k3⟩

/-- **The dispatcher.** -/
theorem maskDisp_runs (henv : EnvWF P) (hov : fe.ovl = []) {go : Handle → List MV → MW → RM (Bool × MW)} (hgo : PlaceRuns P fe d m go) : ∀ (n : Nat) {s : RState}
    {t : Handle} {V A : List MV} {p : MF} {w : MW} {T : Expr} {X S : List XV}, KOKL P P fe s → MVR s.store d m (.clo t V true) (.clo T X) → MVRs s.store d m A S →
    A.length ≤ 31 → MWOk m w → n ≤ maskSteps → Runs P P fe s (maskDisp fe go n t V A p w) (fun _ r => Got m w (fun B => ∃ k, k ≤ n ∧ MT P B p.pl k T X S) r)
  | 0, s, t, V, A, p, w, T, X, S, hs, _, _, _, _, _ => Runs.pure' hs fun h => nomatch h
  | n + 1, s, t, V, A, p, w, T, X, S, hs, hT, hA, hl, hw, hn => by
    unfold maskDisp
    refine Runs.bind (maskStep_runs henv hs hov hT hA hl) fun r s₁ _ hs₁ _ hr => ?_
    have hok : ∀ {w' : MW}, w'.row = w.row → w'.steps = n → MWOk m w' := fun h1 h2 => ⟨by rw [h2]; omega, by rw [h1]; exact hw.len, by rw [h1]; exact hw.lt⟩
    cases r with
    | disp t' V' A' p' w' =>
      obtain ⟨h1, h2, h3, T', X', S', h4, h5, h6⟩ := hr
      refine (maskDisp_runs henv hov hgo n hs₁ h4 h5 h3 (hok h1 h2) (by omega)).mono fun _ r _ h hb => ?_
      obtain ⟨g1, g2, k, g3, g4⟩ := h hb
      obtain ⟨k', g5, g6⟩ := h6 _ k g4
      exact ⟨g1, fun j hj => g2 j (by rw [h1]; exact hj), k', by omega, g6⟩
    | q A' w' =>
      obtain ⟨h1, h2, S', h3, h4⟩ := hr
      refine (maskAsk_runs hgo A' hs₁ h3 (hok h1 h2)).mono fun _ r _ h hb => ?_
      obtain ⟨g1, g2, g3⟩ := h hb
      obtain ⟨k', g5, g6⟩ := h4 _ g3
      exact ⟨g1, fun j hj => g2 j (by rw [h1]; exact hj), k', by omega, g6⟩
    | ret b w' =>
      refine Runs.pure' hs₁ fun hb => ?_
      obtain ⟨h1, h2, h3⟩ := hr hb
      obtain ⟨k', g5, g6⟩ := h3 (· ∈ w'.row)
      exact ⟨hok h1 h2, fun j hj => by rw [h1]; exact hj, k', by omega, g6⟩

/-- **The head of an application, variables followed.** -/
theorem maskHead_runs : ∀ (n : Nat) {s : RState} {t : Handle} {V : List MV} {T : Expr} {X : List XV}, KOKL P P fe s → MVR s.store d m (.clo t V true) (.clo T X) →
    Runs P P fe s (maskHead n t V) (fun st r => ∀ h, r = some h → ∃ H, st.decodeE h = some H ∧ (HeadE H → HeadOf T X H))
  | 0, _, _, _, _, _, _, _ => Runs.throw'
  | n + 1, s, t, V, T, X, hs, .clo ht hTs hb hlX hV _ => by
    have hup : ∀ {T H : Expr}, HeadOf T.getAppFn X H → HeadOf T X H := fun {T H} h => by
      induction T with
      | app f a ihf _ => exact .app (ihf h)
      | _ => exact h
    unfold maskHead
    refine rd_bind_appFn ht fun h hh => ?_
    obtain ⟨Y, hY⟩ := rd_view_some hh
    refine rd_bind_view hY ?_
    have sY := rd_shape hY hh
    cases Y with
    | bvar i =>
      have hE : T.getAppFn = .bvar i := sY
      dsimp only
      cases hi : V[i]? with
      | none => exact Runs.pure' hs fun _ h => nomatch h
      | some v =>
        obtain ⟨x, hx, hv⟩ := hV.get hi
        cases hv with
        | hole _ => exact Runs.pure' hs fun _ h => nomatch h
        | @clo t' V' o T' W h1 h2 h3 h4 h5 _ =>
          have hvar : ∀ {H : Expr}, HeadOf T' W H → HeadOf T X H := fun h => hup (by rw [hE]; exact .var hx h)
          obtain ⟨Z, hZ⟩ := rd_view_some h1
          refine rd_bind_view hZ ?_
          cases Z with
          | app _ _ =>
            refine (maskHead_runs n hs (.clo h1 h2 h3 h4 h5 (fun h => nomatch h))).mono fun st r _ h g e => ?_
            obtain ⟨H, g1, g2⟩ := h g e
            exact ⟨H, g1, fun hE => hvar (g2 hE)⟩
          | bvar _ => exact Runs.pure' hs fun _ h => nomatch h
          | _ => exact Runs.pure' hs fun g e => by cases e; exact ⟨T', h1, fun hE => hvar (.here hE)⟩
    | _ => exact Runs.pure' hs fun g e => by cases e; exact ⟨_, hh, fun hE => hup (.here hE)⟩

/-- **A question place as it stands.** -/
theorem maskStands_runs (n : Nat) {s : RState} {t : Handle} {V : List MV} {T : Expr} {X : List XV} (hs : KOKL P P fe s) (hT : MVR s.store d m (.clo t V true) (.clo T X)) :
    Runs P P fe s (maskStands fe n t V) (fun _ r => ∀ b, r = some b → ∃ F B H, T = .app F B ∧ HeadOf F X H ∧ RecSays P H b) := by
  unfold maskStands
  have hT' := hT
  cases hT with
  | clo ht _ _ _ _ _ =>
  obtain ⟨Y, hY⟩ := rd_view_some ht
  refine rd_bind_view hY ?_
  have sY := rd_shape hY ht
  cases Y with
  | app f a =>
    obtain ⟨F, B, -, -, rfl⟩ := sY
    refine Runs.bind (maskHead_runs n hs hT') fun o s₁ _ hs₁ _ ho => ?_
    cases o with
    | none => exact Runs.pure' hs₁ fun _ h => nomatch h
    | some h =>
      obtain ⟨H, hH, hO⟩ := ho h rfl
      obtain ⟨Z, hZ⟩ := rd_view_some hH
      refine rd_bind_view hZ ?_
      have sZ := rd_shape hZ hH
      have hin : HeadE H → HeadOf F X H := fun hE => by
        cases hO hE with
        | here hE' => exact hE'.elim
        | app h => exact h
      have hk : HeadE H → Runs P P fe s₁ (maskKnown fe h) (fun _ r => ∀ b, r = some b → ∃ F' B' H, Expr.app F B = .app F' B' ∧ HeadOf F' X H ∧ RecSays P H b) :=
        fun hE => (maskKnown_runs hs₁ hH).mono fun _ r _ g b e => ⟨F, B, H, rfl, hin hE, g b e⟩
      cases Z with
      | const _ _ => obtain ⟨_, _, _, _, rfl⟩ := sZ; exact hk trivial
      | fvar _ _ => obtain ⟨_, _, rfl⟩ := sZ; exact hk trivial
      | proj _ _ _ => obtain ⟨_, _, _, _, rfl⟩ := sZ; exact hk trivial
      | _ => exact Runs.pure' hs₁ fun _ h => nomatch h
  | _ => exact Runs.pure' hs fun _ h => nomatch h

/-- **The question places, with `lv` heads more.** -/
theorem maskPlace_runs (henv : EnvWF P) (hov : fe.ovl = []) (lv : Nat) : PlaceRuns P fe d m (maskPlace fe lv) := by
  induction lv with
  | zero => intro s t V w T X hs _ _; exact Runs.pure' hs fun h => nomatch h
  | succ lv ih =>
    intro s t V w T X hs hT hw
    unfold maskPlace
    refine Runs.bind (maskStands_runs _ hs hT) fun o s₁ _ hs₁ hx₁ ho => ?_
    cases o with
    | none => exact Runs.pure' hs₁ fun h => nomatch h
    | some b =>
      obtain ⟨F, B, H, rfl, h1, h2⟩ := ho b rfl
      cases b with
      | true => exact Runs.pure' hs₁ fun _ => ⟨hw, fun _ h => h, fun B' S _ h => .proof h1 h2 h⟩
      | false =>
        refine (maskDisp_runs henv hov ih w.steps hs₁ (hT.ext hx₁) .nil (Nat.zero_le _) hw hw.steps).mono fun _ r _ h hb => ?_
        obtain ⟨g1, g2, k, g3, g4⟩ := h hb
        exact ⟨g1, g2, fun B' S hB h => .place h1 h2 (Nat.le_trans g3 hw.steps) (MT.mono hB g4) h⟩

/-- **THE WALK LEAVES ITS TRACE**: where it ends with a yes, the row is right for `W` before `m` open arguments. -/
theorem maskWalkH_runs (henv : EnvWF P) {s₀ : RState} {W : Handle} {WE : Expr} (hs : KOKL P P fe s₀) (hov : fe.ovl = []) (hW : s₀.store.decodeE W = some WE)
    (hWs : WE.WScoped d) (hr : s₀.store.lbr W = 0) (hm : m ≤ 16) :
    Runs P P fe s₀ (maskWalkH fe W m) (fun _ r => r.1 = true → MaskRow P WE m r.2.row) := by
  have hb := closed_of_lbr hs.wf hW hr
  unfold maskWalkH maskHoles
  refine (maskDisp_runs (d := d) (m := m) henv hov (maskPlace_runs henv hov maskLevels) maskSteps hs (.clo (X := []) hW hWs hb (Nat.zero_le _) .nil (fun h => nomatch h))
    (holes_rel fun j hj => List.mem_range.mp hj) (by rw [List.length_map, List.length_range]; omega) ⟨Nat.le_refl _, Nat.zero_le _, fun _ h => by simp at h⟩
    (Nat.le_refl _)).mono fun _ r _ h hb' => ?_
  obtain ⟨g1, -, k, g2, g3⟩ := h hb'
  exact ⟨hb, g1.lt, g1.len, k, g2, g3⟩

end Walk

end ConLecheX86.Link.Head

namespace ConLecheX86.Link.M3c

open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link.Head

/-- **The walk's link as the kept field asks for it**, at every state, depth and number of arguments. -/
theorem walkOK {P : Env} {fe : EnvV} : ∀ {s : RState} {w m d : Nat} {W : Expr}, EnvWF P → KOKL P P fe s → fe.ovl = [] → s.store.decodeE w = some W →
    s.store.lbr w = 0 → Expr.WScoped d W → m ≤ 16 → Runs P P fe s (maskWalkH fe w m) (fun _ r => r.1 = true → MaskRow P W m r.2.row) :=
  fun henv hs hov hW hr hWs hm => maskWalkH_runs henv hs hov hW hWs hr hm

end ConLecheX86.Link.M3c
