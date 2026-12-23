module

public import ConLecheX86.F2.Models.Head.Steps
public import ConLecheX86.M3a.RedLink
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.InferLemmas

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLecheX86.Model ConLecheX86.Link

/-- A term with at most `n` loose variables, its free variables below `d`. -/
structure Good (d n : Nat) (X : Expr) : Prop where
  bound : X.looseBVarsBounded n = true
  scope : X.WScoped d

namespace Good

variable {d n : Nat}

theorem mono {m : Nat} {X : Expr} (h : Good d n X) (hm : n ≤ m) : Good d m X := ⟨Expr.looseBVarsBounded_mono hm h.bound, h.scope⟩

/-- A closed term is what it is under every environment. -/
theorem closed {X : Expr} (h : Good d 0 X) (V : List Expr) : X.instantiateList V = X := Expr.instantiateList_eq_self h.bound

theorem app {F A : Expr} : Good d n (.app F A) ↔ Good d n F ∧ Good d n A := by
  constructor
  · rintro ⟨h1, h2⟩
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h1
    simp only [Expr.WScoped] at h2
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by simp [Expr.looseBVarsBounded, h1.bound, h2.bound], by simp only [Expr.WScoped]; exact ⟨h1.scope, h2.scope⟩⟩

theorem lam {T B : Expr} (h : Good d n (.lam T B)) : Good d (n + 1) B := by
  obtain ⟨h1, h2⟩ := h
  simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h1
  simp only [Expr.WScoped] at h2
  exact ⟨h1.2, h2.2⟩

theorem letE {T V B : Expr} (h : Good d n (.letE T V B)) : Good d n V ∧ Good d (n + 1) B := by
  obtain ⟨h1, h2⟩ := h
  simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h1
  simp only [Expr.WScoped] at h2
  exact ⟨⟨h1.1.2, h2.2.1⟩, ⟨h1.2, h2.2.2⟩⟩

theorem proj {SN : Name} {i : Nat} {P : Expr} (h : Good d n (.proj SN i P)) : Good d n P := by
  obtain ⟨h1, h2⟩ := h
  simp only [Expr.looseBVarsBounded] at h1
  simp only [Expr.WScoped] at h2
  exact ⟨h1, h2⟩

theorem const {K : Name} {us : List Level} : Good d n (.const K us) :=
  ⟨by simp [Expr.looseBVarsBounded], by simp [Expr.WScoped]⟩

theorem mkAppN {S : List Expr} : ∀ {F : Expr}, Good d n (Expr.mkAppN F S) ↔ Good d n F ∧ ∀ A ∈ S, Good d n A := by
  induction S with
  | nil => intro F; simp [Expr.mkAppN]
  | cons a S ih =>
    intro F
    show Good d n (Expr.mkAppN (.app F a) S) ↔ _
    rw [ih, app]
    simp [and_assoc]

/-- Closed values put in for all the loose variables leave a closed term. -/
theorem inst {V : List Expr} (hV : ∀ v ∈ V, Good d 0 v) : ∀ {T : Expr} {m : Nat}, Good d (m + V.length) T → Good d m (T.instantiateList V m) := by
  induction V with
  | nil => intro T m h; rw [Expr.instantiateList_nil]; exact h
  | cons v V ih =>
    intro T m h
    rw [Expr.instantiateList_cons]
    have h' := ih (fun w hw => hV w (by simp [hw])) (T := T) (m := m + 1)
      (by rw [show m + 1 + V.length = m + (v :: V).length by simp; omega]; exact h)
    have hv := hV v (by simp)
    exact ⟨Expr.looseBVarsBounded_instantiate1_gen hv.bound h'.bound,
      Expr.WScoped.instantiate1_gen hv.scope m h'.scope⟩

theorem inst0 {V : List Expr} {T : Expr} (hV : ∀ v ∈ V, Good d 0 v) (h : Good d V.length T) : Good d 0 (T.instantiateList V) :=
  inst hV (by rw [Nat.zero_add]; exact h)

end Good

/-- A closed value under a loose variable. -/
theorem inst_bvar {V : List Expr} {j : Nat} {X : Expr} (hj : V[j]? = some X) (hX : X.looseBVarsBounded 0 = true) :
    (Expr.bvar j).instantiateList V = X := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  rw [Expr.instantiateList]
  simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hlt, ↓reduceDIte]
  exact Expr.instantiateList_eq_self hX

/-! ## Slots and the state -/

/-- A value of an environment, or an argument: a node, or a node under an environment, not built. -/
inductive Slot where
  | node (h : Handle)
  | clo (t : Handle) (E : List Slot)

mutual
/-- **The term a slot stands for**, in a store. -/
inductive SlotReads (st : Store) (d : Nat) : Slot → Expr → Prop
  | node {h : Handle} {X : Expr} : st.decodeE h = some X → Good d 0 X → SlotReads st d (.node h) X
  | clo {t : Handle} {E : List Slot} {T : Expr} {V : List Expr} :
      st.decodeE t = some T → SlotsRead st d E V → Good d V.length T → SlotReads st d (.clo t E) (T.instantiateList V)
/-- The terms a list of slots stands for. -/
inductive SlotsRead (st : Store) (d : Nat) : List Slot → List Expr → Prop
  | nil : SlotsRead st d [] []
  | cons {s : Slot} {E : List Slot} {X : Expr} {V : List Expr} : SlotReads st d s X → SlotsRead st d E V → SlotsRead st d (s :: E) (X :: V)
end

/-- The state: a node, the environment of its loose variables, the arguments behind it. -/
structure HState where
  t : Handle
  E : List Slot
  S : List Slot

/-- **The term a state stands for.** -/
def HState.Reads (st : Store) (d : Nat) (σ : HState) (X : Expr) : Prop :=
  ∃ T V A, st.decodeE σ.t = some T ∧ Good d V.length T ∧ SlotsRead st d σ.E V ∧ SlotsRead st d σ.S A ∧ X = Expr.mkAppN (T.instantiateList V) A

section Read

variable {st : Store} {d : Nat}

mutual
/-- What a slot stands for is closed. -/
theorem SlotReads.good : ∀ {s : Slot} {X : Expr}, SlotReads st d s X → Good d 0 X
  | _, _, .node _ h => h
  | _, _, .clo _ hE h => Good.inst0 (SlotsRead.good hE) h
theorem SlotsRead.good : ∀ {E : List Slot} {V : List Expr}, SlotsRead st d E V → ∀ v ∈ V, Good d 0 v
  | _, _, .nil, _, hv => absurd hv (by simp)
  | _, _, .cons h hE, v, hv => by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact SlotReads.good h
    · exact SlotsRead.good hE v hv
end

mutual
/-- A slot keeps its reading when the store grows. -/
theorem SlotReads.ext {st' : Store} (hx : st.Ext st') : ∀ {s : Slot} {X : Expr}, SlotReads st d s X → SlotReads st' d s X
  | _, _, .node h hg => .node (decodeE_ext hx h) hg
  | _, _, .clo h hE hg => .clo (decodeE_ext hx h) (SlotsRead.ext hx hE) hg
theorem SlotsRead.ext {st' : Store} (hx : st.Ext st') : ∀ {E : List Slot} {V : List Expr}, SlotsRead st d E V → SlotsRead st' d E V
  | _, _, .nil => .nil
  | _, _, .cons h hE => .cons (SlotReads.ext hx h) (SlotsRead.ext hx hE)
end

theorem SlotsRead.length : ∀ {E : List Slot} {V : List Expr}, SlotsRead st d E V → V.length = E.length
  | _, _, .nil => rfl
  | _, _, .cons _ hE => by simp [SlotsRead.length hE]

theorem SlotsRead.get : ∀ {E : List Slot} {V : List Expr} {j : Nat} {s : Slot}, SlotsRead st d E V → E[j]? = some s →
    ∃ X, V[j]? = some X ∧ SlotReads st d s X
  | _, _, 0, _, .cons h _, hj => by simp only [List.getElem?_cons_zero, Option.some.injEq] at hj ⊢; subst hj; exact ⟨_, rfl, h⟩
  | _, _, j + 1, _, .cons _ hE, hj => by simp only [List.getElem?_cons_succ] at hj ⊢; exact SlotsRead.get hE hj

theorem SlotsRead.append : ∀ {E F : List Slot} {V W : List Expr}, SlotsRead st d E V → SlotsRead st d F W → SlotsRead st d (E ++ F) (V ++ W)
  | _, _, _, _, .nil, hF => hF
  | _, _, _, _, .cons h hE, hF => .cons h (SlotsRead.append hE hF)

theorem HState.Reads.ext {st' : Store} (hx : st.Ext st') {σ : HState} {X : Expr} (h : σ.Reads st d X) : σ.Reads st' d X := by
  obtain ⟨T, V, A, h1, h2, h3, h4, h5⟩ := h
  exact ⟨T, V, A, decodeE_ext hx h1, h2, h3.ext hx, h4.ext hx, h5⟩

/-- What a state stands for is closed. -/
theorem HState.Reads.good {σ : HState} {X : Expr} (h : σ.Reads st d X) : Good d 0 X := by
  obtain ⟨T, V, A, -, h2, h3, h4, rfl⟩ := h
  exact Good.mkAppN.mpr ⟨Good.inst0 h3.good h2, h4.good⟩

/-- **The start**: a closed node under any environment, no argument. -/
theorem HState.reads_start {t : Handle} {T : Expr} (h : st.decodeE t = some T) (hg : Good d 0 T) : HState.Reads st d ⟨t, [], []⟩ T :=
  ⟨T, [], [], h, hg, .nil, .nil, (Expr.instantiateList_nil T 0).symm⟩

/-- A closed node at the head keeps the environment that stands there. -/
theorem HState.reads_closed {t : Handle} {E S : List Slot} {T : Expr} {V A : List Expr} (h : st.decodeE t = some T) (hg : Good d 0 T)
    (hE : SlotsRead st d E V) (hS : SlotsRead st d S A) : HState.Reads st d ⟨t, E, S⟩ (Expr.mkAppN T A) :=
  ⟨T, V, A, h, hg.mono (Nat.zero_le _), hE, hS, by rw [hg.closed]⟩

/-- A slot at the head, the arguments behind it. -/
theorem HState.reads_slot {s : Slot} {E S : List Slot} {X : Expr} {V A : List Expr} (h : SlotReads st d s X)
    (hE : SlotsRead st d E V) (hS : SlotsRead st d S A) :
    ∀ σ, (match s with | .node h => ⟨h, E, S⟩ | .clo t F => ⟨t, F, S⟩ : HState) = σ → σ.Reads st d (Expr.mkAppN X A) := by
  rintro _ rfl
  cases h with
  | node h hg => exact HState.reads_closed h hg hE hS
  | clo h hF hg => exact ⟨_, _, A, h, hg, hF, hS, rfl⟩

end Read

end ConLecheX86.Link.Head
