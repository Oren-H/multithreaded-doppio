-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.F2.Models.StrictLink
public import ConLeche.Verify.Cached.DiscC5

@[expose] public section

namespace ConLecheX86.Link

open ConLeche

variable {mode : CheckMode} {eager : Bool} {env : Env}

/-- con-leche's comparison answers `true` on equal terms (its first test). -/
theorem isDefEqCore_self (d : Nat) (x : Expr) : isDefEqCore mode eager env d x x = .ok true := by
  rw [isDefEqCore_unfold]; unfold defeqBody; simp; rfl

/-- The number of leading arrows. -/
def arrows : Expr → Nat
  | .forallE _ b => arrows b + 1
  | _ => 0

/-- The entries are free variables. -/
def AllFvars (vs : List Expr) : Prop := ∀ v ∈ vs, ∃ i t, v = Expr.fvar i t

theorem arrows_instantiateList {vs : List Expr} (hvs : AllFvars vs) : ∀ (e : Expr) (c : Nat),
    arrows (e.instantiateList vs c) = arrows e := by
  intro e
  induction e with
  | forallE t b _ ihb => intro c; rw [Expr.instantiateList, arrows, arrows, ihb]
  | bvar i =>
    intro c
    rw [Expr.instantiateList]
    split
    · rfl
    · split
      · obtain ⟨j, t, h⟩ := hvs _ (List.getElem_mem (by assumption))
        rw [h, Expr.instantiateList]; rfl
      · rfl
  | _ => intro c; first | rfl | (rw [Expr.instantiateList]; done) | (rw [Expr.instantiateList]; rfl)

/-- Two different arrows are compared by `defeqBinders` from the outermost level. -/
theorem isDefEqCore_forallE {d : Nat} {A₁ B₁ A₂ B₂ : Expr}
    (h : (Expr.forallE A₁ B₁ == Expr.forallE A₂ B₂) = false) :
    isDefEqCore mode eager env d (.forallE A₁ B₁) (.forallE A₂ B₂)
      = defeqBinders mode (pureFns mode eager env) false bindersFuel d [] A₁ B₁ A₂ B₂ := by
  have hc : ∀ A B : Expr, ∀ o, ctorTargetFor env eager o (.forallE A B) = none := by
    intro A B o
    unfold ctorTargetFor ctorTarget
    simp [Expr.getAppFn]
  rw [isDefEqCore_unfold]
  unfold defeqBody
  rw [hc, hc]
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  unfold defeqLazy quickDefEq
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  cases defeqBinders mode (pureFns mode eager env) false bindersFuel d [] A₁ B₁ A₂ B₂ <;> rfl

theorem defeqBindersInner_true_iff {d : Nat} {x y : Expr} :
    defeqBindersInner mode (pureFns mode eager env) false d x y = .ok true
      ↔ isDefEqCore mode eager env (d + 1) x y = .ok true := by
  unfold defeqBindersInner
  show (isDefEqCore mode eager env (d + 1) x y >>= _) = _ ↔ _
  cases isDefEqCore mode eager env (d + 1) x y with
  | error e => constructor <;> intro h <;> cases h
  | ok b => cases b <;> simp [pure, Except.pure, bind, Except.bind]

theorem defeqDomain_true_iff {d : Nat} {fvs : List Expr} {A₁ A₂ : Expr} :
    defeqDomain (pureFns mode eager env) d fvs A₁ A₂ (A₂.instantiateList fvs) = .ok true
      ↔ isDefEqCore mode eager env d (A₁.instantiateList fvs) (A₂.instantiateList fvs) = .ok true := by
  unfold defeqDomain
  split
  · rename_i h
    rw [eq_of_beq h]
    exact ⟨fun _ => isDefEqCore_self d _, fun _ => rfl⟩
  · exact Iff.rfl

/-- The answer `true` at one level: the domains' and the opened bodies' answers are `true`, whatever the descent budget and
however many levels are peeled below. -/
theorem defeqBinders_true_iff : ∀ (n fuel d : Nat) (fvs : List Expr) (A₁ B₁ A₂ B₂ : Expr), arrows B₁ = n → AllFvars fvs →
    (defeqBinders mode (pureFns mode eager env) false fuel d fvs A₁ B₁ A₂ B₂ = .ok true ↔
      isDefEqCore mode eager env d (A₁.instantiateList fvs) (A₂.instantiateList fvs) = .ok true ∧
      isDefEqCore mode eager env (d + 1) (B₁.instantiateList (.fvar d (A₂.instantiateList fvs) :: fvs))
        (B₂.instantiateList (.fvar d (A₂.instantiateList fvs) :: fvs)) = .ok true) := by
  intro n
  induction n with
  | zero =>
    intro fuel d fvs A₁ B₁ A₂ B₂ hn hvs
    have hp : Expr.binderPair? false B₁ B₂ = none := by
      cases B₁ <;> first | rfl | (simp [arrows] at hn)
    have key : defeqBinders mode (pureFns mode eager env) false fuel d fvs A₁ B₁ A₂ B₂ = (do
        unless ← defeqDomain (pureFns mode eager env) d fvs A₁ A₂ (A₂.instantiateList fvs) do return false
        ConLeche.Cached.bindersLeafP (pureFns mode eager env) mode false d (.fvar d (A₂.instantiateList fvs) :: fvs) B₁ B₂ :
          CheckM Bool) := by
      cases fuel with
      | zero => exact ConLeche.Cached.defeqBinders_zero _ _ _ _ _ _ _ _
      | succ f => rw [ConLeche.Cached.defeqBinders_succ]; unfold ConLeche.Cached.bindersStepP; rw [hp]
    rw [key, ← defeqDomain_true_iff, ← defeqBindersInner_true_iff]
    unfold ConLeche.Cached.bindersLeafP
    cases defeqDomain (pureFns mode eager env) d fvs A₁ A₂ (A₂.instantiateList fvs) with
    | error e => simp [bind, Except.bind]
    | ok b => cases b <;> simp [bind, Except.bind, pure, Except.pure]
  | succ n ih =>
    intro fuel d fvs A₁ B₁ A₂ B₂ hn hvs
    obtain ⟨X₁, Y₁, rfl⟩ : ∃ X Y, B₁ = Expr.forallE X Y := by
      cases B₁ <;> first | exact ⟨_, _, rfl⟩ | (simp [arrows] at hn)
    have hn1 : arrows Y₁ = n := by simpa [arrows] using hn
    have hvs' : AllFvars (Expr.fvar d (A₂.instantiateList fvs) :: fvs) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨_, _, rfl⟩
      · exact hvs v hv
    have leaf : ∀ B₂ : Expr, ((do
        unless ← defeqDomain (pureFns mode eager env) d fvs A₁ A₂ (A₂.instantiateList fvs) do return false
        ConLeche.Cached.bindersLeafP (pureFns mode eager env) mode false d (.fvar d (A₂.instantiateList fvs) :: fvs)
          (.forallE X₁ Y₁) B₂ : CheckM Bool) = .ok true ↔
        isDefEqCore mode eager env d (A₁.instantiateList fvs) (A₂.instantiateList fvs) = .ok true ∧
        isDefEqCore mode eager env (d + 1)
          ((Expr.forallE X₁ Y₁).instantiateList (.fvar d (A₂.instantiateList fvs) :: fvs))
          (B₂.instantiateList (.fvar d (A₂.instantiateList fvs) :: fvs)) = .ok true) := by
      intro B₂
      rw [← defeqDomain_true_iff, ← defeqBindersInner_true_iff]
      unfold ConLeche.Cached.bindersLeafP
      cases defeqDomain (pureFns mode eager env) d fvs A₁ A₂ (A₂.instantiateList fvs) with
      | error e => simp [bind, Except.bind]
      | ok b => cases b <;> simp [bind, Except.bind, pure, Except.pure]
    cases fuel with
    | zero => rw [ConLeche.Cached.defeqBinders_zero]; exact leaf B₂
    | succ f =>
      rw [ConLeche.Cached.defeqBinders_succ]
      unfold ConLeche.Cached.bindersStepP
      by_cases hB : ∃ X Y, B₂ = Expr.forallE X Y
      · obtain ⟨X₂, Y₂, rfl⟩ := hB
        generalize hgV : (Expr.fvar d (A₂.instantiateList fvs) :: fvs) = V at *
        have h1 := ih f (d + 1) V X₁ Y₁ X₂ Y₂ hn1 hvs'
        have h2 : isDefEqCore mode eager env (d + 1) ((Expr.forallE X₁ Y₁).instantiateList V)
            ((Expr.forallE X₂ Y₂).instantiateList V) = .ok true ↔
            isDefEqCore mode eager env (d + 1) (X₁.instantiateList V) (X₂.instantiateList V) = .ok true ∧
            isDefEqCore mode eager env (d + 1 + 1)
              (Y₁.instantiateList (.fvar (d + 1) (X₂.instantiateList V) :: V))
              (Y₂.instantiateList (.fvar (d + 1) (X₂.instantiateList V) :: V)) = .ok true := by
          rw [Expr.instantiateList, Expr.instantiateList, Expr.instantiateList_cons, Expr.instantiateList_cons]
          by_cases heq : (Expr.forallE (X₁.instantiateList V) (Y₁.instantiateList V 1)
              == Expr.forallE (X₂.instantiateList V) (Y₂.instantiateList V 1)) = true
          · have he := eq_of_beq heq
            injection he with he1 he2
            rw [he1, he2]
            exact ⟨fun _ => ⟨isDefEqCore_self _ _, isDefEqCore_self _ _⟩, fun _ => isDefEqCore_self _ _⟩
          · rw [isDefEqCore_forallE (by simpa using heq),
              ih bindersFuel (d + 1) [] _ _ _ _ (by rw [arrows_instantiateList hvs', hn1]) (by intro v hv; cases hv)]
            simp only [Expr.instantiateList_nil, instList_single]
        have h3 : Expr.binderPair? false (Expr.forallE X₁ Y₁) (Expr.forallE X₂ Y₂) = some (X₁, Y₁, X₂, Y₂) := rfl
        rw [h3, h2, ← h1, ← defeqDomain_true_iff]
        cases defeqDomain (pureFns mode eager env) d fvs A₁ A₂ (A₂.instantiateList fvs) with
        | error e => simp [bind, Except.bind]
        | ok b => cases b <;> simp [bind, Except.bind, pure, Except.pure]
      · have hp : Expr.binderPair? false (Expr.forallE X₁ Y₁) B₂ = none := by
          cases B₂ <;> first | rfl | exact absurd ⟨_, _, rfl⟩ hB
        rw [hp]
        exact leaf B₂

/-- **Two arrows with one domain are compared by their bodies**: a yes for the bodies opened with the variable is a yes for
the arrows. -/
theorem isDefEqCore_forallE_of_body {d : Nat} {A X Y : Expr}
    (h : isDefEqCore mode eager env (d + 1) (X.instantiate1 (.fvar d A)) (Y.instantiate1 (.fvar d A)) = .ok true) :
    isDefEqCore mode eager env d (.forallE A X) (.forallE A Y) = .ok true := by
  by_cases heq : (Expr.forallE A X == Expr.forallE A Y) = true
  · rw [eq_of_beq heq]; exact isDefEqCore_self _ _
  · rw [isDefEqCore_forallE (by simpa using heq),
      defeqBinders_true_iff _ _ _ _ _ _ _ _ rfl (by intro v hv; cases hv)]
    simp only [Expr.instantiateList_nil, instList_single]
    exact ⟨isDefEqCore_self _ _, h⟩

/-! ## A telescope against a nest of arrows -/

/-- The arrows over `X` whose domains are the entries, the newest (innermost) first. -/
def nestN : List Expr → Expr → Expr
  | [], X => X
  | A :: rest, X => nestN rest (.forallE A X)

theorem nestN_append (l : List Expr) (A X : Expr) : nestN (l ++ [A]) X = .forallE A (nestN l X) := by
  induction l generalizing X with
  | nil => rfl
  | cons B l ih => exact ih _

/-- The raw domains (newest first) against the opened ones: each opened one is the raw one under the variables outside it, and it is the
type of its own variable. -/
def PStk (d : Nat) (FV : List Expr) : List Expr → List Expr → Prop
  | [], [] => True
  | A :: rest, TYO :: REST =>
      TYO = A.instantiateList (FV.take rest.length).reverse ∧
      FV[rest.length]? = some (.fvar (d + rest.length) TYO) ∧ PStk d FV rest REST
  | _, _ => False

theorem PStk.length {d : Nat} {FV : List Expr} : ∀ {AS STK : List Expr}, PStk d FV AS STK → AS.length = STK.length
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: _, _ :: _, h => by simp [PStk.length h.2.2]

/-- Every free variable of `e` with the index of an entry of `FV` is that entry. -/
def LeafAt (d : Nat) (FV : List Expr) (e : Expr) : Prop :=
  ∀ l ∈ e.fvarLeaves, ∀ m ty, FV[m]? = some (.fvar (d + m) ty) → l.1 = d + m → l.2 = ty

/-- The variables of a telescope at depth `d`: binder `m` is `fvar (d + m)` over a type that is scoped below it, has no loose variable,
and holds the variables outside it as they are. -/
def TeleOK (d : Nat) (FV : List Expr) : Prop :=
  ∀ m x, FV[m]? = some x → ∃ ty, x = .fvar (d + m) ty ∧ Expr.WScoped (d + m) ty ∧ ty.looseBVarsBounded 0 = true ∧ LeafAt d FV ty

theorem LeafAt.push {d : Nat} {FV : List Expr} {e x : Expr} (h : LeafAt d FV e) (hw : Expr.WScoped (d + FV.length) e) :
    LeafAt d (FV ++ [x]) e := by
  intro l hl m ty hm hlm
  rcases Nat.lt_or_ge m FV.length with hlt | hge
  · rw [List.getElem?_append_left hlt] at hm
    exact h l hl m ty hm hlm
  · have := (Expr.WScoped_leaves e hw l hl).1
    omega

/-- One more variable. -/
theorem TeleOK.push {d : Nat} {FV : List Expr} {T : Expr} (h : TeleOK d FV) (hw : Expr.WScoped (d + FV.length) T)
    (hb : T.looseBVarsBounded 0 = true) (hl : LeafAt d FV T) : TeleOK d (FV ++ [.fvar (d + FV.length) T]) := by
  intro m x hm
  rcases Nat.lt_or_ge m FV.length with hlt | hge
  · rw [List.getElem?_append_left hlt] at hm
    obtain ⟨ty, hx, hwt, hbt, hlt'⟩ := h m x hm
    exact ⟨ty, hx, hwt, hbt, hlt'.push (Expr.WScoped.mono (by omega) hwt)⟩
  · have hm' : m = FV.length := by
      have := (List.getElem?_eq_some_iff.mp hm).1
      simp at this; omega
    subst hm'
    simp only [List.getElem?_concat_length, Option.some.injEq] at hm
    subst hm
    exact ⟨T, rfl, hw, hb, hl.push hw⟩

/-- The opened body: its leaves are the closed-over body's or the new variable's. -/
theorem LeafAt.open {d : Nat} {FV : List Expr} {B T : Expr} (hB : LeafAt d FV B) (hT : LeafAt d FV T)
    (hwB : Expr.WScoped (d + FV.length) B) (hwT : Expr.WScoped (d + FV.length) T) :
    LeafAt d (FV ++ [.fvar (d + FV.length) T]) (B.instantiate1 (.fvar (d + FV.length) T)) := by
  intro l hl m ty hm hlm
  rcases Expr.fvarLeaves_instantiate1 B 0 hl with h | h
  · exact hB.push hwB l h m ty hm hlm
  · simp only [Expr.fvarLeaves, List.mem_cons] at h
    rcases h with rfl | h
    · have hm' : m = FV.length := by simp only at hlm; omega
      subst hm'
      simp only [List.getElem?_concat_length, Option.some.injEq, Expr.fvar.injEq, true_and] at hm
      exact hm
    · exact hT.push hwT l h m ty hm hlm

/-- **The comparison folded outwards**: when the comparison accepts the body's type `BT` against the arrows' body `X` under the telescope's
variables, it accepts the closed type against the arrows. -/
theorem wrap_accepts {d : Nat} {FV : List Expr} (hT : TeleOK d FV) :
    ∀ (AS STK : List Expr) (BT X v : Expr), PStk d FV AS STK → BT.looseBVarsBounded 0 = true → LeafAt d FV BT →
      isDefEqCore mode eager env (d + AS.length) BT (X.instantiateList (FV.take AS.length).reverse) = .ok true →
      inferLamsWrap d STK (AS.length - 1) BT = .ok v →
      isDefEqCore mode eager env d v (nestN AS X) = .ok true := by
  intro AS
  induction AS with
  | nil =>
    intro STK BT X v hp _ _ hd hv
    cases STK with
    | cons _ _ => exact hp.elim
    | nil =>
      have : BT = v := by injection hv
      subst this
      simpa [Expr.instantiateList_nil, nestN] using hd
  | cons A rest ih =>
    intro STK BT X v hp hb hl hd hv
    cases STK with
    | nil => exact hp.elim
    | cons TYO REST =>
      obtain ⟨hTY, hfv, hp'⟩ := hp
      obtain ⟨ty, hty, hwty, hbty, hlty⟩ := hT _ _ hfv
      injection hty with _ hty
      subst hty
      have htake : (FV.take (rest.length + 1)).reverse
          = Expr.fvar (d + rest.length) TYO :: (FV.take rest.length).reverse := by
        rw [List.take_add_one, hfv]; simp
      have hcons : Expr.fvarConsistent (d + rest.length) TYO BT :=
        Expr.fvarConsistent_of_leafCond BT (fun l hl' hi => hl l hl' _ _ hfv hi)
      refine ih REST (.forallE TYO (BT.abstract1 (d + rest.length))) (.forallE A X) v hp' ?_ ?_ ?_ hv
      · simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
        exact ⟨hbty, looseBVarsBounded_abstract1 BT 0 hb⟩
      · intro l hl'
        simp only [Expr.fvarLeaves, List.mem_append] at hl'
        rcases hl' with h | h
        · exact hlty l h
        · exact hl l (Expr.fvarLeaves_abstract1_sub BT 0 h)
      · rw [Expr.instantiateList, ← hTY]
        refine isDefEqCore_forallE_of_body ?_
        rw [abstract1_instantiate1 BT 0 hcons hb, ← Expr.instantiateList_cons, ← htake]
        simpa [Nat.add_assoc] using hd

/-- **Opening then closing**, for a term scoped below the telescope: `abstractRange_instantiateList_fvars` with free variables below `d`. -/
theorem abstractRange_instantiateList_scoped {d j : Nat} {vs : List Expr} (hlen : vs.length = j)
    (hvs : ∀ m (hm : m < vs.length), ∃ ty, vs[m] = Expr.fvar (d + (j - 1 - m)) ty) :
    ∀ (A : Expr) (c : Nat), Expr.WScoped d A → A.looseBVarsBounded (c + j) = true →
      (A.instantiateList vs c).abstractRange d j c = A := by
  intro A
  induction A with
  | fvar i ty _ =>
    intro c hw _
    simp only [Expr.WScoped] at hw
    rw [Expr.instantiateList, Expr.abstractRange, ite_eq_right (by omega)]
  | bvar i => intro c _ hb; exact abstractRange_instantiateList_fvars hlen hvs _ c rfl hb
  | sort u => intro c _ _; rw [Expr.instantiateList, Expr.abstractRange]
  | const n us => intro c _ _; rw [Expr.instantiateList, Expr.abstractRange]
  | lit l => intro c _ _; rw [Expr.instantiateList, Expr.abstractRange]
  | app f a ihf iha =>
    intro c hw hb
    simp only [Expr.WScoped] at hw
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    rw [Expr.instantiateList, Expr.abstractRange, ihf c hw.1 hb.1, iha c hw.2 hb.2]
  | lam ty body iht ihb =>
    intro c hw hb
    simp only [Expr.WScoped] at hw
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    rw [Expr.instantiateList, Expr.abstractRange, iht c hw.1 hb.1,
      ihb (c + 1) hw.2 (by rw [show c + 1 + j = c + j + 1 by omega]; exact hb.2)]
  | forallE ty body iht ihb =>
    intro c hw hb
    simp only [Expr.WScoped] at hw
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    rw [Expr.instantiateList, Expr.abstractRange, iht c hw.1 hb.1,
      ihb (c + 1) hw.2 (by rw [show c + 1 + j = c + j + 1 by omega]; exact hb.2)]
  | letE ty v body iht ihv ihb =>
    intro c hw hb
    simp only [Expr.WScoped] at hw
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    rw [Expr.instantiateList, Expr.abstractRange, iht c hw.1 hb.1.1, ihv c hw.2.1 hb.1.2,
      ihb (c + 1) hw.2.2 (by rw [show c + 1 + j = c + j + 1 by omega]; exact hb.2)]
  | proj s i e ih =>
    intro c hw hb
    simp only [Expr.WScoped] at hw
    simp only [Expr.looseBVarsBounded] at hb
    rw [Expr.instantiateList, Expr.abstractRange, ih c hw hb]

/-- The parts of a nest of arrows without loose variables. -/
theorem nestN_bounded : ∀ (AS : List Expr) (X : Expr), (nestN AS X).looseBVarsBounded 0 = true →
    X.looseBVarsBounded AS.length = true ∧ ∀ (pre : List Expr) A rest, AS = pre ++ A :: rest → A.looseBVarsBounded rest.length = true := by
  intro AS
  induction AS with
  | nil => intro X h; exact ⟨h, fun pre A rest he => by simp at he⟩
  | cons B AS ih =>
    intro X h
    obtain ⟨h1, h2⟩ := ih _ h
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h1
    refine ⟨h1.2, fun pre A rest he => ?_⟩
    cases pre with
    | nil => injection he with e1 e2; subst e1 e2; exact h1.1
    | cons C pre => injection he with e1 e2; exact h2 pre A rest e2

theorem nestN_scoped {d : Nat} : ∀ (AS : List Expr) (X : Expr), Expr.WScoped d (nestN AS X) →
    Expr.WScoped d X ∧ ∀ A ∈ AS, Expr.WScoped d A := by
  intro AS
  induction AS with
  | nil => intro X h; exact ⟨h, fun A hA => by cases hA⟩
  | cons B AS ih =>
    intro X h
    obtain ⟨h1, h2⟩ := ih _ h
    simp only [Expr.WScoped] at h1
    refine ⟨h1.2, fun A hA => ?_⟩
    rcases List.mem_cons.mp hA with rfl | hA
    · exact h1.1
    · exact h2 A hA

/-- The variables before level `j`, innermost first, as `abstractRange_instantiateList_scoped` wants them. -/
theorem TeleOK.rev {d : Nat} {FV : List Expr} (h : TeleOK d FV) {j : Nat} (hj : j ≤ FV.length) :
    (FV.take j).reverse.length = j ∧ ∀ m (hm : m < (FV.take j).reverse.length), ∃ ty, (FV.take j).reverse[m] = Expr.fvar (d + (j - 1 - m)) ty := by
  have hl : (FV.take j).reverse.length = j := by simp [hj]
  refine ⟨hl, fun m hm => ?_⟩
  rw [List.getElem_reverse, List.getElem_take]
  have hi : (FV.take j).length - 1 - m = j - 1 - m := by simp; omega
  obtain ⟨ty, hty, -⟩ := h ((FV.take j).length - 1 - m) _ (List.getElem?_eq_getElem (by simp at hm ⊢; omega))
  exact ⟨ty, by rw [hty, hi]⟩

/-- **The closing gives the wanted type back**: the arrows' body under the telescope's variables, closed as the telescope closes, is the nest
of arrows. -/
theorem out_exact {d : Nat} {FV : List Expr} (hT : TeleOK d FV) : ∀ (AS STK : List Expr) (cur : Expr), PStk d FV AS STK →
    (∀ (pre : List Expr) A rest, AS = pre ++ A :: rest → A.looseBVarsBounded rest.length = true) → (∀ A ∈ AS, Expr.WScoped d A) →
    inferLamsOut d STK (AS.length - 1) cur = .ok (nestN AS cur) := by
  intro AS
  induction AS with
  | nil =>
    intro STK cur hp _ _
    cases STK with
    | cons _ _ => exact hp.elim
    | nil => rfl
  | cons A rest ih =>
    intro STK cur hp hb hw
    cases STK with
    | nil => exact hp.elim
    | cons TYO REST =>
      obtain ⟨hTY, hfv, hp'⟩ := hp
      have hj : rest.length ≤ FV.length := Nat.le_of_lt (List.getElem?_eq_some_iff.mp hfv).1
      obtain ⟨h1, h2⟩ := hT.rev hj
      have hA : TYO.abstractRange d rest.length = A := by
        rw [hTY]
        exact abstractRange_instantiateList_scoped h1 h2 A 0 (hw A (by simp)) (by simpa using hb [] A rest rfl)
      show inferLamsOut d REST (rest.length - 1) (.forallE (TYO.abstractRange d rest.length) cur) = _
      rw [hA]
      exact ih REST _ hp' (fun pre B r he => hb (A :: pre) B r (by rw [he]; rfl)) (fun B hB => hw B (List.mem_cons_of_mem _ hB))

end ConLecheX86.Link
