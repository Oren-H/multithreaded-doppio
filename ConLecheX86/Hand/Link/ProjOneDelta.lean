-- Follows con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE) in part.
module

public import ConLeche.Verify.BetaSpine
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.InstList
import ConLeche.Verify.InstLevels

@[expose] public section

namespace ConLecheX86.Hand.Link.ProjOneDelta

open ConLeche

section
variable {mode : CheckMode} {eager : Bool} {E : Env} {d : Nat}

/-- The body under exactly `n` leading lambdas, or `none`. -/
def peelLams : Nat → Expr → Option Expr
  | 0, t => some t
  | n + 1, .lam _ body => peelLams n body
  | _ + 1, _ => none

/-- The fourteen names of `reduceNat`'s binary arm. -/
def NatBinName (c : Name) : Prop :=
  c = natAddName ∨ c = natSubName ∨ c = natMulName ∨
    c = natPowName ∨ c = natBeqName ∨ c = natBleName ∨
    c = natDivName ∨ c = natModName ∨ c = natGcdName ∨
    c = natLandName ∨ c = natLorName ∨ c = natXorName ∨
    c = natShiftLeftName ∨ c = natShiftRightName

/-- The names `reduceNat` computes at one argument. -/
def UnOpName (c : Name) : Prop := c = natSuccName ∨ c = byteArraySizeName

def BinOpName (c : Name) : Prop := NatBinName c ∨ c = byteArrayGetAsNatName

/-- No `.lit` is an application spine of a constant. -/
theorem mkAppN_const_ne_lit (K : Name) (us : List Level) :
    ∀ (xs : List Expr) (f : Expr), f.getAppFn = .const K us → ∀ l, Expr.mkAppN f xs ≠ .lit l
  | [], f, hf, l => by
    intro h; subst h; simp [Expr.getAppFn] at hf
  | a :: rest, f, hf, l => by
    show Expr.mkAppN (.app f a) rest ≠ .lit l
    exact mkAppN_const_ne_lit K us rest (.app f a) (by simpa [Expr.getAppFn] using hf) l

/-- `reduceNat` declines on a constant spine whose name and arity fit neither of its two arms. -/
theorem reduceNat_const_spine (r : CoreFns) (c : Name) (us : List Level) (xs : List Expr)
    (h1 : xs.length = 1 → us = [] → ¬ UnOpName c)
    (h2 : xs.length = 2 → us = [] → ¬ BinOpName c) :
    reduceNat r E d (Expr.mkAppN (.const c us) xs) = .ok none := by
  match xs with
  | [] => rfl
  | [a] =>
    show reduceNat r E d (.app (.const c us) a) = .ok none
    cases us with
    | nil =>
      have hc := h1 rfl rfl
      have hc₁ : ¬ c = natSuccName := fun h => hc (.inl h)
      have hc₂ : ¬ c = byteArraySizeName := fun h => hc (.inr h)
      simp only [reduceNat, hc₁, hc₂, false_and, ↓reduceIte]; rfl
    | cons u us => rfl
  | [a, b] =>
    show reduceNat r E d (.app (.app (.const c us) a) b) = .ok none
    cases us with
    | nil =>
      have hc := h2 rfl rfl
      have hc₁ : ¬ NatBinName c := fun h => hc (.inl h)
      have hc₂ : ¬ c = byteArrayGetAsNatName := fun h => hc (.inr h)
      unfold NatBinName at hc₁
      simp only [reduceNat]
      simp only [hc₁, hc₂, ↓reduceIte]; rfl
    | cons u us => rfl
  | a :: b :: c' :: rest =>
    show reduceNat r E d (Expr.mkAppN (.app (.app (.app (.const c us) a) b) c') rest) = .ok none
    generalize hX : Expr.mkAppN (.app (.app (.app (.const c us) a) b) c') rest = X
    have hfn : X.getAppFn = .const c us := by
      rw [← hX, Expr.getAppFn_mkAppN]; rfl
    have hlen : X.getAppArgs.length = rest.length + 3 := by
      rw [← hX, Expr.getAppArgs_mkAppN]; simp [Expr.getAppArgs]
    unfold reduceNat
    split
    · exfalso; simp [Expr.getAppArgs] at hlen
    · exfalso; simp [Expr.getAppArgs] at hlen
    · rfl

/-- `whnfCore` leaves a spine headed by a constant that is not a recursor. -/
theorem whnfApp_const_spine (c : Bool) (K : Name) (us : List Level)
    (hK : ∀ cv mI rP isK rules, E.find? K ≠ some (.recInfo cv mI rP isK rules)) :
    ∀ (xs : List Expr) (v : Expr), v.getAppFn = .const K us →
      whnfApp mode (pureFns mode eager E) E d (fun x => whnfCore mode eager E d x c) v xs
        = .ok (Expr.mkAppN v xs)
  | [], v, _ => by rw [whnfApp_nil]; rfl
  | a :: rest, v, hv => by
    have hnl : ∀ ty body, v ≠ .lam ty body := by
      intro ty body h; subst h; simp [Expr.getAppFn] at hv
    rw [whnfApp_ne_lam _ _ _ _ hnl]
    unfold whnfAppIota
    have hfa : (Expr.app v a).getAppFn = .const K us := by simpa [Expr.getAppFn] using hv
    have hι : iotaRec mode (pureFns mode eager E) E d (.app v a) = .ok none := by
      unfold iotaRec
      rw [hfa]
      simp only
      cases hf : E.find? K with
      | none => rfl
      | some ci =>
        cases ci with
        | recInfo cv mI rP isK rules => exact absurd hf (hK cv mI rP isK rules)
        | _ => rfl
    rw [hι]
    exact whnfApp_const_spine c K us hK rest (.app v a) hfa

/-- `whnfCore` of a constant-headed spine whose head is not a recursor is the spine itself. -/
theorem whnfCore_const_spine (c : Bool) (K : Name) (us : List Level) (xs : List Expr)
    (hK : ∀ cv mI rP isK rules, E.find? K ≠ some (.recInfo cv mI rP isK rules)) :
    whnfCore mode eager E d (Expr.mkAppN (.const K us) xs) c = .ok (Expr.mkAppN (.const K us) xs) := by
  have h0 : whnfCore mode eager E d (.const K us) c = .ok (.const K us) := by
    rw [whnfCore_unfold]; rfl
  cases xs with
  | nil => exact h0
  | cons a rest =>
    exact whnfApp_sound (a :: rest) (.const K us) (.const K us) _ h0
      (whnfApp_const_spine c K us hK (a :: rest) (.const K us) rfl)

/-- The peel loop over exactly the binders `peelLams` counts hands its continuation the body with the
arguments substituted (innermost first). -/
theorem betaPeel_lams (r : CoreFns) (kF : Expr → CheckM Expr) (b : Expr) :
    ∀ (xs : List Expr) (t : Expr) (acc : List Expr), peelLams xs.length t = some b →
      betaPeel mode r E d kF t acc xs = kF (b.instantiateList (xs.reverse ++ acc))
  | [], t, acc, h => by
    simp only [List.length_nil, peelLams, Option.some.injEq] at h
    subst h
    rw [betaPeel_nil]; rfl
  | a :: rest, t, acc, h => by
    cases t with
    | lam ty body =>
      simp only [List.length_cons, peelLams] at h
      rw [betaPeel_lam]
      unfold betaPeelLam
      rw [betaPeel_lams r kF b rest body (a :: acc) h]
      simp
    | _ => simp [peelLams] at h

/-- **β over exactly `k` binders**: where `L` has exactly `as.length` leading lambdas over `b`, the `whnfCore` of
`L a1 .. ak` answers what the `whnfCore` of `b` with the arguments substituted answers. -/
theorem whnfCore_lams_app (c : Bool) {L b vres : Expr} {as : List Expr}
    (hp : peelLams as.length L = some b)
    (hk : whnfCore mode eager E d (b.instantiateList as.reverse) c = .ok vres) :
    whnfCore mode eager E d (Expr.mkAppN L as) c = .ok vres := by
  cases as with
  | nil =>
    simp only [List.length_nil, peelLams, Option.some.injEq] at hp
    subst hp
    simpa [Expr.mkAppN, Expr.instantiateList_nil] using hk
  | cons a rest =>
    cases L with
    | lam ty body =>
      simp only [List.length_cons, peelLams] at hp
      have h0 : whnfCore mode eager E d (.lam ty body) c = .ok (.lam ty body) := whnfCore_lam d ty body
      refine whnfApp_sound (a :: rest) (.lam ty body) (.lam ty body) vres h0 ?_
      rw [whnfApp_lam]
      unfold whnfAppLam
      rw [betaPeel_lams _ _ b rest body [a] hp]
      simpa using hk
    | _ => simp [peelLams] at hp

/-- A term with a constant head is no literal: the rule of the literals' projections has nothing to say. -/
theorem litProj?_const_head {sn : Name} {i : Nat} {X : Expr} {K : Name} {us : List Level}
    (hfn : X.getAppFn = .const K us) : litProj? E sn i X = none := by
  cases X with
  | lit l => simp [Expr.getAppFn] at hfn
  | _ => rfl

/-- The projection certificate reads the number of arguments only. -/
theorem projCertAt_map (v : Bool) (K : Name) (f : Expr → Expr) (xs : List Expr) :
    projCertAt E v K (xs.map f) = projCertAt E v K xs := by
  unfold projCertAt projCert teleArityOk
  simp [List.length_map]

/-- `reduceProjCore` on a term with a constant head: the table's tests and the field. -/
theorem reduceProjCore_head {sn : Name} {i : Nat} {X : Expr} {K : Name} {us : List Level}
    (hfn : X.getAppFn = .const K us) :
    reduceProjCore mode E sn i X = (match E.findProj? sn i with
      | some entry =>
        if K = entry.ctor ∧ i < entry.numFields ∧
            X.getAppArgs.length = entry.numParams + entry.numFields ∧
            us.length = entry.levelParams.length then
          if projCertAt E mode.verifiedChecks K X.getAppArgs then
            some (X.getAppArgs.getD (entry.numParams + i) (.bvar 0))
          else none
        else none
      | none => none) := by
  unfold reduceProjCore
  rw [litProj?_const_head hfn]
  cases E.findProj? sn i with
  | none => rfl
  | some entry => simp only [hfn]

/-- **`reduceProjCore` on a constant spine commutes with a map over its arguments**: the tests read the head, its
levels and the argument count only, and the field is one argument. -/
theorem reduceProjCore_map {sn : Name} {i : Nat} {K : Name} {us : List Level} {bs : List Expr}
    {m : Expr} (f : Expr → Expr)
    (hrp : reduceProjCore mode E sn i (Expr.mkAppN (.const K us) bs) = some m) :
    reduceProjCore mode E sn i (Expr.mkAppN (.const K us) (bs.map f)) = some (f m) := by
  have hfn : ∀ xs : List Expr, (Expr.mkAppN (.const K us) xs).getAppFn = .const K us := fun xs => by
    rw [Expr.getAppFn_mkAppN]; rfl
  have hargs : ∀ xs : List Expr, (Expr.mkAppN (.const K us) xs).getAppArgs = xs := fun xs => by
    rw [Expr.getAppArgs_mkAppN]; rfl
  rw [reduceProjCore_head (hfn bs), hargs bs] at hrp
  rw [reduceProjCore_head (hfn _), hargs, projCertAt_map, List.length_map]
  cases hfp : E.findProj? sn i with
  | none => rw [hfp] at hrp; cases hrp
  | some entry =>
    rw [hfp] at hrp
    dsimp only at hrp ⊢
    by_cases hC : K = entry.ctor ∧ i < entry.numFields ∧ bs.length = entry.numParams + entry.numFields ∧
        us.length = entry.levelParams.length
    · rw [ite_eq_left hC] at hrp ⊢
      by_cases hcert : projCertAt E mode.verifiedChecks K bs = true
      · rw [ite_eq_left hcert] at hrp ⊢
        simp only [Option.some.injEq] at hrp ⊢
        have hlt : entry.numParams + i < bs.length := by omega
        rw [← hrp, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hlt]
        rfl
      · rw [ite_eq_right hcert] at hrp; cases hrp
    · rw [ite_eq_right hC] at hrp; cases hrp

/-- **`reduceProjCore` on a constant spine commutes with putting levels in**: the tests read the head's name, the number of its levels
and the argument count only, and the field is one argument. -/
theorem reduceProjCore_instLP {sn : Name} {i : Nat} {b : Expr} {K : Name} {us' : List Level} {bs : List Expr} {m : Expr}
    (ks : List Name) (us : List Level) (hb : b = Expr.mkAppN (.const K us') bs)
    (hrp : reduceProjCore mode E sn i b = some m) :
    reduceProjCore mode E sn i (b.instantiateLevelParams ks us) = some (m.instantiateLevelParams ks us) := by
  subst hb
  have hfn : ∀ (vs : List Level) (xs : List Expr), (Expr.mkAppN (.const K vs) xs).getAppFn = .const K vs := fun vs xs => by
    rw [Expr.getAppFn_mkAppN]; rfl
  have hargs : ∀ (vs : List Level) (xs : List Expr), (Expr.mkAppN (.const K vs) xs).getAppArgs = xs := fun vs xs => by
    rw [Expr.getAppArgs_mkAppN]; rfl
  have hr := reduceProjCore_map (·.instantiateLevelParams ks us) hrp
  rw [reduceProjCore_head (hfn _ _), hargs] at hr
  rw [ConLeche.instantiateLevelParams_mkAppN, Expr.instantiateLevelParams, reduceProjCore_head (hfn _ _), hargs]
  simp only [List.length_map] at hr ⊢
  exact hr

/-- `peelLams` commutes with putting levels in. -/
theorem peelLams_instLP (ks : List Name) (us : List Level) : ∀ {n : Nat} {t b : Expr}, peelLams n t = some b →
    peelLams n (t.instantiateLevelParams ks us) = some (b.instantiateLevelParams ks us)
  | 0, t, b, h => by
    simp only [peelLams, Option.some.injEq] at h ⊢; rw [h]
  | n + 1, t, b, h => by
    cases t with
    | lam ty body =>
      simp only [peelLams] at h
      rw [Expr.instantiateLevelParams]
      simpa only [peelLams] using peelLams_instLP ks us h
    | _ => simp [peelLams] at h

/-- **One delta step of `whnfLoop`**: where the `whnfCore` of `Y` is `X`, `reduceNat` declines on `X` and
`unfoldDefinition` answers `Y'`, the loop continues at `Y'` with one step less (a chain of deltas is an induction over
this lemma, closed by `whnfLoop_stop`). -/
theorem whnfLoop_delta (n : Nat) {Y X Y' : Expr}
    (h1 : whnfCore mode eager E d Y false = .ok X)
    (h2 : reduceNat (pureFns mode eager E) E d X = .ok none)
    (h3 : unfoldDefinition E X = some Y') :
    whnfLoop (pureFns mode eager E) E d (n + 1) Y = whnfLoop (pureFns mode eager E) E d n Y' := by
  simp only [whnfLoop, whnfStep]
  rw [whnfCore_def, h1]
  simp only [bind, Except.bind, h2, h3]

/-- **The stop of `whnfLoop`**: where the `whnfCore` of `Y` is `Z`, `reduceNat` declines on `Z` and
`unfoldDefinition` has nothing, the loop answers `Z`. -/
theorem whnfLoop_stop (n : Nat) {Y Z : Expr}
    (h1 : whnfCore mode eager E d Y false = .ok Z)
    (h2 : reduceNat (pureFns mode eager E) E d Z = .ok none)
    (h3 : unfoldDefinition E Z = none) :
    whnfLoop (pureFns mode eager E) E d (n + 1) Y = .ok Z := by
  simp only [whnfLoop, whnfStep]
  rw [whnfCore_def, h1]
  simp only [bind, Except.bind, h2, h3]
  rfl

/-- `whnfLoop` at a budget of two more: a delta step, then a stop. -/
theorem whnfLoop_delta_stop (n : Nat) {X Y Z : Expr}
    (h1 : whnfCore mode eager E d X false = .ok X)
    (h2 : reduceNat (pureFns mode eager E) E d X = .ok none)
    (h3 : unfoldDefinition E X = some Y)
    (h4 : whnfCore mode eager E d Y false = .ok Z)
    (h5 : reduceNat (pureFns mode eager E) E d Z = .ok none)
    (h6 : unfoldDefinition E Z = none) :
    whnfLoop (pureFns mode eager E) E d (n + 2) X = .ok Z := by
  rw [whnfLoop_delta (n + 1) h1 h2 h3]
  exact whnfLoop_stop n h4 h5 h6

/-- At the verified mode a fired projection rule certifies its head: a stored constructor. -/
theorem reduceProjCore_ctor {sn : Name} {i : Nat} {K : Name} {us : List Level} {bs : List Expr}
    {m : Expr} (hrp : reduceProjCore .verified E sn i (Expr.mkAppN (.const K us) bs) = some m) :
    ∃ cvC nP nF T, E.find? K = some (.ctorInfo cvC nP nF T) := by
  have hfn : (Expr.mkAppN (.const K us) bs).getAppFn = .const K us := by
    rw [Expr.getAppFn_mkAppN]; rfl
  have hargs : (Expr.mkAppN (.const K us) bs).getAppArgs = bs := by
    rw [Expr.getAppArgs_mkAppN]; rfl
  rw [reduceProjCore_head hfn, hargs] at hrp
  cases hfp : E.findProj? sn i with
  | none => rw [hfp] at hrp; cases hrp
  | some entry =>
    rw [hfp] at hrp
    dsimp only at hrp
    by_cases hC : K = entry.ctor ∧ i < entry.numFields ∧ bs.length = entry.numParams + entry.numFields ∧
        us.length = entry.levelParams.length
    · rw [ite_eq_left hC] at hrp
      by_cases hcert : projCertAt E CheckMode.verified.verifiedChecks K bs = true
      · have hc' : projCert E K bs = true := hcert
        unfold projCert at hc'
        split at hc'
        · rename_i cvC nP nF T hf
          exact ⟨cvC, nP, nF, T, hf⟩
        · cases hc'
      · rw [ite_eq_right hcert] at hrp; cases hrp
    · rw [ite_eq_right hC] at hrp; cases hrp

/-- **The loop of `whnf` at a one-delta instance**, two rounds or more: `c a1 .. ak` with `c` a stored definition at its own number of levels, its
value there exactly `k` lambdas over `b = K bs` with `K` a stored constructor, and neither `c` nor `K` at a name and
arity where `reduceNat` fires: `whnf` answers `K bs` with `a1 .. ak` substituted. -/
theorem whnfLoop_oneDelta (n : Nat) {c : Name} {us : List Level} {as : List Expr}
    {cv : ConstantVal} {val : Expr} {hint : ReducibilityHint} {b : Expr} {K : Name} {us' : List Level}
    {bs : List Expr}
    (hc : E.find? c = some (.defnInfo cv val hint)) (hlv : us.length = cv.levelParams.length)
    (hpeel : peelLams as.length (val.instantiateLevelParams cv.levelParams us) = some b)
    (hb : b = Expr.mkAppN (.const K us') bs)
    (hK : ∃ cvC nP nF T, E.find? K = some (.ctorInfo cvC nP nF T))
    (hn1 : as.length = 1 → us = [] → ¬ UnOpName c)
    (hn2 : as.length = 2 → us = [] → ¬ BinOpName c)
    (hk1 : bs.length = 1 → us' = [] → ¬ UnOpName K)
    (hk2 : bs.length = 2 → us' = [] → ¬ BinOpName K) :
    whnfLoop (pureFns mode eager E) E d (n + 2) (Expr.mkAppN (.const c us) as) = .ok (b.instantiateList as.reverse) := by
  obtain ⟨cvC, nP, nF, T, hKf⟩ := hK
  have hKrec : ∀ cv mI rP isK rules, E.find? K ≠ some (.recInfo cv mI rP isK rules) := by
    intro cv mI rP isK rules h; rw [hKf] at h; cases h
  have hcrec : ∀ cv' mI rP isK rules, E.find? c ≠ some (.recInfo cv' mI rP isK rules) := by
    intro cv' mI rP isK rules h; rw [hc] at h; cases h
  let ρ := as.reverse
  let bs' := bs.map (·.instantiateList ρ 0)
  have hcK : (Expr.const K us').instantiateList ρ 0 = .const K us' := by rw [Expr.instantiateList]
  have hZ : b.instantiateList ρ 0 = Expr.mkAppN (.const K us') bs' := by
    rw [hb, Expr.instantiateList_mkAppN, hcK]
  have hY : whnfCore mode eager E d
      (Expr.mkAppN (val.instantiateLevelParams cv.levelParams us) as) false
      = .ok (Expr.mkAppN (.const K us') bs') := by
    refine whnfCore_lams_app false hpeel ?_
    show whnfCore mode eager E d (b.instantiateList ρ 0) false = _
    rw [hZ]
    exact whnfCore_const_spine false K us' bs' hKrec
  show whnfLoop (pureFns mode eager E) E d (n + 2) (Expr.mkAppN (.const c us) as) = .ok (b.instantiateList ρ 0)
  rw [hZ]
  refine whnfLoop_delta_stop _ (whnfCore_const_spine false c us as hcrec)
    (reduceNat_const_spine _ c us as hn1 hn2) ?_ hY
    (reduceNat_const_spine _ K us' bs' (by simpa [bs'] using hk1) (by simpa [bs'] using hk2)) ?_
  · unfold unfoldDefinition
    rw [Expr.getAppFn_mkAppN]
    simp only [Expr.getAppFn, hc, hlv, ↓reduceIte, Expr.getAppArgs_mkAppN, Expr.getAppArgs, List.nil_append]
  · unfold unfoldDefinition
    rw [Expr.getAppFn_mkAppN]
    simp only [Expr.getAppFn, hKf]

/-- **The `whnf` of a one-delta instance** (`whnfLoop_oneDelta` at con-leche's budget). -/
theorem whnf_oneDelta {c : Name} {us : List Level} {as : List Expr}
    {cv : ConstantVal} {val : Expr} {hint : ReducibilityHint} {b : Expr} {K : Name} {us' : List Level}
    {bs : List Expr}
    (hc : E.find? c = some (.defnInfo cv val hint)) (hlv : us.length = cv.levelParams.length)
    (hpeel : peelLams as.length (val.instantiateLevelParams cv.levelParams us) = some b)
    (hb : b = Expr.mkAppN (.const K us') bs)
    (hK : ∃ cvC nP nF T, E.find? K = some (.ctorInfo cvC nP nF T))
    (hn1 : as.length = 1 → us = [] → ¬ UnOpName c)
    (hn2 : as.length = 2 → us = [] → ¬ BinOpName c)
    (hk1 : bs.length = 1 → us' = [] → ¬ UnOpName K)
    (hk2 : bs.length = 2 → us' = [] → ¬ BinOpName K) :
    whnf mode eager E d (Expr.mkAppN (.const c us) as) = .ok (b.instantiateList as.reverse) := by
  rw [whnf_unfold]
  unfold whnfBody
  have hF : whnfLoopFuel = 4611686018427387902 + 2 := by unfold whnfLoopFuel; rfl
  rw [hF]
  exact whnfLoop_oneDelta _ hc hlv hpeel hb hK hn1 hn2 hk1 hk2

/-- The field of the substituted structure is the substituted field. -/
theorem reduceProjCore_oneDelta {sn : Name} {i : Nat} {b : Expr} {K : Name} {us' : List Level} {bs : List Expr}
    {m : Expr} (ρ : List Expr) (hb : b = Expr.mkAppN (.const K us') bs)
    (hrp : reduceProjCore mode E sn i b = some m) :
    reduceProjCore mode E sn i (b.instantiateList ρ) = some (m.instantiateList ρ) := by
  have hcK : (Expr.const K us').instantiateList ρ 0 = .const K us' := by rw [Expr.instantiateList]
  rw [hb, Expr.instantiateList_mkAppN, hcK]
  rw [hb] at hrp
  exact reduceProjCore_map (·.instantiateList ρ 0) hrp

/-- **The projection of a one-delta instance.** `pe = c a1 .. ak` with `c` a stored definition at its own number of
levels, its value at those levels exactly `k` lambdas over `b`, `b = K bs` with `K` a stored constructor, the field
`m` of `b` by `reduceProjCore`, and neither `c` nor `K` at a name and arity where `reduceNat` fires: con-leche's
full-mode `whnfCore` of the projection answers what the `whnfCore` of `m` with `a1 .. ak` substituted answers. -/
theorem whnfCore_proj_oneDelta {sn : Name} {i : Nat} {c : Name} {us : List Level} {as : List Expr}
    {cv : ConstantVal} {val : Expr} {hint : ReducibilityHint} {b : Expr} {K : Name} {us' : List Level}
    {bs : List Expr} {m res : Expr}
    (hc : E.find? c = some (.defnInfo cv val hint)) (hlv : us.length = cv.levelParams.length)
    (hpeel : peelLams as.length (val.instantiateLevelParams cv.levelParams us) = some b)
    (hb : b = Expr.mkAppN (.const K us') bs)
    (hK : ∃ cvC nP nF T, E.find? K = some (.ctorInfo cvC nP nF T))
    (hn1 : as.length = 1 → us = [] → ¬ UnOpName c)
    (hn2 : as.length = 2 → us = [] → ¬ BinOpName c)
    (hk1 : bs.length = 1 → us' = [] → ¬ UnOpName K)
    (hk2 : bs.length = 2 → us' = [] → ¬ BinOpName K)
    (hrp : reduceProjCore mode E sn i b = some m)
    (hres : whnfCore mode eager E d (m.instantiateList as.reverse) false = .ok res) :
    whnfCore mode eager E d (.proj sn i (Expr.mkAppN (.const c us) as)) false = .ok res := by
  have hwpe := whnf_oneDelta (mode := mode) (eager := eager) (d := d) hc hlv hpeel hb hK hn1 hn2 hk1 hk2
  have hrp' := reduceProjCore_oneDelta as.reverse hb hrp
  rw [whnfCore_unfold]
  show (do
      let w ← (pureFns mode eager E).whnf d (Expr.mkAppN (.const c us) as)
      match reduceProjCore mode E sn i w with
      | some m' => (pureFns mode eager E).whnfCore false d m'
      | none => pure (.proj sn i (Expr.mkAppN (.const c us) as))) = _
  rw [whnf_def, hwpe]
  simp only [bind, Except.bind]
  rw [hrp']
  simp only [whnfCore_def]
  exact hres

end

end ConLecheX86.Hand.Link.ProjOneDelta
