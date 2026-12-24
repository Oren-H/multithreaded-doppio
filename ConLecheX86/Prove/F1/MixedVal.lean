import ConLecheX86.Prove.F1.Mixed

open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse

namespace ConLecheX86.Prove.F1

/-- A loop whose body goes along with a change `φ` of the state. -/
theorem forIn_along {α β γ ε : Type} (φ : β → γ) {f : α → β → Except ε (ForInStep β)} {g : α → γ → Except ε (ForInStep γ)}
    (h : ∀ a s, g a (φ s) = (f a s).map fun r => match r with | .done s => .done (φ s) | .yield s => .yield (φ s)) :
    ∀ (l : List α) (s : β), forIn l (φ s) g = (forIn l s f).map φ
  | [], s => rfl
  | a :: l, s => by
    rw [List.forIn_cons, List.forIn_cons, h a s]
    cases f a s with
    | error e => rfl
    | ok r => cases r with
      | done s' => rfl
      | yield s' => exact forIn_along φ h l s'

/-- A pair of `ordered` with the constructor's `levelParams` replaced. -/
def lpOrd (w : Nat → Nat) (q : IndCtorRec × Handle) : IndCtorRec × Handle := (lpCt w q.1, q.2)

theorem flagsBad_lp (w : Nat → Nat) (tys : List IndTypeRec) : flagsBad (tys.map (lpTy w)) = flagsBad tys := by
  cases tys with
  | nil => rfl
  | cons t ts => simp only [flagsBad, blockFlagsErr, List.map_cons, List.any_cons, List.all_cons, List.any_map, List.all_map]; rfl

theorem ok_bind {α β ε : Type} (a : α) (f : α → Except ε β) : ((Except.ok a : Except ε α) >>= f) = f a := rfl

/-- The change of a loop's state. -/
def stepMap {A : Type} (φ : A → A) : ForInStep (Array A × Nat) → ForInStep (Array A × Nat)
  | .done s => .done (s.1.map φ, s.2)
  | .yield s => .yield (s.1.map φ, s.2)

/-- One constructor's checks, over what they read of its record. -/
def ctCore {A : Type} (p : PState) (nPd : Nat) (T : Handle) (cidx induct : Option Nat) (ty nf : Nat) (v : A) (s : Array A × Nat) :
    Except Exit (ForInStep (Array A × Nat)) := do
  if let some ci := cidx then
    unless ci == s.2 do throw .reject
  if let some iw := induct then
    let iwn ← lk p.names iw
    unless iwn == T do throw .reject
  let cty ← lk p.exprs ty
  let len ← piTeleLenH p.st cty 0
  unless nPd + nf == len do throw .reject
  pure (.yield (s.1.push v, s.2 + 1))

theorem ctCore_map {A : Type} (φ : A → A) (p : PState) (nPd : Nat) (T : Handle) (cidx induct : Option Nat) (ty nf : Nat) (v : A) (s : Array A × Nat) :
    ctCore p nPd T cidx induct ty nf (φ v) (s.1.map φ, s.2) = (ctCore p nPd T cidx induct ty nf v s).map (stepMap φ) := by
  have e : (s.1.map φ).push (φ v) = (s.1.push v).map φ := by rw [Array.map_push]
  unfold ctCore
  rw [e]
  have fin : ∀ x : Handle, (do
        let len ← piTeleLenH p.st x 0
        unless nPd + nf == len do throw .reject
        pure (.yield ((s.1.push v).map φ, s.2 + 1)) : Except Exit (ForInStep (Array A × Nat))) =
      (do
        let len ← piTeleLenH p.st x 0
        unless nPd + nf == len do throw .reject
        pure (.yield (s.1.push v, s.2 + 1)) : Except Exit (ForInStep (Array A × Nat))).map (stepMap φ) := fun x => by
    cases piTeleLenH p.st x 0 with
    | error _ => rfl
    | ok len =>
      simp only [ok_bind]
      cases nPd + nf == len <;> rfl
  have ty : (do
        let cty ← lk p.exprs ty
        let len ← piTeleLenH p.st cty 0
        unless nPd + nf == len do throw .reject
        pure (.yield ((s.1.push v).map φ, s.2 + 1)) : Except Exit (ForInStep (Array A × Nat))) =
      (do
        let cty ← lk p.exprs ty
        let len ← piTeleLenH p.st cty 0
        unless nPd + nf == len do throw .reject
        pure (.yield (s.1.push v, s.2 + 1)) : Except Exit (ForInStep (Array A × Nat))).map (stepMap φ) := by
    cases lk p.exprs ty with
    | error _ => rfl
    | ok x => exact fin x
  cases cidx with
  | none =>
    cases induct with
    | none => exact ty
    | some iw =>
      dsimp only
      cases lk p.names iw with
      | error _ => rfl
      | ok nm =>
        simp only [ok_bind]
        cases nm == T with
        | true => exact ty
        | false => rfl
  | some ci =>
    dsimp only
    cases ci == s.2 with
    | false => rfl
    | true =>
      cases induct with
      | none => exact ty
      | some iw =>
        dsimp only
        cases lk p.names iw with
        | error _ => rfl
        | ok nm =>
          simp only [ok_bind]
          cases nm == T with
          | true => exact ty
          | false => rfl

/-- One name of a type's list of constructors, as `validateIndH` writes it. -/
def ctStep (p : PState) (cts : List IndCtorRec) (ctorNames : List Handle) (nPd : Nat) (T n : Handle) (s : Array (IndCtorRec × Handle) × Nat) :
    Except Exit (ForInStep (Array (IndCtorRec × Handle) × Nat)) := do
  let some k := lastIdx ctorNames n | throw .reject
  let some c := cts.toArray[k]? | throw .reject
  if let some ci := c.cidx then
    unless ci == s.2 do throw .reject
  if let some iw := c.induct then
    let iwn ← lk p.names iw
    unless iwn == T do throw .reject
  let cty ← lk p.exprs c.cv.type
  let len ← piTeleLenH p.st cty 0
  unless nPd + c.numFields == len do throw .reject
  pure (.yield (s.1.push (c, T), s.2 + 1))

/-- A step over the constructor that the name finds. -/
theorem ctStep_eq (p : PState) (cts : List IndCtorRec) (ctorNames : List Handle) (nPd : Nat) (T n : Handle) (s : Array (IndCtorRec × Handle) × Nat) :
    ctStep p cts ctorNames nPd T n s = match lastIdx ctorNames n with
      | none => throw .reject
      | some k => match cts.toArray[k]? with
        | none => throw .reject
        | some c => ctCore p nPd T c.cidx c.induct c.cv.type c.numFields (c, T) s := by
  unfold ctStep
  cases lastIdx ctorNames n with
  | none => rfl
  | some k =>
    dsimp only
    cases cts.toArray[k]? with
    | none => rfl
    | some c => rfl

theorem ctStep_lp (w : Nat → Nat) (p : PState) (cts : List IndCtorRec) (ctorNames : List Handle) (nPd : Nat) (T n : Handle) (s : Array (IndCtorRec × Handle) × Nat) :
    ctStep p (cts.map (lpCt w)) ctorNames nPd T n (s.1.map (lpOrd w), s.2) = (ctStep p cts ctorNames nPd T n s).map (stepMap (lpOrd w)) := by
  rw [ctStep_eq, ctStep_eq]
  cases lastIdx ctorNames n with
  | none => rfl
  | some k =>
    dsimp only
    rw [show (cts.map (lpCt w)).toArray[k]? = (cts.toArray[k]?).map (lpCt w) by simp]
    cases cts.toArray[k]? with
    | none => rfl
    | some c => exact ctCore_map (lpOrd w) p nPd T c.cidx c.induct c.cv.type c.numFields (c, T) s

/-- `validateIndH` over what it reads of the records: the loop over the constructors `O` and the one over the recursors `R` are the only ones that see them. -/
def valCore {A : Type} (uns bad : Bool) (nPs : List Nat) (E1 : Except Exit (List Handle)) (L1 L2 : List Handle → Except Exit PUnit) (E2 : Except Exit (List Handle))
    (E3 : Except Exit (List (List Handle))) (E4 : Except Exit (List Handle)) (len : Nat)
    (O : List Handle → List (List Handle) → List Handle → Nat → Except Exit (Array A)) (R : Nat → Nat → List Handle → List Handle → Except Exit PUnit) :
    Except Exit (List A × Nat) := do
  if uns then throw .decline
  if bad then throw .reject
  let nPd := nPs.head?.getD 0
  unless nPs.all (· == nPd) do throw .decline
  let tyNames ← E1
  L1 tyNames
  L2 tyNames
  let tyTypes ← E2
  let listed ← E3
  let ctorNames ← E4
  let flat := listed.flatten
  unless flat.Nodup do throw .reject
  unless flat.length == len do throw .reject
  let ordered ← O tyNames listed ctorNames nPd
  R nPd ordered.toList.length tyNames tyTypes
  return (ordered.toList, nPd)

theorem valCore_map {A : Type} (φ : A → A) (uns bad : Bool) (nPs : List Nat) (E1 : Except Exit (List Handle)) (L1 L2 : List Handle → Except Exit PUnit) (E2 : Except Exit (List Handle))
    (E3 : Except Exit (List (List Handle))) (E4 : Except Exit (List Handle)) (len : Nat)
    (O O' : List Handle → List (List Handle) → List Handle → Nat → Except Exit (Array A)) (R : Nat → Nat → List Handle → List Handle → Except Exit PUnit)
    (hO : ∀ a b c d, O' a b c d = (O a b c d).map fun r => r.map φ) :
    valCore uns bad nPs E1 L1 L2 E2 E3 E4 len O' R = (valCore uns bad nPs E1 L1 L2 E2 E3 E4 len O R).map fun r => (r.1.map φ, r.2) := by
  unfold valCore
  cases uns with
  | true => rfl
  | false =>
  cases bad with
  | true => rfl
  | false =>
  by_cases h1 : (nPs.all (· == nPs.head?.getD 0)) = true
  case neg => simp only [h1]; rfl
  simp only [h1]
  cases E1 with
  | error _ => rfl
  | ok a =>
  cases hl1 : L1 a with
  | error _ => simp only [hl1, ok_bind]; rfl
  | ok _ =>
  cases hl2 : L2 a with
  | error _ => simp only [hl1, hl2, ok_bind]; rfl
  | ok _ =>
  cases E2 with
  | error _ => simp only [hl1, hl2, ok_bind]; rfl
  | ok b =>
  cases E3 with
  | error _ => simp only [hl1, hl2, ok_bind]; rfl
  | ok c =>
  cases E4 with
  | error _ => simp only [hl1, hl2, ok_bind]; rfl
  | ok d =>
  by_cases h2 : c.flatten.Nodup
  case neg => simp only [hl1, hl2, ok_bind, h2]; rfl
  by_cases h3 : (c.flatten.length == len) = true
  case neg => simp only [hl1, hl2, ok_bind, h2, h3]; rfl
  simp only [hl1, hl2, ok_bind, h2, h3, hO]
  cases O a c d (nPs.head?.getD 0) with
  | error _ => rfl
  | ok o =>
    have hlen : (o.map φ).toList.length = o.toList.length := by simp
    show (R _ (o.map φ).toList.length a b >>= fun _ => pure ((o.map φ).toList, _)) = Except.map _ (R _ o.toList.length a b >>= fun _ => pure (o.toList, _))
    rw [hlen]
    cases R (nPs.head?.getD 0) o.toList.length a b with
    | error _ => rfl
    | ok _ => show Except.ok _ = Except.ok _; simp

/-- `validateIndH` by `valCore`. -/
theorem validateIndH_eq (p : PState) (tys : List IndTypeRec) (cts : List IndCtorRec) (rcs : List IndRecRec) :
    validateIndH p tys cts rcs = valCore (tys.any (·.isUnsafe)) (flagsBad tys) (tys.map (·.numParams)) (tys.mapM fun t => lk p.names t.cv.name)
      (fun tyNames => forIn tys PUnit.unit fun t _ => do
        let an ← t.all.mapM (lk p.names)
        unless an == tyNames do throw .reject
        pure (ForInStep.yield PUnit.unit))
      (fun tyNames => forIn rcs PUnit.unit fun r _ => do
        let an ← r.all.mapM (lk p.names)
        unless an == tyNames do throw .reject
        pure (ForInStep.yield PUnit.unit))
      (tys.mapM fun t => lk p.exprs t.cv.type) (tys.mapM fun t => t.ctors.mapM (lk p.names)) (cts.mapM fun c => lk p.names c.cv.name) cts.length
      (fun tyNames listed ctorNames nPd => forIn (tyNames.zip listed) (#[] : Array (IndCtorRec × Handle)) fun tn s => do
        let r ← forIn tn.2 (s, 0) (ctStep p cts ctorNames nPd tn.1)
        pure (ForInStep.yield r.1))
      (fun nPd n tyNames tyTypes => forIn (if tys.any (·.numNested != 0) then [] else rcs) PUnit.unit fun r _ => do
        recCheck p nPd tys.length n tyNames tyTypes r
        pure (ForInStep.yield PUnit.unit)) := by
  rfl

/-- **`validateIndH` does not read the `levelParams`:** over the records with other ones it finds the same, the constructors in the same order. -/
theorem validateIndH_lp (w : Nat → Nat) (p : PState) (tys : List IndTypeRec) (cts : List IndCtorRec) (rcs : List IndRecRec) :
    validateIndH p (tys.map (lpTy w)) (cts.map (lpCt w)) (rcs.map (lpRc w)) = (validateIndH p tys cts rcs).map fun r => (r.1.map (lpOrd w), r.2) := by
  rw [validateIndH_eq, validateIndH_eq, ← valCore_map (lpOrd w) (O' := fun tyNames listed ctorNames nPd =>
      forIn (tyNames.zip listed) (#[] : Array (IndCtorRec × Handle)) fun tn s => do
        let r ← forIn tn.2 (s, 0) (ctStep p (cts.map (lpCt w)) ctorNames nPd tn.1)
        pure (ForInStep.yield r.1))]
  · have e1 : (tys.map (lpTy w)).any (·.isUnsafe) = tys.any (·.isUnsafe) := by rw [List.any_map]; rfl
    have e2 : (tys.map (lpTy w)).map (·.numParams) = tys.map (·.numParams) := by rw [List.map_map]; rfl
    have e3 : (tys.map (lpTy w)).any (·.numNested != 0) = tys.any (·.numNested != 0) := by rw [List.any_map]; rfl
    rw [flagsBad_lp, e1, e2, e3, List.length_map, List.length_map, List.mapM_map, List.mapM_map, List.mapM_map, List.mapM_map]
    congr 1
    · funext a; simp only [List.forIn_map]; rfl
    · funext a; simp only [List.forIn_map]; rfl
    · funext a b c d
      cases tys.any (·.numNested != 0) with
      | true => rfl
      | false => simp only [Bool.false_eq_true, ite_false, List.forIn_map]; rfl
  · intro tyNames listed ctorNames nPd
    refine Eq.trans (congrArg (fun b => forIn (tyNames.zip listed) b _) (Array.map_empty (f := lpOrd w)).symm)
      (forIn_along (fun r : Array (IndCtorRec × Handle) => r.map (lpOrd w)) (fun tn s => ?_) _ #[])
    rw [show ((s.map (lpOrd w), 0) : Array (IndCtorRec × Handle) × Nat) = (fun r : Array (IndCtorRec × Handle) × Nat => (r.1.map (lpOrd w), r.2)) (s, 0) from rfl,
      forIn_along (fun r : Array (IndCtorRec × Handle) × Nat => (r.1.map (lpOrd w), r.2)) (fun a s => (ctStep_lp w p cts ctorNames nPd tn.1 a s).trans (congrFun (congrArg Except.map (funext fun r => by cases r <;> rfl)) _))]
    cases forIn tn.2 (s, 0) (ctStep p cts ctorNames nPd tn.1) with
    | error _ => rfl
    | ok r => rfl

end ConLecheX86.Prove.F1
