module

public import ConLecheX86.F2.Models.Head.Run

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche

variable {mode : CheckMode} {eager : Bool} {env : Env} {c : Bool} {d : Nat}

/-! ## The operations on literals -/

/-- The operations with two arguments. -/
def natBinNames : List Name := [natAddName, natSubName, natMulName, natPowName, natBeqName, natBleName, natDivName, natModName, natGcdName,
  natLandName, natLorName, natXorName, natShiftLeftName, natShiftRightName, byteArrayGetAsNatName]

/-- **The operations say nothing** about a term that is no operation with its number of arguments. -/
theorem reduceNat_none {r : CoreFns} {e : Expr} (h1 : ∀ K a, e = .app (.const K []) a → K ≠ natSuccName ∧ K ≠ byteArraySizeName)
    (h2 : ∀ K a b, e = .app (.app (.const K []) a) b → K ∉ natBinNames) : reduceNat r env d e = .ok none := by
  unfold reduceNat
  split
  · rename_i K a
    obtain ⟨hs, hb⟩ := h1 K a rfl
    simp only [hs, hb, false_and, ↓reduceIte]; rfl
  · rename_i K a b
    have h := h2 K a b rfl
    simp only [natBinNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ := h
    simp only [n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, or_self, ↓reduceIte]; rfl
  · rfl

/-- A head that is no constant. -/
theorem reduceNat_head {r : CoreFns} {H : Expr} (hH : ∀ K us, H.getAppFn ≠ .const K us) (A : List Expr) :
    reduceNat r env d (Expr.mkAppN H A) = .ok none := by
  have hfn : (Expr.mkAppN H A).getAppFn = H.getAppFn := Expr.getAppFn_mkAppN ..
  refine reduceNat_none (fun K a h => absurd ?_ (hH K [])) (fun K a b h => absurd ?_ (hH K []))
  · rw [← hfn, h]; rfl
  · rw [← hfn, h]; rfl

/-- A constant that is no operation, with any arguments. -/
theorem reduceNat_const {r : CoreFns} {K : Name} {us : List Level} (hs : K ≠ natSuccName) (hb : K ≠ byteArraySizeName) (hK : K ∉ natBinNames)
    (A : List Expr) : reduceNat r env d (Expr.mkAppN (.const K us) A) = .ok none := by
  have hfn : (Expr.mkAppN (.const K us) A).getAppFn = .const K us := by rw [Expr.getAppFn_mkAppN]; rfl
  refine reduceNat_none (fun K' a h => ?_) (fun K' a b h => ?_)
  · rw [h] at hfn; cases hfn; exact ⟨hs, hb⟩
  · rw [h] at hfn; cases hfn; exact hK

/-- An operation without its number of arguments: `Nat.succ` alone or with two arguments and more, a binary one with fewer or more than two. -/
theorem reduceNat_args {r : CoreFns} {K : Name} {us : List Level} {A : List Expr}
    (h1 : A.length = 1 → K ≠ natSuccName ∧ K ≠ byteArraySizeName) (h2 : A.length = 2 → K ∉ natBinNames) :
    reduceNat r env d (Expr.mkAppN (.const K us) A) = .ok none := by
  have hfn : (Expr.mkAppN (.const K us) A).getAppFn = .const K us := by rw [Expr.getAppFn_mkAppN]; rfl
  have hargs : (Expr.mkAppN (.const K us) A).getAppArgs = A := by rw [Expr.getAppArgs_mkAppN]; simp [Expr.getAppArgs]
  refine reduceNat_none (fun K' a h => ?_) (fun K' a b h => ?_)
  · rw [h] at hfn hargs; cases hfn; exact h1 (by rw [← hargs]; rfl)
  · rw [h] at hfn hargs; cases hfn; exact h2 (by rw [← hargs]; rfl)

/-! ## Definitions -/

/-- No definition at the head: a constant that is none, or whose levels are of another number. -/
theorem unfoldDefinition_none {K : Name} {us : List Level}
    (h : ∀ cv value hint, env.find? K = some (.defnInfo cv value hint) → us.length ≠ cv.levelParams.length) (A : List Expr) :
    unfoldDefinition env (Expr.mkAppN (.const K us) A) = none := by
  have hfn : (Expr.mkAppN (.const K us) A).getAppFn = .const K us := by rw [Expr.getAppFn_mkAppN]; rfl
  unfold unfoldDefinition
  rw [hfn]
  simp only
  cases hf : env.find? K with
  | none => rfl
  | some ci =>
    cases ci with
    | defnInfo cv value hint => simp only [h _ _ _ hf, ↓reduceIte]
    | _ => rfl

theorem unfoldDefinition_head {H : Expr} (hH : ∀ K us, H.getAppFn ≠ .const K us) (A : List Expr) : unfoldDefinition env (Expr.mkAppN H A) = none := by
  have hfn : (Expr.mkAppN H A).getAppFn = H.getAppFn := Expr.getAppFn_mkAppN ..
  unfold unfoldDefinition
  rw [hfn]
  cases hx : H.getAppFn with
  | const K us => exact absurd hx (hH K us)
  | _ => rfl

/-! ## The ends of the loop -/

/-- A term that is its own answer everywhere. -/
theorem Ends.self {X : Expr} (h1 : whnfCore mode eager env d X false = .ok X) (hn : reduceNat (pureFns mode eager env) env d X = .ok none)
    (hu : unfoldDefinition env X = none) : Ends mode eager env d X X := Ends.stop h1 hn hu

/-- **A head that is no constant and no lambda**, left as it is by `whnfCore`, with any arguments. -/
theorem Ends.head {H : Expr} (hH : whnfCore mode eager env d H false = .ok H) (hl : ∀ t b, H ≠ .lam t b) (hc : ∀ K us, H.getAppFn ≠ .const K us)
    (A : List Expr) : Ends mode eager env d (Expr.mkAppN H A) (Expr.mkAppN H A) :=
  Ends.self (whnfCore_stuck_head hH hl hc A) (reduceNat_head hc A) (unfoldDefinition_head hc A)

/-- A lambda without an argument. -/
theorem Ends.lam (t b : Expr) : Ends mode eager env d (.lam t b) (.lam t b) :=
  Ends.self (whnfCore_lam d t b) (reduceNat_none (fun _ _ h => nomatch h) (fun _ _ _ h => nomatch h)) rfl

/-- **A constant that is no recursor, no definition (at these levels) and no operation (with these arguments)**. -/
theorem Ends.const {K : Name} {us : List Level} {A : List Expr} (hr : ∀ cv mI rP isK rules, env.find? K ≠ some (.recInfo cv mI rP isK rules))
    (hd : ∀ cv value hint, env.find? K = some (.defnInfo cv value hint) → us.length ≠ cv.levelParams.length)
    (h1 : A.length = 1 → K ≠ natSuccName ∧ K ≠ byteArraySizeName) (h2 : A.length = 2 → K ∉ natBinNames) :
    Ends mode eager env d (Expr.mkAppN (.const K us) A) (Expr.mkAppN (.const K us) A) :=
  Ends.self (whnfCore_const A hr) (reduceNat_args h1 h2) (unfoldDefinition_none hd A)

/-- **A recursor whose rule does not fire** at its major premise, or without one. -/
theorem Ends.rec {K : Name} {us : List Level} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule} {A : List Expr}
    (hf : env.find? K = some (.recInfo cv mI rP isK rules))
    (hι : ∀ ys zs, ys ++ zs = A → ys.length = mI + 1 → iotaRec mode (pureFns mode eager env) env d (Expr.mkAppN (.const K us) ys) = .ok none)
    (h1 : A.length = 1 → K ≠ natSuccName ∧ K ≠ byteArraySizeName) (h2 : A.length = 2 → K ∉ natBinNames) :
    Ends mode eager env d (Expr.mkAppN (.const K us) A) (Expr.mkAppN (.const K us) A) :=
  Ends.self (whnfCore_rec_stuck A hf hι) (reduceNat_args h1 h2) (unfoldDefinition_none (fun _ _ _ h => by rw [hf] at h; cases h) A)

/-- Where the loop ends at once `whnf` answers. -/
theorem Ends.whnf {X W : Expr} (h : Ends mode eager env d X W) : whnf mode eager env d X = .ok W := by
  rw [whnf_unfold]
  show whnfLoop (pureFns mode eager env) env d whnfLoopFuel X = _
  have hp : 0 < whnfLoopFuel := by unfold whnfLoopFuel; decide
  have := h (whnfLoopFuel - 1)
  rwa [show whnfLoopFuel - 1 + 1 = whnfLoopFuel by omega] at this

/-! ## The projection of a constructor's application -/

/-- **The field of a constructor's application.** -/
theorem reduceProjCore_ctor {sn : Name} {i : Nat} {entry : ProjEntry} {K : Name} {us : List Level} {A : List Expr}
    (he : env.findProj? sn i = some entry) (hK : K = entry.ctor) (hi : i < entry.numFields) (hA : A.length = entry.numParams + entry.numFields)
    (hu : us.length = entry.levelParams.length) (hc : projCertAt env mode.verifiedChecks K A = true) :
    reduceProjCore mode env sn i (Expr.mkAppN (.const K us) A) = some (A.getD (entry.numParams + i) (.bvar 0)) := by
  have hfn : (Expr.mkAppN (.const K us) A).getAppFn = .const K us := by rw [Expr.getAppFn_mkAppN]; rfl
  have hargs : (Expr.mkAppN (.const K us) A).getAppArgs = A := by rw [Expr.getAppArgs_mkAppN]; simp [Expr.getAppArgs]
  have hlit : litProj? env sn i (Expr.mkAppN (.const K us) A) = none := by
    cases hx : Expr.mkAppN (.const K us) A with
    | lit l => rw [hx] at hfn; exact nomatch hfn
    | _ => rfl
  unfold reduceProjCore
  rw [hlit]
  simp only [he, hfn, hargs]
  rw [if_pos ⟨hK, hi, hA, hu⟩, if_pos hc]

/-- **A projection whose structure is a constructor's application takes its field at once**: the application is its own normal form. -/
theorem CStep.projCtor {sn : Name} {i : Nat} {pe : Expr} {V A : List Expr} {entry : ProjEntry} {K : Name} {us : List Level} {B : List Expr} {s' : TState}
    (hpe : pe.instantiateList V = Expr.mkAppN (.const K us) B) (hr : ∀ cv mI rP isK rules, env.find? K ≠ some (.recInfo cv mI rP isK rules))
    (hd : ∀ cv value hint, env.find? K ≠ some (.defnInfo cv value hint))
    (h1 : B.length = 1 → K ≠ natSuccName ∧ K ≠ byteArraySizeName) (h2 : B.length = 2 → K ∉ natBinNames)
    (he : env.findProj? sn i = some entry) (hK : K = entry.ctor) (hi : i < entry.numFields) (hB : B.length = entry.numParams + entry.numFields)
    (hu : us.length = entry.levelParams.length) (hc : projCertAt env mode.verifiedChecks K B = true)
    (ht : s'.term = Expr.mkAppN (B.getD (entry.numParams + i) (.bvar 0)) A) (hs : s'.OK d) :
    CStep mode eager env c d ⟨.proj sn i pe, V, A⟩ s' := by
  refine .proj (S := Expr.mkAppN (.const K us) B) ?_ (reduceProjCore_ctor he hK hi hB hu hc) ht hs
  rw [hpe]
  cases c
  · exact Ends.whnf (Ends.const hr (fun _ _ _ h => absurd h (hd _ _ _)) h1 h2)
  · exact whnfCore_const B hr

end ConLecheX86.Link.Head
