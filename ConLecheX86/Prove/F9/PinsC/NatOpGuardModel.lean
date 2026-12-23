import ConLecheX86.Prove.F9.PinsC.NatOpGuardIface
import ConLecheX86.Prove.F9.PinsC.BiSlots
import ConLecheX86.Prove.F9.PinsC.InternHit
import ConLecheX86.M1.LinkHC

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Link
open ConLecheX86.Prove.F9.Pin
open ConLecheX86.Prove.Store (Tables)
open ConLecheX86.Prove.Env (ckOf)

namespace ConLecheX86.Prove.F9.PinsC

namespace NOGModel

/-! ## The monad, step by step -/

theorem nb_ok {σ α β : Type} {m : WM σ α} {k : α → WM σ β} {s s₁ : σ} {a : α}
    (h : m s = .ok (a, s₁)) : (m >>= k) s = k a s₁ := by
  simp only [bind, StateT.bind, h]
  rfl

theorem ite_and {σ : Type} {b : Bool} {m : WM σ Bool} {s : σ} {r : Bool}
    (h : b = true → m s = .ok (r, s)) : (if b then m else pure false) s = .ok (b && r, s) := by
  cases b
  · rfl
  · exact h rfl

theorem nog_all_congr {α : Type} {l : List α} {p q : α → Bool} (h : ∀ a ∈ l, p a = q a) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem nbeq_comm (a b : Nat) : (a == b) = (b == a) := by
  rw [Bool.beq_eq_decide_eq, Bool.beq_eq_decide_eq]
  exact decide_eq_decide.mpr eq_comm

/-! ## The table, against CoreDefs' lists (kernel `decide` over the 15 entries) -/

abbrev e0 : OpEntry := ⟨0, 0, 0, 0, []⟩

/-- The op of entry `j` (natOpNames then natDivModNames, the text's order). -/
def opN (j : Nat) : Name := (natOpNames ++ natDivModNames).getD j .anonymous

/-- The op index of a dep slot offset (`27 + didx o` is its BI slot). -/
def didx (o : Nat) : Nat := (o - 8192) / 4 - 27

theorem f_nm : ∀ j < 15, (natOpTbl.getD j e0).nm = 8300 + 4 * j := by decide +kernel

theorem f_op : ∀ j < 15, (natOpNames ++ natDivModNames)[j]? = some (opN j) := by decide +kernel

theorem f_deps : ∀ j < 15, natOpDeps (opN j) = ((natOpTbl.getD j e0).deps.map didx).map opN := by
  decide +kernel

theorem f_didx : ∀ j < 15, ∀ o ∈ (natOpTbl.getD j e0).deps, didx o < 15 ∧ (o - 8192) / 4 = 27 + didx o := by
  decide +kernel

theorem f_bop : ∀ j < 15,
    (opN j = natBeqName || opN j = natBleName || natDivModNames.contains (opN j)) =
      !((natOpTbl.getD j e0).flags % 2 == 0) := by
  decide +kernel

theorem f_cls : ∀ j < 15,
    (opN j = natPredName ∧ (natOpTbl.getD j e0).ty = 8488 ∧ ((natOpTbl.getD j e0).flags / 2 % 2 == 0) = true) ∨
    (opN j ≠ natPredName ∧ (opN j = natBeqName || opN j = natBleName) = true ∧ (natOpTbl.getD j e0).ty = 8556 ∧
      ((natOpTbl.getD j e0).flags / 2 % 2 == 0) = false) ∨
    (opN j ≠ natPredName ∧ (opN j = natBeqName || opN j = natBleName) = false ∧ (natOpTbl.getD j e0).ty = 8552 ∧
      ((natOpTbl.getD j e0).flags / 2 % 2 == 0) = true) := by
  decide +kernel

theorem f_dist : ∀ j < 15, opN j ≠ natName ∧ opN j ≠ natZeroName ∧ opN j ≠ natSuccName ∧ opN j ≠ boolName ∧
    opN j ≠ boolTrueName ∧ opN j ≠ boolFalseName := by
  decide +kernel

theorem idx_facts {st : Store} {hs : List (BitVec 32)} (hp : PinsOK st hs) {c j : Nat}
    (hj : nogIdx hs c = some j) :
    j < 15 ∧ c = hslot hs (27 + j) ∧ st.decodeN c = some (opN j) := by
  unfold nogIdx at hj
  obtain ⟨hlt, hpj, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
  have hj15 : j < 15 := natOpTbl_length ▸ hlt
  have hget : natOpTbl.getD j e0 = natOpTbl[j]'hlt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have h1 : hof hs (natOpTbl.getD j e0).nm = c := by
    rw [hget]
    exact beq_iff_eq.mp hpj
  have hc : c = hslot hs (27 + j) := by
    rw [← h1, f_nm j hj15]
    unfold hof
    congr 1
    omega
  exact ⟨hj15, hc, by rw [hc]; exact dec_ops hp (f_op j hj15)⟩

theorem ne_of_dec {st : Store} {a b : Handle} {A B : Name} (ha : st.decodeN a = some A)
    (hb : st.decodeN b = some B) (hne : A ≠ B) : a ≠ b := by
  rintro rfl
  rw [ha] at hb
  exact hne (Option.some.inj hb)

/-! ## The overlay view -/

theorem findV_push_ne {st : Store} {V : EnvV} {cv : CValH} {v : Handle} {hh : ReducibilityHint} {h : Handle}
    (hne : cv.name ≠ h) : (V.pushOvl (.defnInfo cv v hh)).findV st h = V.findV st h := by
  have hb : (cv.name == h) = false := by
    rw [Bool.beq_eq_decide_eq]
    exact decide_eq_false hne
  unfold EnvV.findV EnvV.pushOvl
  simp only [List.find?_cons, CInfoH.cv, hb]

theorem findV_push_self {st : Store} {V : EnvV} {cv : CValH} {v : Handle} {hh : ReducibilityHint} :
    (V.pushOvl (.defnInfo cv v hh)).findV st cv.name = some (.defnInfo cv v hh) := by
  have hb : (cv.name == cv.name) = true := beq_self_eq_true _
  unfold EnvV.findV EnvV.pushOvl
  simp only [List.find?_cons, CInfoH.cv, hb]

theorem findV_push_isSome {st : Store} {V : EnvV} {cv : CValH} {v : Handle} {hh : ReducibilityHint} (h : Handle) :
    ((V.pushOvl (.defnInfo cv v hh)).findV st h).isSome = (h == cv.name || (V.findV st h).isSome) := by
  by_cases e : cv.name = h
  · subst e
    rw [findV_push_self, beq_self_eq_true]
    rfl
  · rw [findV_push_ne e, Bool.beq_eq_decide_eq, decide_eq_false (Ne.symm e)]
    rfl

/-! ## `nat_shape`'s answer on a found constant -/

/-- `natShapeM`'s match, on the lookup's answer. -/
def shapeO (o : Option CInfoH) (kd t lp : Nat) : Bool :=
  match o with
  | some ci => decide ((kd = 0 ∨ ckOf ci = kd) ∧ ci.cv.type = t ∧ (lp = 0 ∨ ci.cv.lps = []))
  | none => false

theorem shape_x {T : Tables} (x : QX T) {st : Store} (hst : st = x.st) (n kd t lp : Nat) :
    natShapeM x n kd t lp = shapeO (x.V.findV st n) kd t lp := by
  subst hst
  rfl

theorem lit_form {T : Tables} (x : QX T) {st : Store} (hst : st = x.st) :
    nogLit x = (shapeO (x.V.findV st (hslot x.hs 3)) 4 (hslot x.hs 73) 1 &&
      (shapeO (x.V.findV st (hslot x.hs 4)) 5 (hslot x.hs 69) 1 &&
        shapeO (x.V.findV st (hslot x.hs 5)) 5 (hslot x.hs 74) 1)) := by
  subst hst
  rw [← Bool.and_assoc]
  rfl

theorem deps_form {T : Tables} (x : QX T) {st : Store} (hst : st = x.st) (c : Nat) (e : OpEntry) :
    nogDeps x c e = e.deps.all (fun o => hof x.hs o == c || (x.V.findV st (hof x.hs o)).isSome) := by
  subst hst
  rfl

/-! ## The term views -/

theorem expr_uniq {st : Store} (hwf : st.WF) {a b : Handle} {T : Expr}
    (ha : st.decodeE a = some T) (hb : st.decodeE b = some T) : a = b := by
  have h1 := internExprT_hit hwf ha
  rw [internExprT_hit hwf hb] at h1
  exact (congrArg Prod.fst (Option.some.inj h1)).symm

theorem fa_iff {st : Store} (hwf : st.WF) {hP ty A B d b : Handle}
    (hvP : st.viewE? hP = some (.forallE A B)) (heq : st.viewE? ty = some (.forallE d b)) :
    (ty == hP) = ((d == A) && (b == B)) := by
  have hiff : ty = hP ↔ (d = A ∧ b = B) := by
    constructor
    · rintro rfl
      rw [heq] at hvP
      simp only [Option.some.injEq, NodeE.forallE.injEq] at hvP
      exact hvP
    · rintro ⟨rfl, rfl⟩
      exact viewE_inj hwf heq hvP
  rw [Bool.beq_eq_decide_eq, Bool.beq_eq_decide_eq, Bool.beq_eq_decide_eq, ← Bool.decide_and]
  exact decide_eq_decide.mpr hiff

theorem fa_ne {st : Store} {hP ty A B : Handle} {o : Option NodeE} (hvP : st.viewE? hP = some (.forallE A B))
    (hv : st.viewE? ty = o) (hno : ∀ d b, o ≠ some (.forallE d b)) : (ty == hP) = false := by
  rw [Bool.beq_eq_decide_eq, decide_eq_false_iff_not]
  rintro rfl
  exact hno A B (hv.symm.trans hvP)

/-! ## The model's steps (the core's law `withStore s (store s) = s`) -/

section Steps

variable (C : CoreI)

theorem getSt_ok (s : C.CS) : NatPins.getSt C s = .ok (C.store s, s) := rfl

theorem findHd_ok (s : C.CS) (V : EnvV) (c : Handle) :
    NatPins.findHd C V c s = .ok (V.findV (C.store s) c, s) := rfl

variable (hws : ∀ s : C.CS, C.withStore s (C.store s) = s)
include hws

theorem nameH_ok {s : C.CS} (hwf : (C.store s).WF) {N : Name} {h : Handle}
    (hd : (C.store s).decodeN h = some N) : NatPins.nameH C N s = .ok (h, s) := by
  simp only [NatPins.nameH, CoreI.liftStore, internNameT_hit hwf N hd, hws]

theorem exprH_ok {s : C.CS} (hwf : (C.store s).WF) {T : Expr} {h : Handle}
    (hd : (C.store s).decodeE h = some T) : NatPins.exprH C T s = .ok (h, s) := by
  simp only [NatPins.exprH, CoreI.liftStore, internExprT_hit hwf hd, hws]

theorem findN_ok {s : C.CS} (hwf : (C.store s).WF) {V : EnvV} {N : Name} {h : Handle}
    (hd : (C.store s).decodeN h = some N) : NatPins.findN C V N s = .ok (V.findV (C.store s) h, s) := by
  unfold NatPins.findN
  rw [nb_ok (nameH_ok C hws hwf hd)]
  rfl

theorem isExpr_ok {s : C.CS} (hwf : (C.store s).WF) {T : Expr} {h' : Handle}
    (hd : (C.store s).decodeE h' = some T) (h : Handle) : NatPins.isExpr C h T s = .ok (h == h', s) := by
  unfold NatPins.isExpr
  rw [nb_ok (exprH_ok C hws hwf hd)]
  rfl

theorem lps_eq {s : C.CS} (hwf : (C.store s).WF) {T : Expr} {hT : Handle}
    (hT' : (C.store s).decodeE hT = some T) (cv : CValH) :
    (if cv.lps.isEmpty then NatPins.isExpr C cv.type T else pure false) s =
      .ok (decide (cv.type = hT ∧ cv.lps = []), s) := by
  cases hl : cv.lps with
  | nil =>
    rw [ite_eq_left (show List.isEmpty ([] : List Handle) = true from rfl), isExpr_ok C hws hwf hT', Bool.beq_eq_decide_eq]
    simp
  | cons u us =>
    rw [ite_eq_right (show ¬ ((u :: us).isEmpty = true) by simp)]
    simp only [reduceCtorEq, and_false, decide_false]
    rfl

theorem ind_eq {s : C.CS} (hwf : (C.store s).WF) {hT : Handle}
    (hT' : (C.store s).decodeE hT = some (.sort (.succ .zero))) (o : Option CInfoH) :
    NatPins.natIndOkH C o s = .ok (shapeO o 4 hT 1, s) := by
  rcases o with _ | ci
  · rfl
  · cases ci with
    | indInfo cv caps =>
      show (if cv.lps.isEmpty then NatPins.isExpr C cv.type (.sort (.succ .zero)) else pure false) s = _
      rw [lps_eq C hws hwf hT' cv]
      simp [shapeO, ckOf, CInfoH.cv]
    | _ => rfl

theorem zero_eq {s : C.CS} (hwf : (C.store s).WF) {hT : Handle}
    (hT' : (C.store s).decodeE hT = some (.const natName [])) (o : Option CInfoH) :
    NatPins.natZeroOkH C o s = .ok (shapeO o 5 hT 1, s) := by
  rcases o with _ | ci
  · rfl
  · cases ci with
    | ctorInfo cv np nf ind =>
      show (if cv.lps.isEmpty then NatPins.isExpr C cv.type (.const natName []) else pure false) s = _
      rw [lps_eq C hws hwf hT' cv]
      simp [shapeO, ckOf, CInfoH.cv]
    | _ => rfl

theorem succ_eq {s : C.CS} (hwf : (C.store s).WF) {hT : Handle}
    (hT' : (C.store s).decodeE hT = some (.forallE (.const natName []) (.const natName [])))
    (o : Option CInfoH) :
    NatPins.natSuccOkH C o s = .ok (shapeO o 5 hT 1, s) := by
  rcases o with _ | ci
  · rfl
  · cases ci with
    | ctorInfo cv np nf ind =>
      show (if cv.lps.isEmpty then NatPins.isExpr C cv.type (.forallE (.const natName []) (.const natName []))
        else pure false) s = _
      rw [lps_eq C hws hwf hT' cv]
      simp [shapeO, ckOf, CInfoH.cv]
    | _ => rfl

theorem bool_eq {s : C.CS} (hwf : (C.store s).WF) {V : EnvV} {n : Name} {h hB : Handle}
    (hd : (C.store s).decodeN h = some n) (hB' : (C.store s).decodeE hB = some (.const boolName [])) :
    NatPins.boolCtorOkH C V n s = .ok (shapeO (V.findV (C.store s) h) 0 hB 1, s) := by
  unfold NatPins.boolCtorOkH
  rw [nb_ok (findN_ok C hws hwf hd)]
  cases V.findV (C.store s) h with
  | none => rfl
  | some ci =>
    show (if ci.cv.lps.isEmpty then NatPins.isExpr C ci.cv.type (.const boolName []) else pure false) s = _
    rw [lps_eq C hws hwf hB' ci.cv]
    simp [shapeO]

theorem allFound_eq {s : C.CS} (hwf : (C.store s).WF) {hs : List (BitVec 32)} (hp : PinsOK (C.store s) hs)
    (V : EnvV) : ∀ (ks : List Nat), (∀ k ∈ ks, k < 15) →
      NatPins.allFoundH C V (ks.map opN) s =
        .ok (ks.all (fun k => (V.findV (C.store s) (hslot hs (27 + k))).isSome), s)
  | [], _ => rfl
  | k :: ks, hk => by
    have hd : (C.store s).decodeN (hslot hs (27 + k)) = some (opN k) :=
      dec_ops hp (f_op k (hk k (by simp)))
    simp only [List.map_cons, NatPins.allFoundH, List.all_cons]
    rw [nb_ok (findN_ok C hws hwf hd)]
    cases (V.findV (C.store s) (hslot hs (27 + k))).isSome
    · rfl
    · exact allFound_eq hwf hp V ks (fun k' h' => hk k' (by simp [h']))

/-- `natOpTyPinned` at `Nat.pred`: the stored type is the pinned `Nat → Nat` (by handle). -/
theorem tyPred_eq {s : C.CS} (hwf : (C.store s).WF) {V : EnvV} {ty hP hNat : Handle}
    (hP' : (C.store s).decodeE hP = some (.forallE (.const natName []) (.const natName [])))
    (hNat' : (C.store s).decodeE hNat = some (.const natName [])) :
    NatPins.natOpTyPinnedH C V natPredName ty s = .ok (hP == ty, s) := by
  obtain ⟨d, b, hvP, -, -, hd, hb⟩ := decodeE_forallE_inv hP'
  rw [expr_uniq hwf hd hNat', expr_uniq hwf hb hNat'] at hvP
  rw [nbeq_comm]
  unfold NatPins.natOpTyPinnedH
  rw [nb_ok (getSt_ok C s), ite_eq_left rfl]
  cases hv : (C.store s).viewE? ty with
  | none =>
    rw [fa_ne hvP hv (fun d b h => by cases h)]
    rfl
  | some v =>
    cases v
    case forallE dom body =>
      simp only []
      rw [fa_iff hwf hvP hv, nb_ok (isExpr_ok C hws hwf hNat' dom)]
      apply ite_and
      intro _
      unfold NatPins.natOpCodH
      rw [ite_eq_right (show ¬ ((natPredName = natBeqName || natPredName = natBleName) = true) by decide)]
      exact isExpr_ok C hws hwf hNat' body
    all_goals
      rw [fa_ne hvP hv (fun d b h => by cases h)]
      rfl

/-- `natOpTyPinned` at a binary op with a `Nat` codomain: the stored type is the pinned `Nat → Nat → Nat`. -/
theorem tyBin_eq {s : C.CS} (hwf : (C.store s).WF) {V : EnvV} {N : Name} (hpred : N ≠ natPredName)
    (hcmp : (N = natBeqName || N = natBleName) = false) {ty hB hNat : Handle}
    (hB' : (C.store s).decodeE hB =
      some (.forallE (.const natName []) (.forallE (.const natName []) (.const natName []))))
    (hNat' : (C.store s).decodeE hNat = some (.const natName [])) :
    NatPins.natOpTyPinnedH C V N ty s = .ok (hB == ty, s) := by
  obtain ⟨d, b1, hvB, -, -, hd, hb1⟩ := decodeE_forallE_inv hB'
  obtain ⟨d2, bd, hv1, -, -, hd2, hbd⟩ := decodeE_forallE_inv hb1
  rw [expr_uniq hwf hd hNat'] at hvB
  rw [expr_uniq hwf hd2 hNat', expr_uniq hwf hbd hNat'] at hv1
  rw [nbeq_comm]
  unfold NatPins.natOpTyPinnedH
  rw [nb_ok (getSt_ok C s), ite_eq_right hpred]
  cases hv : (C.store s).viewE? ty with
  | none =>
    rw [fa_ne hvB hv (fun d b h => by cases h)]
    rfl
  | some v =>
    cases v
    case forallE dom b₁ =>
      simp only []
      rw [fa_iff hwf hvB hv]
      cases hw : (C.store s).viewE? b₁ with
      | none =>
        rw [fa_ne hv1 hw (fun d b h => by cases h), Bool.and_false]
        rfl
      | some w =>
        cases w
        case forallE dom2 body =>
          simp only []
          rw [fa_iff hwf hv1 hw, nb_ok (isExpr_ok C hws hwf hNat' dom)]
          apply ite_and
          intro _
          rw [nb_ok (isExpr_ok C hws hwf hNat' dom2)]
          apply ite_and
          intro _
          unfold NatPins.natOpCodH
          rw [ite_eq_right (show ¬ ((N = natBeqName || N = natBleName) = true) by rw [hcmp]; exact Bool.false_ne_true)]
          exact isExpr_ok C hws hwf hNat' body
        all_goals
          rw [fa_ne hv1 hw (fun d b h => by cases h), Bool.and_false]
          rfl
    all_goals
      rw [fa_ne hvB hv (fun d b h => by cases h)]
      rfl

/-- `natOpTyPinned` at `Nat.beq` / `Nat.ble`: the stored type is the pinned `Nat → Nat → Bool`, and `Bool` is stored
at `Sort 1` with no level parameters. -/
theorem tyCmp_eq {s : C.CS} (hwf : (C.store s).WF) {V : EnvV} {N : Name} (hpred : N ≠ natPredName)
    (hcmp : (N = natBeqName || N = natBleName) = true) {ty hC hNat hB hBn hTy : Handle}
    (hC' : (C.store s).decodeE hC =
      some (.forallE (.const natName []) (.forallE (.const natName []) (.const boolName []))))
    (hNat' : (C.store s).decodeE hNat = some (.const natName []))
    (hB' : (C.store s).decodeE hB = some (.const boolName []))
    (hBn' : (C.store s).decodeN hBn = some boolName)
    (hTy' : (C.store s).decodeE hTy = some (.sort (.succ .zero))) :
    NatPins.natOpTyPinnedH C V N ty s = .ok ((hC == ty) && shapeO (V.findV (C.store s) hBn) 0 hTy 1, s) := by
  obtain ⟨d, b1, hvC, -, -, hd, hb1⟩ := decodeE_forallE_inv hC'
  obtain ⟨d2, bd, hv1, -, -, hd2, hbd⟩ := decodeE_forallE_inv hb1
  rw [expr_uniq hwf hd hNat'] at hvC
  rw [expr_uniq hwf hd2 hNat', expr_uniq hwf hbd hB'] at hv1
  rw [nbeq_comm]
  unfold NatPins.natOpTyPinnedH
  rw [nb_ok (getSt_ok C s), ite_eq_right hpred]
  cases hv : (C.store s).viewE? ty with
  | none =>
    rw [fa_ne hvC hv (fun d b h => by cases h)]
    rfl
  | some v =>
    cases v
    case forallE dom b₁ =>
      simp only []
      rw [fa_iff hwf hvC hv]
      cases hw : (C.store s).viewE? b₁ with
      | none =>
        rw [fa_ne hv1 hw (fun d b h => by cases h), Bool.and_false]
        rfl
      | some w =>
        cases w
        case forallE dom2 body =>
          simp only []
          rw [fa_iff hwf hv1 hw, Bool.and_assoc, Bool.and_assoc, nb_ok (isExpr_ok C hws hwf hNat' dom)]
          apply ite_and
          intro _
          rw [nb_ok (isExpr_ok C hws hwf hNat' dom2)]
          apply ite_and
          intro _
          unfold NatPins.natOpCodH
          rw [ite_eq_left hcmp, nb_ok (isExpr_ok C hws hwf hB' body)]
          apply ite_and
          intro _
          rw [nb_ok (findN_ok C hws hwf hBn')]
          cases V.findV (C.store s) hBn with
          | none => rfl
          | some ci =>
            show (if ci.cv.lps.isEmpty then NatPins.isExpr C ci.cv.type (.sort (.succ .zero)) else pure false) s = _
            rw [lps_eq C hws hwf hTy' ci.cv]
            simp [shapeO]
        all_goals
          rw [fa_ne hv1 hw (fun d b h => by cases h), Bool.and_false]
          rfl
    all_goals
      rw [fa_ne hvC hv (fun d b h => by cases h)]
      rfl

/-- **The guard of the block, as `nat_op_guard` answers it**. -/
theorem guard_run {T : Tables} (x : QX T) (a : NOGArgs) (s : C.CS) (hst : C.store s = x.st) (hrep : QRep x)
    {j : Nat} (hj : nogIdx x.hs a.cv.name = some j) :
    ((do let g ← NatPins.natOpGuardH C (x.V.pushOvl (.defnInfo a.cv a.v a.hh)) (opN j)
         if g then NatPins.natOpStoredOkH C (x.V.pushOvl (.defnInfo a.cv a.v a.hh)) (opN j) a.cv.name
         else pure false) : WM C.CS Bool) s =
      .ok (nogLit x && nogDeps x a.cv.name (natOpTbl.getD j e0) && nogBool x (natOpTbl.getD j e0) &&
        nogStored x a (natOpTbl.getD j e0), s) := by
  have hwf : (C.store s).WF := by rw [hst]; exact hrep.img.wf
  have hp : PinsOK (C.store s) x.hs := by rw [hst]; exact hrep.pins
  obtain ⟨hj15, -, hdN⟩ := idx_facts hp hj
  obtain ⟨d3, d4, d5, d42, d43, d44⟩ := f_dist j hj15
  have n3 := ne_of_dec hdN (dec_BI_N_NAT hp) d3
  have n4 := ne_of_dec hdN (dec_BI_N_NAT_ZERO hp) d4
  have n5 := ne_of_dec hdN (dec_BI_N_NAT_SUCC hp) d5
  have n42 := ne_of_dec hdN (dec_BI_N_BOOL hp) d42
  have n43 := ne_of_dec hdN (dec_BI_N_BOOL_TRUE hp) d43
  have n44 := ne_of_dec hdN (dec_BI_N_BOOL_FALSE hp) d44
  have hLit : NatPins.natLitSupportedH C (x.V.pushOvl (.defnInfo a.cv a.v a.hh)) s = .ok (nogLit x, s) := by
    rw [lit_form x hst]
    unfold NatPins.natLitSupportedH
    rw [nb_ok (findN_ok C hws hwf (dec_BI_N_NAT hp)), findV_push_ne n3,
      nb_ok (ind_eq C hws hwf (dec_BI_TYPE hp) _)]
    apply ite_and
    intro _
    rw [nb_ok (findN_ok C hws hwf (dec_BI_N_NAT_ZERO hp)), findV_push_ne n4,
      nb_ok (zero_eq C hws hwf (dec_BI_NAT hp) _)]
    apply ite_and
    intro _
    rw [nb_ok (findN_ok C hws hwf (dec_BI_N_NAT_SUCC hp)), findV_push_ne n5]
    exact succ_eq C hws hwf (dec_BI_TY_NAT_SUCC hp) _
  have hDeps : NatPins.allFoundH C (x.V.pushOvl (.defnInfo a.cv a.v a.hh)) (natOpDeps (opN j)) s =
      .ok (nogDeps x a.cv.name (natOpTbl.getD j e0), s) := by
    have hk : ∀ k ∈ (natOpTbl.getD j e0).deps.map didx, k < 15 := by
      intro k hk
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hk
      exact (f_didx j hj15 o ho).1
    rw [f_deps j hj15, allFound_eq C hws hwf hp _ _ hk, deps_form x hst, List.all_map]
    refine congrArg (fun r => Except.ok (r, s)) ?_
    apply nog_all_congr
    intro o ho
    simp only [Function.comp_apply, findV_push_isSome]
    rw [← (f_didx j hj15 o ho).2]
    rfl
  have hG : NatPins.natOpGuardH C (x.V.pushOvl (.defnInfo a.cv a.v a.hh)) (opN j) s =
      .ok (nogLit x && (nogDeps x a.cv.name (natOpTbl.getD j e0) && nogBool x (natOpTbl.getD j e0)), s) := by
    unfold NatPins.natOpGuardH
    rw [nb_ok hLit]
    apply ite_and
    intro _
    rw [nb_ok hDeps]
    apply ite_and
    intro _
    rw [f_bop j hj15]
    unfold nogBool
    cases hf : (natOpTbl.getD j e0).flags % 2 == 0
    · rw [ite_eq_left (show (!false) = true from rfl), Bool.false_or, shape_x x hst, shape_x x hst,
        nb_ok (bool_eq C hws hwf (dec_BI_N_BOOL_TRUE hp) (dec_BI_BOOL hp)), findV_push_ne n43]
      apply ite_and
      intro _
      rw [bool_eq C hws hwf (dec_BI_N_BOOL_FALSE hp) (dec_BI_BOOL hp), findV_push_ne n44]
      rfl
    · rfl
  have hStored : NatPins.natOpStoredOkH C (x.V.pushOvl (.defnInfo a.cv a.v a.hh)) (opN j) a.cv.name s =
      .ok (nogStored x a (natOpTbl.getD j e0), s) := by
    unfold NatPins.natOpStoredOkH nogStored
    rw [nb_ok (findHd_ok C s _ _), findV_push_self, Bool.and_assoc]
    simp only []
    apply ite_and
    intro _
    rcases f_cls j hj15 with ⟨hpred, hty, hfl⟩ | ⟨hpred, hcmp, hty, hfl⟩ | ⟨hpred, hcmp, hty, hfl⟩
    · rw [hpred, hty, hfl, Bool.true_or, Bool.and_true]
      exact tyPred_eq C hws hwf (dec_BI_TY_NAT_SUCC hp) (dec_BI_NAT hp)
    · rw [hty, hfl, Bool.false_or, shape_x x hst,
        tyCmp_eq C hws hwf hpred hcmp (dec_BI_TY_NAT_CMP hp) (dec_BI_NAT hp) (dec_BI_BOOL hp)
          (dec_BI_N_BOOL hp) (dec_BI_TYPE hp), findV_push_ne n42]
      rfl
    · rw [hty, hfl, Bool.true_or, Bool.and_true]
      exact tyBin_eq C hws hwf hpred hcmp (dec_BI_TY_NAT_BIN hp) (dec_BI_NAT hp)
  rw [nb_ok hG, Bool.and_assoc (nogLit x)]
  exact ite_and (fun _ => hStored)

end Steps

end NOGModel

open NOGModel

/-- **`nat_op_guard`'s model is the model's guard**: on a core
state whose store is the cells' store (`C.store s = x.st`, the images standing for it), with `c` decoding to `N`,
`natOpGuardM` answers `b` iff `natOpGuardH` then `natOpStoredOkH` at `V.pushOvl ci` answer `b`, the state handed back.
The core's one law used: `withStore s (store s) = s`. -/
theorem natOpGuardM_spec (C : CoreI) (hws : ∀ s : C.CS, C.withStore s (C.store s) = s) {T : Tables}
    (x : QX T) (a : NOGArgs) (s : C.CS) (N : Name) (b : Bool) (hst : C.store s = x.st) (hrep : QRep x)
    (hN : x.st.decodeN a.cv.name = some N) (hidx : (nogIdx x.hs a.cv.name).isSome) :
    natOpGuardM x a = some b ↔
      ((do let g ← NatPins.natOpGuardH C (x.V.pushOvl (.defnInfo a.cv a.v a.hh)) N
           if g then NatPins.natOpStoredOkH C (x.V.pushOvl (.defnInfo a.cv a.v a.hh)) N a.cv.name
           else pure false) : WM C.CS Bool) s = .ok (b, s) := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hidx
  obtain ⟨-, -, hdN⟩ := idx_facts hrep.pins hj
  have hNj : N = opN j := Option.some.inj (hN.symm.trans hdN)
  subst hNj
  rw [guard_run C hws x a s hst hrep hj]
  unfold natOpGuardM
  rw [hj]
  constructor
  · intro h
    have h' := Option.some.inj h
    subst h'
    rfl
  · intro h
    have h' := (Prod.mk.inj (Except.ok.inj h)).1
    subst h'
    rfl

theorem natOpGuardM_spec_true (C : CoreI) (T : Tables) (hws : ∀ s : C.CS, C.withStore s (C.store s) = s)
    (x : QX T) (a : NOGArgs) (s : C.CS) (N : Name) (hst : C.store s = x.st) (hrep : QRep x)
    (_hnm : ∃ ent, x.st.nodes[a.cv.name]? = some ent) (_hty : ∃ ent, x.st.nodes[a.cv.type]? = some ent)
    (hN : x.st.decodeN a.cv.name = some N) (hm : natOpGuardM x a = some true) :
    ((do let g ← NatPins.natOpGuardH C (x.V.pushOvl (.defnInfo a.cv a.v a.hh)) N
         if g then NatPins.natOpStoredOkH C (x.V.pushOvl (.defnInfo a.cv a.v a.hh)) N a.cv.name
         else pure false) : WM C.CS Bool) s = .ok (true, s) := by
  have hidx : (nogIdx x.hs a.cv.name).isSome := by
    cases h : nogIdx x.hs a.cv.name with
    | none =>
      unfold natOpGuardM at hm
      rw [h] at hm
      simp at hm
    | some j => rfl
  exact (natOpGuardM_spec C hws x a s N true hst hrep hN hidx).mp hm

end ConLecheX86.Prove.F9.PinsC
