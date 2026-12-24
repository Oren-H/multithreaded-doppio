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

/-! ## The term views -/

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

end Steps

end NOGModel

open NOGModel

end ConLecheX86.Prove.F9.PinsC
