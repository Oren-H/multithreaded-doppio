module

public import ConLeche.Verify.KnotInduct
public import ConLecheX86.M2.ExtKeep
public import ConLecheX86.M1.LinkHdr
import ConLecheX86.M2.Ext

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLecheX86.Model ConLecheX86.Link

/-- The bound of the variables, as a number and as a test. -/
theorem bounded_iff : ∀ {e : Expr} {n : Nat}, e.looseBVarsBounded n = true ↔ e.bvarBound ≤ n := by
  intro e
  induction e with
  | bvar i => intro n; simp only [Expr.looseBVarsBounded, Expr.bvarBound, decide_eq_true_eq]; omega
  | app f a ih1 ih2 => intro n; simp only [Expr.looseBVarsBounded, Expr.bvarBound, Bool.and_eq_true, ih1, ih2]; omega
  | lam t b ih1 ih2 => intro n; simp only [Expr.looseBVarsBounded, Expr.bvarBound, Bool.and_eq_true, ih1, ih2]; omega
  | forallE t b ih1 ih2 => intro n; simp only [Expr.looseBVarsBounded, Expr.bvarBound, Bool.and_eq_true, ih1, ih2]; omega
  | letE t v b ih1 ih2 ih3 => intro n; simp only [Expr.looseBVarsBounded, Expr.bvarBound, Bool.and_eq_true, ih1, ih2, ih3]; omega
  | proj sn i s ih => intro n; simp only [Expr.looseBVarsBounded, Expr.bvarBound, ih]
  | _ => intro n; simp [Expr.looseBVarsBounded, Expr.bvarBound]

/-- **No part of the term has a range that the store does not know** (`satLbr`): every variable's number is small. -/
def NoSat : Expr → Prop
  | .bvar i => i + 1 < satLbr
  | .app f a => NoSat f ∧ NoSat a
  | .lam t b | .forallE t b => NoSat t ∧ NoSat b
  | .letE t v b => NoSat t ∧ NoSat v ∧ NoSat b
  | .proj _ _ e => NoSat e
  | .fvar .. | .sort _ | .const .. | .lit _ => True

/-- The stored range is the true one exactly where no part's is unknown. -/
theorem noSat_iff {st : Store} (hwf : st.WF) {X : Expr} : ∀ {h : Handle}, st.decodeE h = some X → (st.lbr h < satLbr ↔ NoSat X) := by
  induction X with
  | bvar i =>
    intro h hd
    have hv := decodeE_bvar_inv hd
    simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, lbrSucc, NoSat]
    omega
  | fvar idx ety _ =>
    intro h hd
    obtain ⟨_, ty, -, hv, -, -⟩ := decodeE_fvar_inv hd
    simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, NoSat]; decide
  | sort u =>
    intro h hd
    obtain ⟨uh, hv, -, -⟩ := decodeE_sort_inv hd
    simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, NoSat]; decide
  | const n us =>
    intro h hd
    obtain ⟨nh, ush, hv, -, -, -, -⟩ := decodeE_const_inv hd
    simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, NoSat]; decide
  | app ef ea ihf iha =>
    intro h hd
    obtain ⟨f, a, hv, -, -, hf, ha⟩ := decodeE_app_inv hd
    simp only [NoSat, ← ihf hf, ← iha ha]
    simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf]
    omega
  | lam et eb iht ihb =>
    intro h hd
    obtain ⟨t, b, hv, -, -, ht, hb⟩ := decodeE_lam_inv hd
    have h2 := (lbr_spec hwf hb).1
    simp only [NoSat, ← iht ht, ← ihb hb]
    simp only [Store.lbr] at h2
    simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, lbrPred]
    split <;> omega
  | forallE et eb iht ihb =>
    intro h hd
    obtain ⟨t, b, hv, -, -, ht, hb⟩ := decodeE_forallE_inv hd
    have h2 := (lbr_spec hwf hb).1
    simp only [NoSat, ← iht ht, ← ihb hb]
    simp only [Store.lbr] at h2
    simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, lbrPred]
    split <;> omega
  | letE et ev eb iht ihv ihb =>
    intro h hd
    obtain ⟨t, v, b, hv, -, -, -, ht, hv', hb⟩ := decodeE_letE_inv hd
    have h2 := (lbr_spec hwf hb).1
    simp only [NoSat, ← iht ht, ← ihv hv', ← ihb hb]
    simp only [Store.lbr] at h2
    simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, lbrPred]
    split <;> omega
  | lit l =>
    intro h hd
    cases l with
    | natVal v =>
      have hv := decodeE_natLit_inv hd
      simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, NoSat]; decide
    | strVal x =>
      obtain ⟨sh, hv, -, -⟩ := decodeE_strLit_inv hd
      simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, NoSat]; decide
    | byteArrayVal b =>
      obtain ⟨w, hv, -, -, -⟩ := decodeE_byteLit_inv hd
      simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf, NoSat]; decide
  | proj n i ee ih =>
    intro h hd
    obtain ⟨nh, eh, hv, -, -, -, he⟩ := decodeE_proj_inv hd
    simp only [NoSat, ← ih he]
    simp only [Store.lbr, hdrD_of_viewE hwf hv, hdrOf]

/-- A term of the stored range 0 has no loose variable, and no part of an unknown range. -/
theorem closed_noSat {st : Store} (hwf : st.WF) {h : Handle} {X : Expr} (hd : st.decodeE h = some X) (h0 : st.lbr h = 0) :
    X.looseBVarsBounded 0 = true ∧ NoSat X := by
  have hs : st.lbr h < satLbr := by rw [h0]; decide
  refine ⟨bounded_iff.mpr ?_, (noSat_iff hwf hd).mp hs⟩
  rw [← (lbr_spec hwf hd).2 hs, h0]
  exact Nat.le_refl _

/-- The way back. -/
theorem lbr_of_closed {st : Store} (hwf : st.WF) {h : Handle} {X : Expr} (hd : st.decodeE h = some X) (hb : X.looseBVarsBounded 0 = true) (hn : NoSat X) :
    st.lbr h = 0 := by
  rw [(lbr_spec hwf hd).2 ((noSat_iff hwf hd).mpr hn)]; exact Nat.le_zero.mp (bounded_iff.mp hb)

/-- **What the loop of `whnf` answers on `X'` within `n` rounds is what it answers on `X` within `n + k`**, both ways. -/
def LUp (mode : CheckMode) (eager : Bool) (env : Env) (d k : Nat) (X' X : Expr) : Prop :=
  ∀ n v, whnfLoop (pureFns mode eager env) env d n X' = .ok v ↔ whnfLoop (pureFns mode eager env) env d (n + k) X = .ok v

/-- `fun (_ : t1) .. (_ : tn) => b`. -/
def lamsOf (ts : List Expr) (b : Expr) : Expr := ts.foldr (fun t e => .lam t e) b

/-- The most rounds of the loop that a kept head form stands for. -/
def hotRounds : Nat := 8

/-- **The meaning of a kept head form** `Q` of `P`: a lambda of `n` binders at least; on `n` arguments or more the loop of `whnf` answers on it what it answers on
`P`, within `hotRounds` rounds more, at every depth. -/
def HeadForm (eager : Bool) (env : Env) (P Q : Expr) : Prop :=
  ∃ (ts : List Expr) (b : Expr) (j : Nat), Q = lamsOf ts b ∧ ts ≠ [] ∧ j ≤ hotRounds ∧ ∀ (d : Nat) (ys : List Expr), ts.length ≤ ys.length →
    (∀ y ∈ ys, y.looseBVarsBounded 0 = true) → LUp .verified eager env d j (Expr.mkAppN Q ys) (Expr.mkAppN P ys)

/-- **What is kept**: `Q` is a head form of `X` in every environment over the prefix `P`. -/
def HeadKept (P : Env) (eager : Bool) (X Q : Expr) : Prop := ∀ env, EnvWF env → Kept.EnvExtT P env → HeadForm eager env X Q

/-- A longer prefix keeps it. -/
theorem HeadKept.kept {P P' : Env} (hP : Kept.EnvExtT P P') {eager : Bool} {X Q : Expr} (h : HeadKept P eager X Q) : HeadKept P' eager X Q :=
  fun env hw hx => h env hw (Kept.envExt_trans hP hx)

end ConLecheX86.Link.Head
