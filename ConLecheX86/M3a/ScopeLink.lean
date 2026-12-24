module

public import ConLecheX86.M3a.Scope
public import ConLecheX86.M1.Link
public import ConLeche.Verify.Cached.OpsC

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

theorem andO_some (a b : Bool) : andO (some a) (fun _ => some b) = some (a && b) := by
  cases a <;> rfl

/-- **`hasFvarS` is `Expr.hasFvar`.** -/
theorem hasFvarS_spec {st : Store} (hwf : st.WF) {h : Handle} {E : Expr}
    (hd : st.decodeE h = some E) : hasFvarS st h = E.hasFvar :=
  hasFV_spec hwf hd

/-- The exact header range decides `looseBVarsBounded`. -/
theorem lbb_cut {st : Store} (hwf : st.WF) {h : Handle} {E : Expr} {k : Nat}
    (hd : st.decodeE h = some E) (hc : st.lbr h < satLbr) :
    decide (st.lbr h ≤ k) = E.looseBVarsBounded k := by
  rw [(lbr_spec hwf hd).2 hc, Bool.eq_iff_iff, decide_eq_true_iff, Expr.looseBVarsBounded_iff]

/-- **`looseBVarsBoundedS` is `Expr.looseBVarsBounded`** (and never gives up on a well-formed store). -/
theorem looseBVarsBoundedS_spec {st : Store} (hwf : st.WF) :
    ∀ (E : Expr) (k : Nat) (h : Handle), st.decodeE h = some E →
    looseBVarsBoundedS st k h = some (E.looseBVarsBounded k) := by
  intro E
  induction E with
  | bvar i =>
    intro k h hd
    rw [looseBVarsBoundedS]
    split
    · rename_i hc; rw [lbb_cut hwf hd hc]
    · simp only [decodeE_bvar_inv hd, Expr.looseBVarsBounded]
  | fvar idx T _ =>
    intro k h hd
    rw [looseBVarsBoundedS]
    split
    · rename_i hc; rw [lbb_cut hwf hd hc]
    · obtain ⟨_, ty, -, hv, _, _⟩ := decodeE_fvar_inv hd
      simp only [hv, Expr.looseBVarsBounded]
  | sort u =>
    intro k h hd
    rw [looseBVarsBoundedS]
    split
    · rename_i hc; rw [lbb_cut hwf hd hc]
    · obtain ⟨uh, hv, _, _⟩ := decodeE_sort_inv hd
      simp only [hv, Expr.looseBVarsBounded]
  | const n us =>
    intro k h hd
    rw [looseBVarsBoundedS]
    split
    · rename_i hc; rw [lbb_cut hwf hd hc]
    · obtain ⟨nh, ush, hv, _⟩ := decodeE_const_inv hd
      simp only [hv, Expr.looseBVarsBounded]
  | lit l =>
    intro k h hd
    rw [looseBVarsBoundedS]
    split
    · rename_i hc; rw [lbb_cut hwf hd hc]
    · cases l with
      | natVal v => simp only [decodeE_natLit_inv hd, Expr.looseBVarsBounded]
      | strVal x =>
        obtain ⟨sh, hv, _, _⟩ := decodeE_strLit_inv hd
        simp only [hv, Expr.looseBVarsBounded]
      | byteArrayVal x =>
        obtain ⟨sh, hv, -, -, -⟩ := decodeE_byteLit_inv hd
        simp only [hv, Expr.looseBVarsBounded]
  | app F A ihf iha =>
    intro k h hd
    rw [looseBVarsBoundedS]
    split
    · rename_i hc; rw [lbb_cut hwf hd hc]
    · obtain ⟨f, a, hv, hlf, hla, hf, ha⟩ := decodeE_app_inv hd
      simp only [hv, dif_pos hlf, dif_pos hla, ihf k f hf, iha k a ha, andO_some,
        Expr.looseBVarsBounded]
  | lam T B iht ihb =>
    intro k h hd
    rw [looseBVarsBoundedS]
    split
    · rename_i hc; rw [lbb_cut hwf hd hc]
    · obtain ⟨ty, b, hv, hlt, hlb, hty, hb⟩ := decodeE_lam_inv hd
      simp only [hv, dif_pos hlt, dif_pos hlb, iht k ty hty, ihb (k + 1) b hb, andO_some,
        Expr.looseBVarsBounded]
  | forallE T B iht ihb =>
    intro k h hd
    rw [looseBVarsBoundedS]
    split
    · rename_i hc; rw [lbb_cut hwf hd hc]
    · obtain ⟨ty, b, hv, hlt, hlb, hty, hb⟩ := decodeE_forallE_inv hd
      simp only [hv, dif_pos hlt, dif_pos hlb, iht k ty hty, ihb (k + 1) b hb, andO_some,
        Expr.looseBVarsBounded]
  | letE T V B iht ihv ihb =>
    intro k h hd
    rw [looseBVarsBoundedS]
    split
    · rename_i hc; rw [lbb_cut hwf hd hc]
    · obtain ⟨ty, x, b, hv, hlt, hlx, hlb, hty, hx, hb⟩ := decodeE_letE_inv hd
      simp only [hv, dif_pos hlt, dif_pos hlx, dif_pos hlb, iht k ty hty, ihv k x hx,
        ihb (k + 1) b hb, andO_some, Expr.looseBVarsBounded, Bool.and_assoc]
  | proj sn i e ih =>
    intro k h hd
    rw [looseBVarsBoundedS]
    split
    · rename_i hc; rw [lbb_cut hwf hd hc]
    · obtain ⟨nh, eh, hv, _, hle, _, he⟩ := decodeE_proj_inv hd
      simp only [hv, dif_pos hle, ih k eh he, Expr.looseBVarsBounded]

/-- A term without an fvar is scoped at every cursor. -/
theorem wscopedB_of_hasFvar_false :
    ∀ (E : Expr) (d : Nat), E.hasFvar = false → E.wscopedB d = true := by
  intro E
  induction E <;> intro d h <;> simp_all [Expr.hasFvar, Expr.wscopedB]

theorem wscoped_cut {st : Store} (hwf : st.WF) {h : Handle} {E : Expr} {d : Nat}
    (hd : st.decodeE h = some E) (hc : (!st.hasFV h) = true) : true = E.wscopedB d := by
  have : E.hasFvar = false := by rw [← hasFV_spec hwf hd]; simpa using hc
  exact (wscopedB_of_hasFvar_false E d this).symm

/-- **On a term that is well scoped at the depth the walk answers yes**, as con-leche's test does (and it never gives up on a well-formed store). At a depth of
at most `2 ^ 29` such a term has open variables alone: a number below `2 ^ 29` is the variable's own, and a name is one that is open. -/
theorem wscopedBW_true {st : Store} (hwf : st.WF) :
    ∀ (E : Expr) (d : Nat) (h : Handle), d ≤ 2 ^ 29 → st.decodeE h = some E → Expr.WScoped d E →
    wscopedBW st d h = some true := by
  intro E
  induction E with
  | bvar i =>
    intro d h hd29 hd hw
    rw [wscopedBW]
    split
    · rfl
    · simp only [decodeE_bvar_inv hd]
  | fvar idx T iht =>
    intro d h hd29 hd hw
    rw [wscopedBW]
    split
    · rfl
    · obtain ⟨i, ty, hcode, hv, hlt, hty⟩ := decodeE_fvar_inv hd
      simp only [hv, dif_pos hlt]
      rw [Expr.WScoped] at hw
      by_cases hn : 2 ^ 29 ≤ i
      · rw [if_pos hn]
      · have hi : i < 2 ^ 29 := Nat.lt_of_not_le hn
        have he : idx = i := by
          have h1 := hw.1
          rw [hcode] at h1 ⊢
          simp only [numIn, hi, if_true] at h1 ⊢
          split at h1
          · rename_i h0; rw [if_pos h0]
          · omega
        subst he
        rw [if_neg hn, if_pos hw.1]
        exact iht idx ty (Nat.le_of_lt hi) hty hw.2
  | sort u =>
    intro d h hd29 hd hw
    rw [wscopedBW]
    split
    · rfl
    · obtain ⟨uh, hv, _, _⟩ := decodeE_sort_inv hd
      simp only [hv]
  | const n us =>
    intro d h hd29 hd hw
    rw [wscopedBW]
    split
    · rfl
    · obtain ⟨nh, ush, hv, _⟩ := decodeE_const_inv hd
      simp only [hv]
  | lit l =>
    intro d h hd29 hd hw
    rw [wscopedBW]
    split
    · rfl
    · cases l with
      | natVal v => simp only [decodeE_natLit_inv hd]
      | strVal x =>
        obtain ⟨sh, hv, _, _⟩ := decodeE_strLit_inv hd
        simp only [hv]
      | byteArrayVal x =>
        obtain ⟨sh, hv, -, -, -⟩ := decodeE_byteLit_inv hd
        simp only [hv]
  | app F A ihf iha =>
    intro d h hd29 hd hw
    rw [wscopedBW]
    split
    · rfl
    · obtain ⟨f, a, hv, hlf, hla, hf, ha⟩ := decodeE_app_inv hd
      rw [Expr.WScoped] at hw
      simp only [hv, dif_pos hlf, dif_pos hla, ihf d f hd29 hf hw.1, iha d a hd29 ha hw.2, andO_some, Bool.and_self]
  | lam T B iht ihb =>
    intro d h hd29 hd hw
    rw [wscopedBW]
    split
    · rfl
    · obtain ⟨ty, b, hv, hlt, hlb, hty, hb⟩ := decodeE_lam_inv hd
      rw [Expr.WScoped] at hw
      simp only [hv, dif_pos hlt, dif_pos hlb, iht d ty hd29 hty hw.1, ihb d b hd29 hb hw.2, andO_some, Bool.and_self]
  | forallE T B iht ihb =>
    intro d h hd29 hd hw
    rw [wscopedBW]
    split
    · rfl
    · obtain ⟨ty, b, hv, hlt, hlb, hty, hb⟩ := decodeE_forallE_inv hd
      rw [Expr.WScoped] at hw
      simp only [hv, dif_pos hlt, dif_pos hlb, iht d ty hd29 hty hw.1, ihb d b hd29 hb hw.2, andO_some, Bool.and_self]
  | letE T V B iht ihv ihb =>
    intro d h hd29 hd hw
    rw [wscopedBW]
    split
    · rfl
    · obtain ⟨ty, x, b, hv, hlt, hlx, hlb, hty, hx, hb⟩ := decodeE_letE_inv hd
      rw [Expr.WScoped] at hw
      simp only [hv, dif_pos hlt, dif_pos hlx, dif_pos hlb, iht d ty hd29 hty hw.1, ihv d x hd29 hx hw.2.1,
        ihb d b hd29 hb hw.2.2, andO_some, Bool.and_self]
  | proj sn i e ih =>
    intro d h hd29 hd hw
    rw [wscopedBW]
    split
    · rfl
    · obtain ⟨nh, eh, hv, _, hle, _, he⟩ := decodeE_proj_inv hd
      rw [Expr.WScoped] at hw
      simp only [hv, dif_pos hle, ih d eh hd29 he hw]

end ConLecheX86.Link
