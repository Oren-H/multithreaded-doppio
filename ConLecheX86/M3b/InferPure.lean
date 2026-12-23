-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
module

public import ConLeche.Verify.Knot
public import ConLeche.Verify.BetaSpine
public import ConLeche.Verify.InferLemmas

@[expose] public section

namespace ConLecheX86.Link

open ConLeche

variable {r : CoreFns} {env : Env} {d : Nat}

/-! ## The leaf clauses, any record -/

theorem inferBody_sort (u : Level) : inferBody r env d (.sort u) = .ok (.sort (.succ u)) := rfl

theorem inferBody_fvar {idx : Nat} {ty : Expr} (h : idx < d) :
    inferBody r env d (.fvar idx ty) = .ok ty := by
  simp only [inferBody, h, ↓reduceIte]; rfl

theorem inferBody_const {n : Name} {us : List Level} {ci : ConstantInfo} (hf : env.find? n = some ci)
    (hl : us.length = ci.toConstantVal.levelParams.length) :
    inferBody r env d (.const n us) =
      .ok (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us) := by
  simp only [inferBody, hf, hl]; rfl

theorem inferBody_natLit {n : Nat} (h : natLitStored env = true) :
    inferBody r env d (.lit (.natVal n)) = .ok (.const natName []) := by
  simp only [inferBody, h]; rfl

theorem inferBody_strLit {s : String} (h : strLitStored env = true) (ht : strTableOk env = true) :
    inferBody r env d (.lit (.strVal s)) = .ok (.const stringName []) := by
  simp only [inferBody, h, ht]; rfl

theorem inferBody_byteLit {b : ByteArray} (h : byteLitStored env = true) (ht : byteTableOk env = true) :
    inferBody r env d (.lit (.byteArrayVal b)) = .ok (.const byteArrayName []) := by
  simp only [inferBody, h, ht]; rfl

/-- The projection clause. -/
theorem inferBody_proj {i : Nat} {sn T : Name} {pe te tpe : Expr} {us : List Level} {entry : ProjEntry}
    (hpe : r.infer d pe = .ok tpe) (hw : r.whnf d tpe = .ok te) (hh : te.getAppFn = .const T us)
    (ht : env.findProj? T i = some entry)
    (hg : T = sn ∧ te.getAppArgs.length = entry.numParams ∧ us.length = entry.levelParams.length)
    (hgd : checkProjGuard r.inferIO r.whnf env entry us = .ok ()) :
    inferBody r env d (.proj sn i pe) = .ok (entry.typeAt us te.getAppArgs pe) := by
  simp only [inferBody, hpe, hw, hh, ht, bind, Except.bind]
  rw [ite_eq_left_iff.mpr (fun hn => absurd hg hn)]
  simp only [hgd]; rfl

/-- The `let` clause. -/
theorem inferBody_letE {ty v b tty tv res : Expr} {u : Level}
    (htty : r.infer d ty = .ok tty) (hs : ensureSort r env d tty = .ok u)
    (htv : r.infer d v = .ok tv) (hde : r.defeq d tv ty = .ok true)
    (hr : r.infer d (b.instantiate1 v) = .ok res) :
    inferBody r env d (.letE ty v b) = .ok res := by
  simp only [inferBody, htty, hs, htv, hde, hr, bind, Except.bind]; rfl

/-- The ∀ clause, up to its tail. -/
theorem inferBody_forallE {ty b tty res : Expr} {u : Level}
    (htty : r.infer d ty = .ok tty) (hw : r.whnf d tty = .ok (.sort u))
    (htail : (do
        let v ← ensureSort r env (d + 1) (← r.infer (d + 1) (b.instantiate1 (.fvar d ty)))
        pure (Expr.sort (.imax u v))) = .ok res) :
    inferBody r env d (.forallE ty b) = .ok res := by
  simp only [inferBody, htty, hw, bind, Except.bind]
  exact htail

/-- The λ clause, up to its tail. -/
theorem inferBody_lam {ty b tty res : Expr} {u : Level}
    (htty : r.infer d ty = .ok tty) (hw : r.whnf d tty = .ok (.sort u))
    (htail : (do
        let bt ← r.infer (d + 1) (b.instantiate1 (.fvar d ty))
        pure (Expr.forallE ty (bt.abstract1 d))) = .ok res) :
    inferBody r env d (.lam ty b) = .ok res := by
  simp only [inferBody, htty, hw, bind, Except.bind]
  exact htail

/-! ## The io body: the clauses it shares with the full body, on the io view -/

/-- The io ∀ clause: the same rule as the full body's. -/
theorem inferBodyIO_forallE {ty b tty bt : Expr} {u v : Level}
    (htty : r.infer d ty = .ok tty) (hw : r.whnf d tty = .ok (.sort u))
    (hbt : r.infer (d + 1) (b.instantiate1 (.fvar d ty)) = .ok bt)
    (hv : ensureSort r env (d + 1) bt = .ok v) :
    inferBodyIO r env d (.forallE ty b) = .ok (.sort (.imax u v)) := by
  simp only [inferBodyIO, htty, hw, hbt, hv, bind, Except.bind]; rfl

/-- The io λ clause: no domain run. -/
theorem inferBodyIO_lam {ty b bt : Expr}
    (hbt : r.infer (d + 1) (b.instantiate1 (.fvar d ty)) = .ok bt) :
    inferBodyIO r env d (.lam ty b) = .ok (.forallE ty (bt.abstract1 d)) := by
  simp only [inferBodyIO, hbt, bind, Except.bind]; rfl

/-- The io `let` clause: the body at its value. -/
theorem inferBodyIO_letE {ty v b res : Expr} (h : r.infer d (b.instantiate1 v) = .ok res) :
    inferBodyIO r env d (.letE ty v b) = .ok res := by
  simp only [inferBodyIO]; exact h

/-- On the io view, every clause of `inferBodyIO` other than app, ∀, λ and `let` is `inferBody`'s: the
leaf clauses are equal text, and the projection guard's inference slot is `r.inferIO` on both sides
(`(CoreFns.ioView r).infer = r.inferIO = (CoreFns.ioView r).inferIO`). This is what lets the working
model's io body dispatch those views to its full body on the io record, as CoreC's `inferBodyIOI` does. -/
theorem inferBodyIO_eq_inferBody_ioView (e : Expr)
    (happ : ∀ f a, e ≠ .app f a) (hpi : ∀ t b, e ≠ .forallE t b) (hlam : ∀ t b, e ≠ .lam t b)
    (hlet : ∀ t v b, e ≠ .letE t v b) :
    inferBodyIO (CoreFns.ioView r) env d e = inferBody (CoreFns.ioView r) env d e := by
  cases e with
  | app f a => exact absurd rfl (happ f a)
  | forallE t b => exact absurd rfl (hpi t b)
  | lam t b => exact absurd rfl (hlam t b)
  | letE t v b => exact absurd rfl (hlet t v b)
  | lit l => cases l <;> rfl
  | _ => rfl

end ConLecheX86.Link
