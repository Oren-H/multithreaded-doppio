import ConLecheX86.F2.Prove.F9.PinsC.NatOpCertifyModel
import ConLecheX86.M4a.ByteOps
import ConLecheX86.M4a.EnvTest

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.NatPins
open ConLecheX86.Prove.F9.PinsC.NatOpCertify (CoreLaws getD_of_lt)

namespace ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertify

variable {C : CoreI}

/-! ## The substitution loop -/

def SubInvL (C : CoreI) (L : List (Expr × Expr)) (c v : Handle) (s0 : C.CS) (e : Nat) (ps : List (Handle × Handle))
    (s : C.CS) : Prop :=
  ∀ r, natEqsH.goF2 C c v (L.drop e) s = .ok r → natEqsH.goF2 C c v L s0 = .ok (ps ++ r.1, r.2)

theorem subInvL_start (L : List (Expr × Expr)) (c v : Handle) (s0 : C.CS) : SubInvL C L c v s0 0 [] s0 := by
  intro r hr
  simp only [List.drop_zero] at hr
  simp only [List.nil_append, hr]

/-- One equation on: the two sides are interned terms (they decode to the equation's sides), so the model's finds hit,
and the two substitutions are the code's. -/
theorem subInvL_step (hL : CoreLaws C) {L : List (Expr × Expr)} {c v : Handle} {s0 s : C.CS} {e : Nat}
    {ps : List (Handle × Handle)} (h : SubInvL C L c v s0 e ps s) (he : e < L.length)
    (hwf : (C.store s).WF) {hl hr a b : Handle} {st1 st2 : Store}
    (hdl : (C.store s).decodeE hl = some (L.getD e (default, default)).1)
    (hdr : (C.store s).decodeE hr = some (L.getD e (default, default)).2)
    (h1 : substConst0HF2 c v (C.store s) hl = some (a, st1))
    (h2 : substConst0HF2 c v st1 hr = some (b, st2)) :
    SubInvL C L c v s0 (e + 1) (ps ++ [(a, b)]) (C.withStore (C.withStore s st1) st2) := by
  intro r hr'
  have hd : L.drop e = L.getD e (default, default) :: L.drop (e + 1) := by
    rw [List.drop_eq_getElem_cons he, getD_of_lt _ _ he]
  have := h ((a, b) :: r.1, r.2) (by
    rw [hd]
    exact NatOpCertify.go_cons hL (ConLecheX86.F2.Prove.F9.PinsC.internExprT_hit hwf hdl)
      (ConLecheX86.F2.Prove.F9.PinsC.internExprT_hit hwf hdr) h1 h2 hr')
  rw [this, List.append_assoc, List.singleton_append]

theorem subInvL_stop {L : List (Expr × Expr)} {c v : Handle} {s0 s : C.CS} {n : Nat} {ps : List (Handle × Handle)}
    (h : SubInvL C L c v s0 n ps s) (hn : L.length ≤ n) : natEqsH.goF2 C c v L s0 = .ok (ps, s) := by
  have := h ([], s) (by
    rw [List.drop_eq_nil_of_le hn]
    rfl)
  rw [this, List.append_nil]

/-! ## The certification loop -/

/-- **The certification loop's invariant** at pair `e` and depth `d`: the model's run over all pairs from `s1` is its
run over the pairs from `e` on, from the current state `s`. -/
def CertInvD (C : CoreI) (V : EnvV) (d : Nat) (ps : List (Handle × Handle)) (s1 : C.CS) (e : Nat) (s : C.CS) : Prop :=
  certifyEqsH C V d ps s1 = certifyEqsH C V d (ps.drop e) s

theorem certInvD_start (V : EnvV) (d : Nat) (ps : List (Handle × Handle)) (s1 : C.CS) :
    CertInvD C V d ps s1 0 s1 := rfl

theorem certInvD_step {V : EnvV} {d : Nat} {ps : List (Handle × Handle)} {s1 s s' : C.CS} {e : Nat}
    (h : CertInvD C V d ps s1 e s) (he : e < ps.length)
    (hd : C.defeq V d (ps.getD e (0, 0)).1 (ps.getD e (0, 0)).2 s = .ok (true, s')) :
    CertInvD C V d ps s1 (e + 1) s' := by
  unfold CertInvD at h ⊢
  rw [h, List.drop_eq_getElem_cons he, ← getD_of_lt _ (0, 0) he]
  simp only [certifyEqsH, bind, StateT.bind, Except.bind]
  rw [hd]
  rfl

theorem certInvD_stop {V : EnvV} {d : Nat} {ps : List (Handle × Handle)} {s1 s : C.CS} {n : Nat}
    (h : CertInvD C V d ps s1 n s) (hn : ps.length ≤ n) : certifyEqsH C V d ps s1 = .ok (true, s) := by
  unfold CertInvD at h
  rw [h, List.drop_eq_nil_of_le hn]
  rfl

/-! ## The run of the check -/

/-- **The check's run** from the code's answers: `hT` the two environment tests, `hl` no level parameter, `ht` the
stored type is the pinned one, `hsub` the substituted equations, `hc` every comparison `true`. -/
theorem byteOpArmH_run {V : EnvV} {cv : CValH} {v : Handle} {hh : ReducibilityHint} {s : C.CS} {N : Name}
    {env : Env} (hL : CoreLaws C) (hwf : (C.store s).WF) (hN : (C.store s).decodeN cv.name = some N)
    (hV : V.decode (C.store s) = some env) (hT : (byteOpGuard env N && byteOpTowerOk env N) = true)
    (hl : cv.lps = []) (ht : (C.store s).decodeE cv.type = some (byteOpTy N))
    {ps : List (Handle × Handle)} {s1 : C.CS}
    (hsub : natEqsH.goF2 C cv.name v (byteOpEquations 0 N) s = .ok (ps, s1))
    {s2 : C.CS} (hc : certifyEqsH C V 3 ps s1 = .ok (true, s2)) :
    ByteOps.byteOpArmHF2 C V (.defnInfo cv v hh) cv.name s = .ok ((), s2) := by
  have hi := ConLecheX86.F2.Prove.F9.PinsC.internExprT_hit hwf ht
  have he : exprHF2 C (byteOpTy N) s = .ok (cv.type, s) := by
    simp only [exprHF2, CoreI.liftStore]
    rw [hi]; simp only [hL.ws]
  have hx : isExprF2 C cv.type (byteOpTy N) s = .ok (true, s) := by
    simp only [isExprF2, bind, StateT.bind, Except.bind]
    rw [he]
    simp [pure, StateT.pure, Except.pure]
  simp only [ByteOps.byteOpArmHF2, nameOf, envTestH, bind, StateT.bind, Except.bind, hN, hV, hT, ite_true, hl,
    List.isEmpty_nil]
  rw [hx]
  simp only [ite_true, StateT.bind, bind, Except.bind, ByteOps.byteEqsHF2]
  rw [hsub]
  simp only [hc, ite_true]
  rfl

end ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertify
