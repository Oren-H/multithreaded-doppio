import ConLecheX86.F2.Prove.F9.PinsC.NatOpCertifyIface
import ConLecheX86.F2.Prove.F9.PinsC.NatOpGuardIface
import ConLecheX86.F2.Prove.F9.PinsC.InternHit
import ConLecheX86.F2.Roots.R02SubstConst0
import ConLecheX86.Prove.F9.PinsC.BiSlots
import ConLecheX86.Prove.F9.PinsC.NatOpCertifyModel

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.NatPins
open ConLecheX86.Prove.F9.PinsC.NatOpCertify (CoreLaws getD_of_lt findV_pushOvl_self)

namespace ConLecheX86.F2.Prove.F9.PinsC.NatOpCertify

variable {C : CoreI}

/-- **The block's run** from the code's three answers: the guard said `true`, the substitutions gave the pairs
`ps`, every `defeq` of them said `true`. -/
theorem natOpArmH_run {V : EnvV} {cv : CValH} {v : Handle} {hh : ReducibilityHint}
    {s : C.CS} {N : Name} (hN : (C.store s).decodeN cv.name = some N)
    (hg : guardM C V (.defnInfo cv v hh) N cv.name s = .ok (true, s))
    {ps : List (Handle × Handle)} {s1 : C.CS} (hsub : natEqsHF2 C N cv.name v s = .ok (ps, s1))
    {s2 : C.CS} (hcert : certifyNatEqsH C V ps s1 = .ok (true, s2)) :
    natOpArmHF2 C V (.defnInfo cv v hh) cv.name s = .ok ((), s2) := by
  simp only [guardM, bind, StateT.bind, Except.bind] at hg
  simp only [natOpArmHF2, nameOf, bind, StateT.bind, Except.bind, hN]
  rcases hgd : natOpGuardHF2 C (V.pushOvl (.defnInfo cv v hh)) N s with _ | ⟨g, s'⟩
  · rw [hgd] at hg; cases hg
  · rw [hgd] at hg
    cases g
    · simp only [Bool.false_eq_true, ite_false, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at hg
      exact absurd hg.1 (by decide)
    · simp only [ite_true] at hg ⊢
      simp only [StateT.bind]
      rw [hg]
      simp only [ite_true, findHd, getSt, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
      have hf := findV_pushOvl_self (C.store s) V (.defnInfo cv v hh)
      simp only [CInfoH.cv] at hf
      rw [hf]
      simp only [StateT.bind]
      rw [hsub]
      simp only [bind, Except.bind]
      rw [hcert]
      rfl

/-! ## The substitution loop -/

/-- One equation of the substitution loop: both sides found (hits), then substituted, lhs first. -/
theorem go_cons (hL : CoreLaws C) {c v : Handle} {eq : Expr × Expr} {rest : List (Expr × Expr)} {s : C.CS}
    {hl hr a b : Handle} {st1 st2 : Store}
    (hil : internExprTF2 eq.1 (C.store s) = some (hl, C.store s))
    (hir : internExprTF2 eq.2 (C.store s) = some (hr, C.store s))
    (h1 : substConst0HF2 c v (C.store s) hl = some (a, st1))
    (h2 : substConst0HF2 c v st1 hr = some (b, st2)) {r : List (Handle × Handle) × C.CS}
    (hr' : natEqsH.goF2 C c v rest (C.withStore (C.withStore s st1) st2) = .ok r) :
    natEqsH.goF2 C c v (eq :: rest) s = .ok ((a, b) :: r.1, r.2) := by
  simp only [natEqsH.goF2, exprHF2, CoreI.liftStore, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
  rw [hil]; simp only [hL.ws]; rw [hir]; simp only [hL.ws]; rw [h1]; simp only [hL.sw]; rw [h2]
  simp only
  rw [hr']

def SubInv (C : CoreI) (N : Name) (c v : Handle) (s0 : C.CS) (e : Nat) (ps : List (Handle × Handle))
    (s : C.CS) : Prop :=
  ∀ r, natEqsH.goF2 C c v ((natOpEquations 0 N).drop e) s = .ok r → natEqsHF2 C N c v s0 = .ok (ps ++ r.1, r.2)

theorem subInv_start (N : Name) (c v : Handle) (s0 : C.CS) : SubInv C N c v s0 0 [] s0 := by
  intro r hr
  simp only [List.drop_zero] at hr
  simp only [natEqsHF2, List.nil_append, hr]

theorem subInv_step (hL : CoreLaws C) {N : Name} {c v : Handle} {s0 s : C.CS} {e : Nat}
    {ps : List (Handle × Handle)} (h : SubInv C N c v s0 e ps s) (he : e < (natOpEquations 0 N).length)
    (hwf : (C.store s).WF) {hl hr a b : Handle} {st1 st2 : Store}
    (hdl : (C.store s).decodeE hl = some ((natOpEquations 0 N).getD e (default, default)).1)
    (hdr : (C.store s).decodeE hr = some ((natOpEquations 0 N).getD e (default, default)).2)
    (h1 : substConst0HF2 c v (C.store s) hl = some (a, st1))
    (h2 : substConst0HF2 c v st1 hr = some (b, st2)) :
    SubInv C N c v s0 (e + 1) (ps ++ [(a, b)]) (C.withStore (C.withStore s st1) st2) := by
  intro r hr'
  have hd : (natOpEquations 0 N).drop e =
      (natOpEquations 0 N).getD e (default, default) :: (natOpEquations 0 N).drop (e + 1) := by
    rw [List.drop_eq_getElem_cons he, getD_of_lt _ _ he]
  have := h ((a, b) :: r.1, r.2) (by
    rw [hd]
    exact go_cons hL (ConLecheX86.F2.Prove.F9.PinsC.internExprT_hit hwf hdl)
      (ConLecheX86.F2.Prove.F9.PinsC.internExprT_hit hwf hdr) h1 h2 hr')
  rw [this, List.append_assoc, List.singleton_append]

theorem subInv_stop {N : Name} {c v : Handle} {s0 s : C.CS} {n : Nat} {ps : List (Handle × Handle)}
    (h : SubInv C N c v s0 n ps s) (hn : (natOpEquations 0 N).length ≤ n) :
    natEqsHF2 C N c v s0 = .ok (ps, s) := by
  have := h ([], s) (by
    rw [List.drop_eq_nil_of_le hn]
    rfl)
  rw [this, List.append_nil]

end ConLecheX86.F2.Prove.F9.PinsC.NatOpCertify
