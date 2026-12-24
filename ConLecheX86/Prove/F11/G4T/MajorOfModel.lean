import ConLecheX86.Prove.F11.G4T.MSpec
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.F5.Spine

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4T.IbTargetMajorOf

open ConLecheX86.Prove.F11

/-! ## The H slot of `Quot` -/

/-- The handle in slot `j` of the H area. -/
abbrev hslotN (hs : List (BitVec 32)) (j : Nat) : Nat := (hs.getD j 0#32).toNat

section Tier

variable (T : TierI)

end Tier

end ConLecheX86.Prove.F11.G4T.IbTargetMajorOf

namespace ConLecheX86.Prove.F11.G4T.IbTargetMajorOf

open ConLecheX86.Prove.F11

section Runs

variable (T : TierI)

/-- The member arm's record. -/
def memberM (a : Args) (I us : Handle) (t : Nat) (ms : MemberShape) : TargetMajor :=
  { ind := I, lvls := us, ds := a.fvs.take a.p.nP, nPc := a.p.nP, nIdx := ms.nIdx, ctors := ms.ctors,
    member := some t, nfs := [], pfvs := a.pfvs }

end Runs

section Spine

variable (T : TierI)

open ConLecheX86.Prove.F5.Spine (appFnS_app appFnS_other appArgsAccS_app appArgsAccS_other numArgsS_app
  numArgsS_other app_kids node_of_viewE)

/-- An app node's function lies at least two words below it (the entries are apart, each takes two words). -/
theorem app_fn_gap {st : Store} (hwf : st.WF) {h f a : Handle} (hv : st.viewE? h = some (.app f a)) : f + 2 ≤ h := by
  obtain ⟨hf, -, hfv, -⟩ := app_kids hwf hv
  obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp hfv
  obtain ⟨e1, he1, hw1⟩ := ConLecheX86.Prove.Store.node?_eq_some (node_of_viewE hv')
  obtain ⟨e2, he2, -⟩ := ConLecheX86.Prove.Store.node?_eq_some (node_of_viewE hv)
  have := hwf.apart f e1 h e2 he1 he2 hf
  have := ConLecheX86.Prove.Store.two_le_words e1.node
  simp only [Handle] at *
  omega

/-- `spine_len`'s count is the length of `spine_fill`'s list. -/
theorem numArgsS_len {st : Store} : ∀ (N : Nat) {h : Handle} {n k : Nat} {acc r : List Handle}, h < N →
    Red.numArgsS st h n = some k → Red.appArgsAccS st h acc = some r → k + acc.length = n + r.length
  | 0, _, _, _, _, _, hh, _, _ => absurd hh (Nat.not_lt_zero _)
  | N + 1, h, n, k, acc, r, hh, hk, hr => by
    cases hv : st.viewE? h with
    | none => rw [Red.numArgsS, hv] at hk; cases hk
    | some v =>
      by_cases hap : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hap
        by_cases hf : f < h
        · rw [numArgsS_app hv hf] at hk
          rw [appArgsAccS_app hv hf] at hr
          have := numArgsS_len N (Nat.lt_of_lt_of_le hf (Nat.le_of_lt_succ hh)) hk hr
          simp only [List.length_cons] at this
          omega
        · rw [Red.numArgsS, hv] at hk; simp [hf] at hk
      · have hna : ∀ f a, v ≠ .app f a := fun f a e => hap ⟨f, a, e⟩
        rw [numArgsS_other hv hna] at hk
        rw [appArgsAccS_other hv hna] at hr
        cases hk; cases hr; rfl

end Spine

end ConLecheX86.Prove.F11.G4T.IbTargetMajorOf
