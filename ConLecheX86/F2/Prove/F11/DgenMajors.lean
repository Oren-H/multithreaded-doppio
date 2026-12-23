import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DgenMajors

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Link.Ind.Facts

namespace ConLecheX86.F2.Prove.F11.Dgen
open_if_ns ConLecheX86.Prove.F11.Dgen

variable {σ : Type} [IndCtx σ]

/-- **`classReadSlots` reads at most `n` binders**: each step takes one and recurses with `n - 1`. -/
theorem classReadSlots_len (p : BlockShape) (fe : EnvV) (np : Nat) :
    ∀ (n : Nat) (motPos : List Nat) (d : Nat) (e : Handle) {sl : List ClassSlot} {s s' : σ},
      (classReadSlotsF2 (σ := σ) p fe np n motPos d e) s = .ok (some sl, s') → sl.length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro motPos d e sl s s' hrun
    simp only [classReadSlotsF2] at hrun
    obtain ⟨he, -⟩ := ExprOpsAux.pure_ok hrun
    simp only [Option.some.injEq] at he
    simp [← he]
  | succ n ih =>
    intro motPos d e sl s s' hrun
    simp only [classReadSlotsF2] at hrun
    obtain ⟨tg, s1, h0, h1⟩ := ExprOpsAux.bind_ok hrun
    by_cases ht : (tg == ETag.forallE) = true
    · rw [if_pos ht] at h1
      obtain ⟨ov, s2, h2, h3⟩ := ExprOpsAux.bind_ok h1
      cases ov with
      | none => exact absurd h3 (fun hc => ExprOpsAux.fail_ok hc)
      | some db =>
        obtain ⟨dom, body⟩ := db
        dsimp only at h3
        obtain ⟨os, s3, h4, h5⟩ := ExprOpsAux.bind_ok h3
        cases os with
        | none =>
          obtain ⟨he, -⟩ := ExprOpsAux.pure_ok h5
          exact absurd he.symm (by simp)
        | some slot =>
          dsimp only at h5
          obtain ⟨fv, s4, -, h6⟩ := ExprOpsAux.bind_ok h5
          obtain ⟨b2, s5, -, h7⟩ := ExprOpsAux.bind_ok h6
          obtain ⟨orest, s6, h8, h9⟩ := ExprOpsAux.bind_ok h7
          cases orest with
          | none =>
            obtain ⟨he, -⟩ := ExprOpsAux.pure_ok h9
            exact absurd he.symm (by simp)
          | some rest =>
            dsimp only at h9
            obtain ⟨he, -⟩ := ExprOpsAux.pure_ok h9
            simp only [Option.some.injEq] at he
            have hr := ih _ _ _ h8
            subst he
            simp only [List.length_cons]
            omega
    · rw [if_neg ht] at h1
      obtain ⟨he, -⟩ := ExprOpsAux.pure_ok h1
      exact absurd he.symm (by simp)

/-- **`genIn_size`'s first room bound without a denotation**: `classRead` starts the slot walk at
`rc0.rP - nP`, so `nP + |rd.slots|` is bounded by the two record fields, and a caller that holds them as
32-bit words has the bound.  (`classRead`'s own run; no `dShape`, no `IFEnvOKS`, no `mapM dRec`.) -/
theorem classRead_slots_le {p : BlockShape} {fe : EnvV} {nP : Nat} {rc0 : RecShape} {recs : List RecShape}
    {rd : ClassRead} {s s' : σ} (hrecs : recs = rc0 :: recs.tail)
    (hrun : (classReadF2 (σ := σ) p fe nP recs) s = .ok (some rd, s')) :
    nP + rd.slots.length ≤ nP + (rc0.rP - nP) := by
  rw [hrecs] at hrun
  simp only [classReadF2] at hrun
  obtain ⟨oo, s1, h0, h1⟩ := ExprOpsAux.bind_ok hrun
  cases oo with
  | none => exact absurd (ExprOpsAux.pure_ok h1).1.symm (by simp)
  | some q =>
    obtain ⟨fvs, body⟩ := q
    dsimp only at h1
    obtain ⟨os, s2, h2, h3⟩ := ExprOpsAux.bind_ok h1
    cases os with
    | none => exact absurd (ExprOpsAux.pure_ok h3).1.symm (by simp)
    | some slots =>
      dsimp only at h3
      obtain ⟨oc, s3, -, h5⟩ := ExprOpsAux.bind_ok h3
      cases oc with
      | none => exact absurd (ExprOpsAux.pure_ok h5).1.symm (by simp)
      | some recCls =>
        dsimp only at h5
        obtain ⟨he, -⟩ := ExprOpsAux.pure_ok h5
        simp only [Option.some.injEq] at he
        have hs := ConLecheX86.F2.Prove.F11.Dgen.classReadSlots_len p fe nP _ [] nP body h2
        subst he
        dsimp only
        omega

end ConLecheX86.F2.Prove.F11.Dgen
