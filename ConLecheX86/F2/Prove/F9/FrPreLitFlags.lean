import ConLecheX86.Prove.F9.FrPreLitFlags
import ConLecheX86.F2.Prove.F1.PgView
import ConLecheX86.F2.Model.Layout
import ConLecheX86.F2.Prove.F10.BiInit.Defs

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Builtin ConLecheX86.Prove.Store
open ConLecheX86.Prove.F1.PgView (LOK)
open ConLecheX86.Prove.F1.Decl (DeclImg)
open ConLecheX86.Prove.F9.FrPreLCells (wiOf)
open ConLecheX86.Prove.F9.FrPreLitFlags (FK FK.trans put_ok bind_ok litResOK_zero)

namespace ConLecheX86.F2.Prove.F9.FrPreLitFlags

/-- The maker of a variable keeps the two literal flags. -/
theorem fvar_litFlags {st st' : Store} {i : Nat} {t h : Handle} (hp : st.mkFVar2 i t = some (h, st')) : FK st st' := by
  unfold Store.mkFVar2 at hp
  split at hp
  · exact ConLecheX86.F2.Prove.F1.PgView.intern2_litFlags hp
  · cases hp

theorem stepH_litFlags {strs : List UInt8} {r r' : BiSt} {s : BiStep} (h : stepHMkF2 strs r s = some r') :
    FK r.st r'.st := by
  unfold stepHMkF2 at h
  split at h
  · cases h
  · try simp only at h
    split at h <;> first
      | (cases h <;> exact ⟨rfl, rfl⟩)
      | exact put_ok (fun ⟨_, _⟩ => rfl)
          (fun _ _ hp => ConLecheX86.F2.Prove.F1.PgView.intern2_litFlags hp) h
      | exact put_ok (fun ⟨_, _⟩ => rfl)
          (fun _ _ hp => ConLecheX86.F2.Prove.F1.PgView.intern_litFlags hp) h
      | (refine bind_ok h fun _ h => ?_
         first
           | exact put_ok (fun ⟨_, _⟩ => rfl)
               (fun _ _ hp => ConLecheX86.F2.Prove.F1.PgView.intern2_litFlags hp) h
           | exact put_ok (fun ⟨_, _⟩ => rfl)
               (fun _ _ hp => ConLecheX86.F2.Prove.F1.PgView.intern_litFlags hp) h
           | exact put_ok (fun ⟨_, _⟩ => rfl) (fun _ _ hp => fvar_litFlags hp) h)
      | (refine bind_ok h fun _ h => ?_
         refine bind_ok h fun _ h => ?_
         first
           | exact put_ok (fun ⟨_, _⟩ => rfl)
               (fun _ _ hp => ConLecheX86.F2.Prove.F1.PgView.intern2_litFlags hp) h
           | exact put_ok (fun ⟨_, _⟩ => rfl)
               (fun _ _ hp => ConLecheX86.F2.Prove.F1.PgView.intern_litFlags hp) h)
      | (refine bind_ok h fun _ h => ?_
         try simp only at h
         first
           | (cases h <;> exact ⟨rfl, rfl⟩)
           | (split at h <;> (cases h <;> exact ⟨rfl, rfl⟩)))
      | (split at h <;>
         (refine bind_ok h fun _ h => ?_
          first
            | exact put_ok (fun ⟨_, _⟩ => rfl)
                (fun _ _ hp => ConLecheX86.F2.Prove.F1.PgView.intern2_litFlags hp) h
            | exact put_ok (fun ⟨_, _⟩ => rfl)
                (fun _ _ hp => ConLecheX86.F2.Prove.F1.PgView.intern_litFlags hp) h))

theorem runSteps_litFlags {strs : List UInt8} :
    ∀ {ws : List Nat} {r r' : BiSt}, runStepsF2 strs ws r = some r' → FK r.st r'.st
  | [], r, r', h => by
    have h' : some r = some r' := h
    cases h'
    exact ⟨rfl, rfl⟩
  | w :: ws, r, r', h => by
    have h' : (stepHMkF2 strs r (decStep w)).bind (fun x => runStepsF2 strs ws x) = some r' := h
    cases hs : stepHMkF2 strs r (decStep w) with
    | none => rw [hs] at h'; exact absurd h' (by simp)
    | some r1 =>
      rw [hs] at h'
      exact (stepH_litFlags hs).trans (runSteps_litFlags h')

end ConLecheX86.F2.Prove.F9.FrPreLitFlags
