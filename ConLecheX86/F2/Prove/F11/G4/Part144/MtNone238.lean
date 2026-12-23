import ConLecheX86.F2.Prove.F11.G4.Part144.MtModel
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P6Model
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.Part144.MtModel

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.G4.Part144.Mt
open_if_ns ConLecheX86.Prove.F11.G4.Part144.Mt
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.Part144

variable {σ : Type} [IndCtx σ]

/-- **A list read of the model is pure**: `exprGetD xs i` is `match xs[i]? with | some x => pure x | none =>
internE (.bvar 0)`, so in range it neither moves the state nor interns
anything. -/
theorem exprGetD_run {xs : List Handle} {i : Nat} (h : i < xs.length) (s : σ) :
    (exprGetDF2 xs i : AM σ Handle).run s = .ok (xs.getD i 0, s) := by
  have he : xs[i]? = some (xs.getD i 0) := by
    rw [List.getElem?_eq_getElem h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    rfl
  show (match xs[i]? with
        | some x => (pure x : AM σ Handle)
        | none => internEF2 (.bvar 0)).run s = _
  rw [he]
  rfl

theorem minorTy_none_of {g : ClassGen} {c : Nat} {x : ClassCtor} {d : Nat}
    {sA s1 s2 s0 sn : σ} {ci : TargetMajor} {res : Handle} {fvs ws : List Handle}
    (h1 : (targetMajorAtF2 g.cls c : AM σ _).run sA = .ok (ci, s1))
    (h2 : (openPisAtFvarsFF2 x.nF x.tyD d : AM σ _).run s1 = .ok (some (fvs, res), s2))
    (h3 : (targetPiDomsWithF2 fvs x.tyN : AM σ _).run s2 = .ok (some ws, s0))
    (hl : (ClassGen.minorTy.ihsGoF2 g x d fvs ws 0 (ConLecheX86.Prove.F11.G4.Part144.Mt.recsOf x)).run s0 = .ok (none, sn)) :
    (g.minorTyF2 c x d : AM σ _).run sA = .ok (none, sn) := by
  rw [minorTy_eq, StateT.run_bind, h1]
  show (do let v ← (openPisAtFvarsFF2 x.nF x.tyD d : AM σ _).run s1; _) = _
  rw [h2]
  show (do let v ← (targetPiDomsWithF2 fvs x.tyN : AM σ _).run s2; _) = _
  rw [h3]
  show (do let v ← (ClassGen.minorTy.ihsGoF2 g x d fvs ws 0 (ConLecheX86.Prove.F11.G4.Part144.Mt.recsOf x) : AM σ _).run s0; _) = _
  rw [hl]
  rfl

end ConLecheX86.F2.Prove.F11.G4.Part144.Mt
