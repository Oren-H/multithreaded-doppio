import ConLecheX86.F2.Prove.F11.G4.Part144.MtCuts
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P6Model
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.WhnfModel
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
import ConLecheX86.Prove.F11.G4.Part144.MtRLoopB

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.Part144.LoopB
open_if_ns ConLecheX86.Prove.F11.G4.Part144.LoopB
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.Part144

open ConLecheX86.Prove.F11.G4.P6
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P6
open_if_ns ConLecheX86.Prove.F11.G4.Part144.Mt ConLecheX86.Prove.F11.G4.Part144.MinorTy
open_if_ns ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy

section Model

variable {σ : Type} [IndCtx σ]

/-- **The model applies arguments by a left fold**: `mkAppN f (cs ++ [c])` is `mkAppN f cs` followed by ONE
`internE (.app · c)`. This is what makes call 4 (`mk_app_n(mt, idx, 0, nidx)`) and call 5
(`st_mk_app(·, fx)`) together the model's single step `mkAppN mt (idx ++ [fx])`. -/
theorem lb_mkAppN_snoc (c : Handle) : ∀ (cs : List Handle) (f u v : Handle) (s0 s1 s2 : σ),
    (mkAppNF2 f cs).run s0 = .ok (u, s1) → (internEF2 (.app u c)).run s1 = .ok (v, s2) →
    (mkAppNF2 f (cs ++ [c])).run s0 = .ok (v, s2) := by
  intro cs
  induction cs with
  | nil =>
    intro f u v s0 s1 s2 h1 h2
    rw [show (mkAppNF2 f ([] : List Handle)).run s0 = Except.ok (f, s0) from rfl] at h1
    have h3 := Except.ok.inj h1
    rw [Prod.ext_iff] at h3
    obtain ⟨rfl, rfl⟩ := h3
    rw [List.nil_append]
    show ((internEF2 (.app f c) : AM σ Handle) >>= fun g => mkAppNF2 g []).run s0 = _
    rw [StateT.run_bind, h2]
    rfl
  | cons aa as ih =>
    intro f u v s0 s1 s2 h1 h2
    rw [show (mkAppNF2 f (aa :: as)).run s0 =
      ((internEF2 (.app f aa) : AM σ Handle) >>= fun g => mkAppNF2 g as).run s0 from rfl,
      StateT.run_bind] at h1
    rw [List.cons_append]
    show ((internEF2 (.app f aa) : AM σ Handle) >>= fun g => mkAppNF2 g (as ++ [c])).run s0 = _
    rw [StateT.run_bind]
    cases hb : (internEF2 (.app f aa) : AM σ Handle).run s0 with
    | error e =>
      rw [hb, ConLecheX86.Prove.F11.G4.Part144.LoopB.lb_bind_error] at h1
      exact absurd h1 (by simp)
    | ok p =>
      rw [hb] at h1
      exact ih p.1 u v p.2 s1 s2 h1 h2

end Model

variable [XHost] (T : TierI)

end ConLecheX86.F2.Prove.F11.G4.Part144.LoopB
