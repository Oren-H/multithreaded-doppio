import ConLecheX86.F2.Prove.F11.Nest.ContNewDefs
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.Nest.ContNew
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.ContNew

/-- **Inverting one bind of `AM σ`** (`StateT σ (Except Exit)`): a run of `m >>= f` that answers `.ok` is a run of
`m` that answers `.ok` followed by a run of `f`. -/
theorem except_bind_inv {ε α β : Type} {u : Except ε α} {g : α → Except ε β} {b : β}
    (h : (u >>= g) = .ok b) : ∃ a, u = .ok a ∧ g a = .ok b := by
  cases u with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem am_bind_inv {σ α β : Type} {m : AM σ α} {f : α → AM σ β} {s s' : σ} {b : β}
    (h : (m >>= f) s = .ok (b, s')) : ∃ a s1, m s = .ok (a, s1) ∧ f a s1 = .ok (b, s') := by
  have h' : (m s >>= fun p => f p.1 p.2) = .ok (b, s') := h
  obtain ⟨a, ha, h2⟩ := except_bind_inv h'
  exact ⟨a.1, a.2, ha, h2⟩

variable {σ : Type} [IndCtx σ]

/-- **The answer of `nestContNew`**: the kind is `.nested (kb != 0)` and the state it returns carries the active
list it was given. -/
theorem nestContNew_shape {mode : ConLeche.CheckMode} {fe : EnvV} {ctx : NestCtx} {fuel : Nat}
    {prog : List NestHole} {kb : Nat} {n us : Handle} {ds : List Handle} {nPc : Nat} {cty : Handle}
    {ns : NestState} {s s' : σ} {v : NestFieldKind × NestState}
    (h : (@nestContNewF2 σ _ mode fe ctx fuel prog kb n us ds nPc cty ns) s = .ok (v, s')) :
    v.1 = .nested (kb != 0) ∧ v.2.active = ns.active := by
  rw [nestContNewF2] at h
  obtain ⟨wp, s1, -, h⟩ := am_bind_inv h
  obtain ⟨mates, s2, -, h⟩ := am_bind_inv h
  obtain ⟨grp, s3, -, h⟩ := am_bind_inv h
  obtain ⟨ns2, s4, -, h⟩ := am_bind_inv h
  obtain ⟨closed, s5, -, h⟩ := am_bind_inv h
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨hv, -⟩ := h
  rw [← hv]
  exact ⟨rfl, rfl⟩

/-- The answer code the machine builds: `4` with bit 8 set when `kb ≠ 0`. -/
theorem nkCode_nested (b : Bool) : nkCode (.nested b) = 4 + (if b then 256 else 0) := rfl

end ConLecheX86.F2.Prove.F11.Nest.ContNew
