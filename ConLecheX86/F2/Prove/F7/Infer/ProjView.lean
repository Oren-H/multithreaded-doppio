import ConLecheX86.F2.Prove.F7.Infer.GuardSig
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.Infer.ProjView

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Infer.Body.ProjView
open_if_ns ConLecheX86.Prove.F7.Infer.Body.ProjView
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

/-- A table the view finds has `numFields` bodies. -/
theorem findTable_size {st : Store} {fe : EnvV} {img : StoreImg2} {e : EnvImg} (hrep : EnvRep st fe img e)
    {T : Handle} {tb : ProjTableH} (hf : fe.findTableV st T = some tb) : tb.bodies.size = tb.numFields := by
  delta EnvV.findTableV at hf
  split at hf
  · have hm := List.mem_of_find?_eq_some hf
    rw [List.mem_reverse, hrep.tables, List.mem_filterMap] at hm
    obtain ⟨k, -, hk⟩ := hm
    exact ConLecheX86.Prove.F7.Infer.Body.ProjView.tableOfK_size hk
  · cases hf

/-- `r_proj`'s `hTy`, from the knot's representation. -/
theorem hTy_of_krep [XHost] (W : KView) :
    ∀ fe (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) σ, KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ → ConLecheX86.F2.Prove.F7.Infer.GuardSig.GuardTypes fe σ.store := by
  intro fe x σ h
  have hE : EnvOKW fe σ.store x.img x.env := h.2.2.1
  show ∀ n c, fe.findV σ.store n = some c → LiveE σ.store c.cv.type
  intro n c hf
  exact hE.types.live hf

/-- `r_proj`'s `hPT`, from the knot's representation. -/
theorem hPT_of_krep [XHost] (W : KView) :
    ∀ fe (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) σ, KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) fe x σ → ∀ T tb, fe.findTableV σ.store T = some tb →
      (∃ v, σ.store.node? tb.ctor = some (.n v)) ∧ ∀ j < tb.numFields, LiveE σ.store (tb.bodies.getD j 0) := by
  intro fe x σ h T tb hf
  have hE : EnvOKW fe σ.store x.img x.env := h.2.2.1
  refine ⟨hE.tctors.find hf, fun j hj => hE.tbodies.live hf ?_⟩
  rw [findTable_size hE.rep hf]
  exact hj

end ConLecheX86.F2.Prove.F7.Infer.Body.ProjView
