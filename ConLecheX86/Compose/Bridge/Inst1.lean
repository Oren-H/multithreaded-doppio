import ConLecheX86.Prove.F11.Tier
import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F11.G0.Contracts2
import ConLecheX86.Prove.F11.DreadCallees
import ConLecheX86.Prove.F7.KFacts
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Compose.Bridge

/-- A store function's run, from the store function's answer. -/
theorem runStoreW_of {σ : Type} [IndCtx σ] {α : Type} {f : Store → Option (α × Store)} {s : σ} {a : α}
    {st' : Store} (hf : f (IndCtx.store s) = some (a, st')) :
    (runStoreW f : AM σ α) s = .ok (a, IndCtx.setStore s st') := by
  simp [runStoreW, getStore, setStore, hf, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, modify,
    modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, Pure.pure, StateT.pure, Except.pure, Except.bind]

/-- A store function's answer, from its run. -/
theorem runStoreW_inv {σ : Type} [IndCtx σ] {α : Type} {f : Store → Option (α × Store)} {s s' : σ} {a : α}
    (hrun : (runStoreW f : AM σ α) s = .ok (a, s')) :
    ∃ st', f (IndCtx.store s) = some (a, st') ∧ s' = IndCtx.setStore s st' := by
  cases hf : f (IndCtx.store s) with
  | none =>
    simp [runStoreW, getStore, hf, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, StateT.pure,
      Except.bind, fail, Except.pure, Pure.pure] at hrun
    cases hrun
  | some p =>
    obtain ⟨a', st'⟩ := p
    simp [runStoreW, getStore, setStore, hf, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, modify,
      modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, Pure.pure, StateT.pure, Except.pure, Except.bind] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨st', rfl, rfl⟩

variable [XHost]

end ConLecheX86.Compose.Bridge
