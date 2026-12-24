import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.M3a.RedBase
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedSimpArgs false

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

variable (T : TierI)

theorem tier_intern (v : Node) : @internF2 RState T.I v = Red.runW (·.intern2 v) := by
  funext s
  simp only [internF2, getStore, setStore, Red.runW, T.store_eq, T.setStore_eq, fail, CheckError.exit]
  cases h : s.store.intern2 v <;> simp [*, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw, StateT.lift, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, set, StateT.set, Except.bind, ExceptT.lift] <;> rfl

/-- The maker alias' intern. -/
theorem tier_internMk (v : Node) : @internMkF2 RState T.I v = Red.runW (·.internC2 v) := by
  funext s
  simp only [internMkF2, getStore, setStore, Red.runW, T.store_eq, T.setStore_eq, fail, CheckError.exit]
  cases h : s.store.internC2 v <;> simp [*, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw, StateT.lift, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, set, StateT.set, Except.bind, ExceptT.lift] <;> rfl

/-- The block's maker of a variable at the tier: M1's `mkFVar`, with its door. -/
theorem tier_mkFVar (i : Nat) (ty : Handle) : @internFVarEF2 RState T.I i ty = Red.runW (·.mkFVar2 i ty) := by
  funext s
  simp only [internFVarEF2, getStore, setStore, Red.runW, T.store_eq, T.setStore_eq, fail, CheckError.exit]
  cases h : s.store.mkFVar2 i ty <;> simp [*, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw, StateT.lift, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, set, StateT.set, Except.bind, ExceptT.lift] <;> rfl

theorem tier_internE (v : NodeE) : @internEF2 RState T.I v = Red.mkEF2 v := by
  unfold internEF2 Red.mkEF2
  rw [tier_intern]
  rfl

end ConLecheX86.F2.Prove.F11
