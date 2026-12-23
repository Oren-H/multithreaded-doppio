import ConLecheX86.Prove.Kept.ModelLink
import ConLecheX86.Prove.Kept.CtGet
import ConLecheX86.Prove.Kept.CtPut
import ConLecheX86.M3k.Fresh
import ConLecheX86.Prove.View.Whole

open Kraken.X64

open ConLecheX86.Model X86WP.Heap ConLecheX86.Prove.Store
open ConLecheX86.Prove.Kept
open ConLecheX86.Prove.Kept.Fresh (freshStore FreshWords FreshW)

namespace ConLecheX86.Compose.LinkF8

/-! ## Const nodes -/

/-! ## The halves of word 3 -/

/-! ## The relation -/

/-! ## The model's puts as pure steps -/

/-- `putConstTy`'s step: the write only on a set R bit. -/
def ctPutS (s : RState) (k v : Handle) : RState :=
  if s.store.resBit k then { s with constTy := s.constTy.put k v } else s

/-- `putConstVal`'s step. -/
def cvPutS (s : RState) (k v : Handle) : RState :=
  if s.store.resBit k then { s with constVal := s.constVal.put k v } else s

theorem putConstTy_run (k v : Handle) (s : RState) : putConstTy k v s = .ok ((), ctPutS s k v) := rfl

theorem putConstVal_run (k v : Handle) (s : RState) : putConstVal k v s = .ok ((), cvPutS s k v) := rfl

theorem putConstTyF_run (fe : EnvV) (k v : Handle) (s₀ : RState) :
    putConstTyF fe k v s₀ =
      match s₀.freshFor fe k with
      | some s' => .ok ((), ctPutS s' k v)
      | none => .error .exhausted := by
  show StateT.bind (freshH fe k) (fun _ => putConstTy k v) s₀ = _
  unfold StateT.bind
  rw [ConLecheX86.Link.freshH_run]
  cases s₀.freshFor fe k
  · rfl
  · exact putConstTy_run k v _

theorem putConstValF_run (fe : EnvV) (k v : Handle) (s₀ : RState) :
    putConstValF fe k v s₀ =
      match s₀.freshFor fe k with
      | some s' => .ok ((), cvPutS s' k v)
      | none => .error .exhausted := by
  show StateT.bind (freshH fe k) (fun _ => putConstVal k v) s₀ = _
  unfold StateT.bind
  rw [ConLecheX86.Link.freshH_run]
  cases s₀.freshFor fe k
  · rfl
  · exact putConstVal_run k v _

/-! ## The relation through the writes and the refresh -/

/-! ## The puts: `kr_ctty_put` / `kr_ctval_put` are the model's `putConstTyF` / `putConstValF` -/

/-! ## The exported form: over the whole view's `T89Rel` -/

end ConLecheX86.Compose.LinkF8
