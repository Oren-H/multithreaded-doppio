import ConLecheX86.Prove.F11.G4T.MajorOfModel
import ConLecheX86.Prove.F11.G4T.FSpec
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.M4b.Proof.Facts.ExprOps
import ConLecheX86.M3b.ProjGuardLink

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4T.IbTargetMajorOf.Out

open ConLecheX86.Prove.F11

/-! ## The loops in the model's `allM` / `anyM` -/

section Loops

variable {σ : Type}

end Loops

/-! ## The closed test -/

section Closed

variable {σ : Type} [IndCtx σ]

end Closed

/-! ### No loose bvar in the window `[d, d + w)`, every index below `w`: the bound is `d` -/

variable (T : TierI)

/-! ## Store facts the calls ask -/

theorem viewLs_of_decodeLs_isSome {st : Store} {h : Handle} (hd : (st.decodeLs h).isSome) :
    ∃ vs, st.viewLs? h = some vs := by
  cases hn : st.viewLs? h with
  | some vs => exact ⟨vs, rfl⟩
  | none => unfold Store.decodeLs at hd; rw [hn] at hd; simp at hd

end ConLecheX86.Prove.F11.G4T.IbTargetMajorOf.Out
