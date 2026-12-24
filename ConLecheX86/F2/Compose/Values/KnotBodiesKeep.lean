import ConLecheX86.F2.Compose.Values.HeadKeepsF2
import ConLecheX86.F2.Compose.Values.HeadKeepFns
import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Prove.Head.RawFKeep
import ConLecheX86.F2.Prove.F7.InstLrLink
import ConLecheX86.F2.Prove.Walk.LrGrow

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Link.Head
open ConLecheX86.Prove.F11.EnvKeepRead ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.F2.Prove.Head (wmF)
open ConLecheX86.F2.Prove.F7.InstLr (lrH lrH_inv)

namespace ConLecheX86.F2.Compose.Values.HeadKeepsF2

/-- **The one walk declares nothing.** -/
theorem kDeclKeep_lrH (fe : EnvV) (L t : Handle) (args : Array Handle) : KDeclKeep (lrH fe L t args) := fun σ σ' r h => by
  obtain ⟨n, us, usL, c, st', -, -, -, -, h5, rfl⟩ := lrH_inv h
  exact ConLecheX86.F2.Prove.Walk.Lr.topF_declFlags h5

/-- The question of the counts' table changes no store. -/
theorem kDeclKeep_askRawM (c : Handle) : KDeclKeep (askRawM c) := fun σ σ' v h => by
  have hs : σ'.store = σ.store := by
    unfold askRawM at h
    rw [runBind (show (get : RM RState) σ = .ok (σ, σ) from rfl)] at h
    dsimp only at h
    split at h
    · split at h <;> (cases h; rfl)
    · cases h; rfl
  show DeclFlags _ _
  rw [hs]

/-- The machine's routines, over a knot that declares nothing. -/
theorem fnsKeep_wmF (fe : EnvV) (e : Bool) {K : KnotH} (hK : KnotKeeps K) : ConLecheX86.F2.Compose.Values.KeepsU5.FnsKeep (wmF fe e K) :=
  ConLecheX86.F2.Compose.Values.KeepsU5.fnsKeep_wmC kDeclKeep_lrH kDeclKeep_askRawM fe e hK

theorem rawKeep_rawF : ConLecheX86.F2.Compose.Values.KeepsU5.RawKeep ConLecheX86.F2.Prove.Head.rawF where
  first := fun fe h => kDeclKeep_of_stateSame (kStateSame_constTyFirst fe h)
  mark := fun h => kDeclKeep_markConstTy h
  lr := fun fe h t acc => kDeclKeep_lrH fe h t acc
  mt := fun fe h dom acc ta => kDeclKeep_of_stateSame (ConLecheX86.F2.Prove.Head.kStateSame_rawMtH fe h dom acc ta)

/-- **The bodies of the checker's knot declare nothing.** -/
theorem bodiesKeep_Km (L2 : Lim2) (fe : EnvV) : BodiesKeep (knotBodiesF2 L2 fe) :=
  bodiesKeep_headBodies L2 wmF fe (fun e _ hK => fnsKeep_wmF fe e hK) (kDeclKeep_lrH fe) rawKeep_rawF

end ConLecheX86.F2.Compose.Values.HeadKeepsF2
