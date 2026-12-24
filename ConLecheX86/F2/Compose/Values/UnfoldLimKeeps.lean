import ConLecheX86.F2.Compose.Values.KeepsU5
import ConLecheX86.F2.Models.Head.DefeqW

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.KnotKeepM3c
open ConLecheX86.Prove.F11.KnotKeepInfer
open ConLecheX86.Prove.F11.KnotKeepM3a
open ConLecheX86.Prove.F11.KnotKeepM3aShared
open ConLecheX86.Prove.F11.KnotKeepPropPW
open ConLecheX86.Prove.F11.KnotKeepIota
open ConLecheX86.Prove.F11.KnotKeepWhnfCore
open ConLecheX86.Prove.F11.KnotKeepDefeq

namespace ConLecheX86.F2.Compose.Values.KeepsU5

open ConLecheX86.Link.Head

/-! ## The unfolding with a limit -/

theorem kDeclKeep_linkC (fe : EnvV) (n : H) : KDeclKeep (linkC fe n) := by
  unfold linkC; exact kDeclKeep_of_stateSame (kStateSame_get_pure _)

section Unfold

variable {K : KnotH} (hK : KnotKeeps K) (C : EnvV → Bool → KnotH → WmFns) (fe : EnvV) (eager : Bool)
  (hW : ∀ d lim t L args i, KDeclKeep (wmCoreH (wmPc C fe eager K d lim) t L args i))
include hK hW

end Unfold

/-! ## The projection loop's step -/

/-! ## The comparison's body -/

end ConLecheX86.F2.Compose.Values.KeepsU5
