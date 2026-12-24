import ConLecheX86.Prove.F11.Drv.CheckBlockShape
import ConLecheX86.Prove.F11.StreamRO
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.Prove.F11.G2.EnvForms
import ConLecheX86.Prove.F9.Words32RO
import X86WP.Heap.LendContract
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.Drv.CheckBlock

open ConLecheX86.Prove.F11.Drv.CheckBlockCode
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F11.G0 (nameNodupC NArgs StackMem)

/-! ## Memory helpers (no host) -/

section MemHelpers

/-! ### `NoRO`, `Lends`, `ROPlain` of the atoms -/

end MemHelpers

syntax "cbdrop " term : tactic
macro_rules
  | `(tactic| cbdrop $h) => `(tactic|
      (have h0 := ConLecheX86.Prove.F7.any_frame $h
       repeat (first
         | with_reducible exact h0
         | replace h0 := ConLecheX86.Prove.F7.any_absorb h0)))

section Wp

variable [XHost]

/-! ## The call of `ib_name_nodup` with its list lent read-only -/

end Wp

/-! ## The name lists the text builds (model side) -/

/-! ## Records of the chunks the loops read -/

/-! ## The knot cells with `S_OVL_N` and the two pins apart -/

section KC

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
  (hI : I = indCtxK K I.checkConstantVal false) (hN : ∀ S B x, SepProp.NoRO (KCells (KView.withEnv W) S B x))

end KC

/-! ## The cut table -/

section Table

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
  (hI : I = indCtxK K I.checkConstantVal false) (hN : ∀ S B x, SepProp.NoRO (KCells (KView.withEnv W) S B x))
  (QV : TablesView) (BK : BlockRel) (FA : FlagsView) (PS : PassShapeB) (nd : Nat)

end Table

end ConLecheX86.Prove.F11.Drv.CheckBlock
