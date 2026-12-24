import ConLecheX86.Prove.F11.BelowKeep.NestLiveC
import ConLecheX86.Prove.F11.BelowKeep.PosWalk
import ConLecheX86.Prove.F11.NestN.NctxForms

open Kraken.X64

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.BelowKeep.NestLiveC

open ConLecheX86.Prove.F11.BelowKeep
open ConLecheX86.Prove.F11.BelowKeep.NestAnch
open ConLecheX86.Prove.F11.BelowKeep.TierLaw (KeepsExtTop EnvDecOK)
open ConLecheX86.Prove.F11.BelowKeep.DKA
open scoped ConLecheX86.Prove.F11.BelowKeep.DKA
open scoped ConLecheX86.Prove.F11.BelowKeep.Shared
open scoped ConLecheX86.Prove.F11.BelowKeep.Replace
open scoped ConLecheX86.Prove.F11.BelowKeep.NestWalk
open scoped ConLecheX86.Prove.F11.BelowKeep.PosWalk
open scoped ConLecheX86.Prove.F11.BelowKeep.NestAnch

variable (T : TierI)

section Pos

variable (hRF : ∀ (ctx : NestCtx) (prog : List NestHole) (n : Nat) (e : Handle) (σ : RState) (r : Handle)
    (σ' : RState), (@replaceFVars RState T.I (.holeImg ctx prog n) e) σ = .ok (r, σ') → StOK σ.store →
    LiveE σ'.store r)

variable (hGC : ∀ (fe : EnvV) (nPc : Nat) (cs : List Handle) (out : List (CValH × Nat)) (σ : RState)
    (r : List (CValH × Nat)) (σ' : RState), (@nestGroupCtors RState T.I fe nPc cs out) σ = .ok (r, σ') →
    StOK σ.store → OvlDec σ.store fe → EnvDec σ.store fe → (∀ c ∈ out, Leaf.LiveNm σ.store c.1.name) →
    ∀ c ∈ r, Leaf.LiveNm σ'.store c.1.name)

variable (hT : KeepsExtTop T)

variable (hE : EnvDecOK T)

end Pos

end ConLecheX86.Prove.F11.BelowKeep.NestLiveC
