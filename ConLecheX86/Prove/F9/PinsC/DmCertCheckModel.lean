import ConLecheX86.Prove.F9.PinsC.PinsV
import ConLecheX86.Prove.F9.PinsC.CrGlue
import ConLecheX86.Prove.F9.PinsC.BiSlots
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.Prove.Store.Whole

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Model.Arms ConLecheX86.Prove.F9.Arms

namespace ConLecheX86.Prove.F9.PinsC.DmCertCheck

/-! ## The hypotheses -/

/-! ## The guard: `dmCertGuardM` is `divModCertGuardH` -/

section Guard

variable {T : Tables} {env : Env}

end Guard

/-! ## `certAppliedH` on the machine's chain of store steps -/

section Applied

variable {C : CoreI}

end Applied

/-! ## The whole model -/

section Whole

variable [XHost] (A : ArmsI)

end Whole

end ConLecheX86.Prove.F9.PinsC.DmCertCheck
