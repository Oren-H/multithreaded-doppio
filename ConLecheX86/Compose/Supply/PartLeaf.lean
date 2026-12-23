import ConLecheX86.Compose.Supply.PartFields
import ConLecheX86.Compose.HostOf
import ConLecheX86.Prove.F7.EtaCert
import ConLecheX86.Prove.F7.FormerSortLoop

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7

namespace ConLecheX86.Compose.Supply

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer
open ConLecheX86.Compose (HostOf)

theorem cNeed_le : cNeed ≤ 65536 := by simp only [cNeed]; omega

section
variable {code ro : Program} {V : Views}

end

end ConLecheX86.Compose.Supply
