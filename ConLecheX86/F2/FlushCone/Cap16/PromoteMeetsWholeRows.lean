import ConLecheX86.F2.FlushCone.Cap16.PromoteMeets
import ConLecheX86.F2.FlushCone.Cap16.PromoteEntryInv
import ConLecheX86.F2.FlushCone.Cap16.PromoteTopNext
import ConLecheX86.F2.FlushCone.Cap16.PromoteTopDone
import ConLecheX86.F2.FlushCone.Cap16.PartTopCrec
import ConLecheX86.FlushCone.Cap16.PartTopCrec
import ConLecheX86.FlushCone.Cap16.PromoteTopDone
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Cap16.Top.Meets110
open_if_ns ConLecheX86.Prove.Cap16.Top.Meets110

open ConLecheX86.F2.Prove.Cap16 ConLecheX86.F2.Prove.Cap16.Top
open ConLecheX86.F2.Prove.Cap16.GoTable (LoopCuts)
open ConLecheX86.F2.Prove.Cap16.Top (FromGen)

variable [XHost]

theorem crec_regionC (V : Tables2) : RegionC V .crec :=
  fun hC hC0 hP _ hk => ConLecheX86.F2.Prove.Cap16.TopCrec.crec_region hC hC0 hP hk

theorem fromGen_rows (V : Tables2) {k k1 k2 k3 : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote k)
    (h1 : XInfixAt Code.code_cap_promote_list k1) (h2 : XInfixAt Code.code_cap_promote_proj k2)
    (h3 : XInfixAt Code.code_cap_promote_rules k3) (hP : PayloadLaw V) (hwalk : Walkers V)
    (hind : RegionC V .ind) (hrec : RegionC V .recr) (hVA : Units.AboveLaw V) : FromGen V :=
  fromGen_callees V hk h1 h2 h3 hP hwalk
    (Entry.entry_region V hP hk (fun x sc => Entry238.entry_inv_region x sc))
    (crec_regionC V) hind hrec
    (fun _ _ _ _ hk' => TopNext.next_region hk') (Done115.done_region hVA hk)

end ConLecheX86.F2.Prove.Cap16.Top.Meets110
