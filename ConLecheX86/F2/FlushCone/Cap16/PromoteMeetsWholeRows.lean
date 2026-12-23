import ConLecheX86.F2.FlushCone.Cap16.PromoteMeetsWholeTwo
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

/-- **The whole of `cap_promote`, every green row put in**: the seven callees and `cap_promote`'s Meets.
Premises: the texts' placements, the payload law, the makers, and the open rows go-leaf2, `ind`, `recr`,
`Rows`, `Walkers`. -/
theorem capPromote_whole_rows (V : Tables2) (Ls : Nat → LoopCuts V) {k kg kk k1 k2 k3 : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote k)
    (hkg : XInfixAt GoTable.code kg) (hkk : XInfixAt Kid.code kk)
    (h1 : XInfixAt Code.code_cap_promote_list k1) (h2 : XInfixAt Code.code_cap_promote_proj k2)
    (h3 : XInfixAt Code.code_cap_promote_rules k3)
    (hP : PayloadLaw V) (hmk : Makers V) (hleaf2 : Leaf2 V Ls) (hrows : Rows V Ls) (hwalk : Walkers V)
    (hind : RegionC V .ind) (hrec : RegionC V .recr) (hVA : Units.AboveLaw V) :
    Callees V ∧ FromGen V :=
  capPromote_whole_two V Ls hk hkg hkk h1 h2 h3 hP hmk hleaf2 hrows hwalk
    (Entry.entry_region V hP hk (fun x => Entry238.entry_inv_region x))
    (crec_regionC V) hind hrec
    (fun _ _ _ _ hk' => TopNext.next_region hk') (Done115.done_region hVA hk)

end ConLecheX86.F2.Prove.Cap16.Top.Meets110
