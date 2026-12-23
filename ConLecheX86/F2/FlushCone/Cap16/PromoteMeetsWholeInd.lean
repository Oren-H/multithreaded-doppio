import ConLecheX86.F2.FlushCone.Cap16.PromoteMeetsWholeLeaf2
import ConLecheX86.F2.FlushCone.Cap16.TopIndSite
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

theorem ind_regionC (V : Tables2) : RegionC V .ind :=
  fun hC hC0 hP _ hk => ConLecheX86.F2.Prove.Cap16.TopInd.ind_region_site hC hC0 hP hk

/-- **The whole of `cap_promote` with every callee arm and every top region but `recr` in.** Premises: the
texts' placements, the payload law, the makers, the open rows `Rows`, `Walkers`, and the top's `recr`. -/
theorem capPromote_whole_ind (V : Tables2) (Ls : Nat → LoopCuts V) {k kg kk k1 k2 k3 : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote k)
    (hkg : XInfixAt GoTable.code kg) (hkk : XInfixAt Kid.code kk)
    (h1 : XInfixAt Code.code_cap_promote_list k1) (h2 : XInfixAt Code.code_cap_promote_proj k2)
    (h3 : XInfixAt Code.code_cap_promote_rules k3)
    (hP : PayloadLaw V) (hmk : Makers V) (hrows : Rows V Ls) (hwalk : Walkers V)
    (hrec : RegionC V .recr) (hVA : ConLecheX86.F2.Prove.Cap16.Top.Units.AboveLaw V) :
    Callees V ∧ FromGen V :=
  capPromote_whole_leaf2 V Ls hk hkg hkk h1 h2 h3 hP hmk hrows hwalk (ind_regionC V) hrec hVA

end ConLecheX86.F2.Prove.Cap16.Top.Meets110
