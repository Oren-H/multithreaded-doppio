import ConLecheX86.F2.FlushCone.Cap16.PromoteMeetsWholeInd
import ConLecheX86.F2.FlushCone.Cap16.TopRecRegion
import ConLecheX86.F2.FlushCone.Cap16.PromoteMeetsWalkers
import ConLecheX86.FlushCone.Cap16.TopRecRegion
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

theorem rec_regionC (V : Tables2) : RegionC V .recr :=
  fun hC hC0 hP _ hk => ConLecheX86.F2.Prove.Cap16.RecRegion118.rec_region hC hC0 hP hk

theorem fromGen_648 (V : Tables2) {k k1 k2 k3 : Nat}
    (hk : XInfixAt Code.code_cap_promote k)
    (h1 : XInfixAt Code.code_cap_promote_list k1) (h2 : XInfixAt Code.code_cap_promote_proj k2)
    (h3 : XInfixAt Code.code_cap_promote_rules k3)
    {kf kfi : Nat} (hkf : XInfixAt Code.code_cap_promote_field kf) (hkfi : XInfixAt Code.code_cap_promote_fire kfi)
    (hP : PayloadLaw V) (hVA : ConLecheX86.F2.Prove.Cap16.Top.Units.AboveLaw V) : FromGen V :=
  fromGen_ind V hk h1 h2 h3 hP (walkers_built V hkf h1 hkfi h3 h2) (rec_regionC V) hVA

end ConLecheX86.F2.Prove.Cap16.Top.Meets110
