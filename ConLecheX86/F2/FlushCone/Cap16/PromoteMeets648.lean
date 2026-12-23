import ConLecheX86.F2.FlushCone.Cap16.PromoteMeetsWholeInd
import ConLecheX86.F2.FlushCone.Cap16.TopRecRegion
import ConLecheX86.F2.FlushCone.Cap16.PartCode648Tie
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

theorem capPromote_whole_648 (V : Tables2) (Ls : Nat → LoopCuts V) {k kg kk k1 k2 k3 : Nat}
    (hk : XInfixAt Code.code_cap_promote k)
    (hkg : XInfixAt Code.code_cap_promote_go kg) (hkk : XInfixAt Code.code_cap_promote_kid kk)
    (h1 : XInfixAt Code.code_cap_promote_list k1) (h2 : XInfixAt Code.code_cap_promote_proj k2)
    (h3 : XInfixAt Code.code_cap_promote_rules k3)
    {kf kfi : Nat} (hkf : XInfixAt Code.code_cap_promote_field kf) (hkfi : XInfixAt Code.code_cap_promote_fire kfi)
    (hP : PayloadLaw V) (hmk : Makers V) (hrows : Rows V Ls)
    (hVA : ConLecheX86.F2.Prove.Cap16.Top.Units.AboveLaw V) :
    Callees V ∧ FromGen V :=
  capPromote_whole_ind V Ls hk (Code648Tie.go_table ▸ hkg) (Code648Tie.kid_code ▸ hkk)
    h1 h2 h3 hP hmk hrows (walkers_built V hkf h1 hkfi h3 h2) (rec_regionC V) hVA

end ConLecheX86.F2.Prove.Cap16.Top.Meets110
