import ConLecheX86.F2.FlushCone.Cap16.PromoteMeetsWhole
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoTwo
import ConLecheX86.FlushCone.Cap16.PromoteGoTwoModel
import ConLecheX86.Prove.F11.WalkArena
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

/-- **go-two in the form `Two V Ls`.** -/
theorem two_built (V : Tables2) (Ls : Nat → LoopCuts V) {k : Nat} (hk : XInfixAt GoTable.code k)
    (hmk : Makers V) : Two V Ls :=
  GoTwoArms.two_built V hk hmk Ls

/-- **The whole with go-two put in.** -/
theorem capPromote_whole_two (V : Tables2) (Ls : Nat → LoopCuts V) {k kg kk k1 k2 k3 : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote k)
    (hkg : XInfixAt GoTable.code kg) (hkk : XInfixAt Kid.code kk)
    (h1 : XInfixAt Code.code_cap_promote_list k1) (h2 : XInfixAt Code.code_cap_promote_proj k2)
    (h3 : XInfixAt Code.code_cap_promote_rules k3)
    (hP : PayloadLaw V) (hmk : Makers V) (hleaf2 : Leaf2 V Ls) (hrows : Rows V Ls) (hwalk : Walkers V)
    (hentry : EntryRegion V) (hcrec : RegionC V .crec) (hind : RegionC V .ind) (hrec : RegionC V .recr)
    (hnext : RegionC V .next) (hdone : DoneRegion V) :
    Callees V ∧ FromGen V :=
  capPromote_whole_callees V Ls hk hkg hkk h1 h2 h3 hP hmk hleaf2 (two_built V Ls hkg hmk) hrows hwalk
    hentry hcrec hind hrec hnext hdone

end ConLecheX86.F2.Prove.Cap16.Top.Meets110
