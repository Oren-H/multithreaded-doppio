import ConLecheX86.F2.FlushCone.Cap16.PromoteMeetsWholeRows
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoLeaf2Two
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

/-- **go-leaf2 in the form `Leaf2 V Ls`.** -/
theorem leaf2_built (V : Tables2) (Ls : Nat → LoopCuts V) {k : Nat} (hk : XInfixAt GoTable.code k)
    (hmk : Makers V) : Leaf2 V Ls :=
  fun n hkid x R ra t =>
    ⟨GoLeaf2.r_fvar hk V n _ _ hmk hkid x R ra t, GoLeaf2.r_const hk V n _ _ hmk hkid x R ra t,
     GoLeaf2.r_nstr hk V n _ _ hmk hkid x R ra t⟩

theorem capPromote_whole_leaf2 (V : Tables2) (Ls : Nat → LoopCuts V) {k kg kk k1 k2 k3 : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Cap16.Code.code_cap_promote k)
    (hkg : XInfixAt GoTable.code kg) (hkk : XInfixAt Kid.code kk)
    (h1 : XInfixAt Code.code_cap_promote_list k1) (h2 : XInfixAt Code.code_cap_promote_proj k2)
    (h3 : XInfixAt Code.code_cap_promote_rules k3)
    (hP : PayloadLaw V) (hmk : Makers V) (hrows : Rows V Ls) (hwalk : Walkers V)
    (hind : RegionC V .ind) (hrec : RegionC V .recr) (hVA : ConLecheX86.F2.Prove.Cap16.Top.Units.AboveLaw V) :
    Callees V ∧ FromGen V :=
  capPromote_whole_rows V Ls hk hkg hkk h1 h2 h3 hP hmk (leaf2_built V Ls hkg hmk) hrows hwalk hind hrec hVA

end ConLecheX86.F2.Prove.Cap16.Top.Meets110
