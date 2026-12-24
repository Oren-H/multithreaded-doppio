import ConLecheX86Text.Version29
import ConLecheX86.F2.FlushCone.Cap16.PromoteMeetsRows
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoTstrArm2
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

variable [XHost]

theorem tstr_built (V : Tables2) {k : Nat} (hk : XInfixAt GoTable.code k)
    (hint : ∀ y : ByteArray, (ConLecheX86.F2.Prove.Store.internBytesVC V y).Meets 0
      (Kraken.Labels.label! "st_intern_str")) :
    ∀ n, KidB V n → ∀ x R ra t, GoRegion V (goLoops V) n x R ra t (.arm 28) :=
  fun n _ x R ra t => ConLecheX86.F2.Prove.Cap16.GoTstr.r_tstr hk V n _ _ hint x R ra t

end ConLecheX86.F2.Prove.Cap16.Top.Meets110

namespace ConLecheX86.F2.Prove.Cap16.Whole648C16

open X86WP ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Cap16 ConLecheX86.F2.Prove.Cap16.Top ConLecheX86.F2.Prove.Cap16.Top.Meets110
open ConLecheX86.F2.Prove.Cap16.Top (FromGen)

theorem capPromote_whole_648_c16_tstr (V : Tables2) {ro : Program} [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ro]
    (hP : PayloadLaw V) (hmk : Makers V)
    (hint : ∀ y : ByteArray, (ConLecheX86.F2.Prove.Store.internBytesVC V y).Meets 0
      (Kraken.Labels.label! "st_intern_str"))
    (hVA : ConLecheX86.F2.Prove.Cap16.Top.Units.AboveLaw V) :
    Callees V ∧ FromGen V := by
  obtain ⟨-, ⟨_, hkg⟩, -⟩ := Code648PlacedC16.placed8 (ro := ro)
  exact capPromote_whole_648_c16_rows V (ro := ro) hP hmk (tstr_built V (Code648Tie.go_table ▸ hkg) hint) hVA

end ConLecheX86.F2.Prove.Cap16.Whole648C16
