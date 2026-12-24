import ConLecheX86Text.Version29
import ConLecheX86.F2.FlushCone.Cap16.PromoteMeets648
import ConLecheX86.F2.FlushCone.Cap16.PartCode648PlacedC16
import ConLecheX86.F2.FlushCone.Cap16.PromoteGoBignat
import ConLecheX86.F2.FlushCone.Cap16.PromoteLListLoop
import ConLecheX86.F2.FlushCone.Cap16.PromoteLListArm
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

def goLoops (V : Tables2) (n : Nat) : LoopCuts V where
  preW x _ _ t j s := ConLecheX86.F2.Prove.Cap16.GoBignat.preW V n x t j s
  memW x R ra t j s m := ConLecheX86.F2.Prove.Cap16.GoBignat.memW V x R ra t j s m
  preB _ _ _ _ _ _ := False
  memB _ _ _ _ _ _ _ := False
  preL := (ConLecheX86.F2.Prove.Cap16.LList120.lcuts V n).preL
  memL := (ConLecheX86.F2.Prove.Cap16.LList120.lcuts V n).memL

/-- **The H2 arm rows in the form `Rows V goLoops`**, the tstr arm a premise. -/
theorem rows_built (V : Tables2) {k : Nat} (hk : XInfixAt GoTable.code k) (hmk : Makers V)
    (htstr : ∀ n, KidB V n → ∀ x R ra t, GoRegion V (goLoops V) n x R ra t (.arm 28)) :
    Rows V (goLoops V) where
  bignat n _ x R ra t :=
    ConLecheX86.F2.Prove.Cap16.GoBignat.r_arm hk V hmk (n + 1) (2 ^ 32) (Nat.le_refl _) (goLoops V (n + 1))
      (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) x R ra t
  copyW n _ x R ra t j := by
    cases j with
    | zero =>
      exact ConLecheX86.F2.Prove.Cap16.GoBignat.r_copy0 hk V hmk (n + 1) (2 ^ 32) (goLoops V (n + 1))
        (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) x R ra t
    | succ j =>
      exact ConLecheX86.F2.Prove.Cap16.GoBignat.r_copy hk V hmk (n + 1) (2 ^ 32) (goLoops V (n + 1))
        (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) x R ra t _ j
  copyB _ _ _ _ _ _ _ := fun _ hs _ _ => hs.elim
  llist n hkid x R ra t i :=
    ConLecheX86.F2.Prove.Cap16.LList120.r_llist hk n _ (goLoops V (n + 1)) rfl rfl hkid hmk (Nat.le_refl _)
      x R ra t i
  arm21 n _ x R ra t :=
    ConLecheX86.F2.Prove.Cap16.LList120.r_arm21 hk n _ (goLoops V (n + 1)) rfl rfl x R ra t
  tstr := htstr

end ConLecheX86.F2.Prove.Cap16.Top.Meets110

namespace ConLecheX86.F2.Prove.Cap16.Whole648C16

open X86WP ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Cap16 ConLecheX86.F2.Prove.Cap16.Top ConLecheX86.F2.Prove.Cap16.Top.Meets110
open ConLecheX86.F2.Prove.Cap16.Top (FromGen)
open ConLecheX86.F2.Prove.Cap16.GoTable (LoopCuts)

theorem capPromote_whole_648_c16_of_rows (V : Tables2) (Ls : Nat → LoopCuts V) {ro : Program} [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ro]
    (hP : PayloadLaw V) (hmk : Makers V) (hrows : Rows V Ls)
    (hVA : ConLecheX86.F2.Prove.Cap16.Top.Units.AboveLaw V) :
    Callees V ∧ FromGen V := by
  obtain ⟨⟨_, hk⟩, ⟨_, hkg⟩, ⟨_, hkk⟩, ⟨_, hkf⟩, ⟨_, hkl⟩, ⟨_, hkr⟩, ⟨_, hkfi⟩, ⟨_, hkp⟩⟩ :=
    Code648PlacedC16.placed8 (ro := ro)
  exact capPromote_whole_648 V Ls hk hkg hkk hkl hkp hkr hkf hkfi hP hmk hrows hVA

theorem capPromote_whole_648_c16_rows (V : Tables2) {ro : Program} [XHost]
    [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ro]
    (hP : PayloadLaw V) (hmk : Makers V)
    (htstr : ∀ n, KidB V n → ∀ x R ra t, GoRegion V (goLoops V) n x R ra t (.arm 28))
    (hVA : ConLecheX86.F2.Prove.Cap16.Top.Units.AboveLaw V) :
    Callees V ∧ FromGen V := by
  obtain ⟨-, ⟨_, hkg⟩, -⟩ := Code648PlacedC16.placed8 (ro := ro)
  exact capPromote_whole_648_c16_of_rows V (goLoops V) (ro := ro) hP hmk
    (rows_built V (Code648Tie.go_table ▸ hkg) hmk htstr) hVA

end ConLecheX86.F2.Prove.Cap16.Whole648C16
