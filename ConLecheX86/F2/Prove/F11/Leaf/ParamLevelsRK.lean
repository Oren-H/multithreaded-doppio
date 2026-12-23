import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Compose.Bridge.KWofRm
import ConLecheX86.Prove.F11.Leaf.ParamLevelsRK
import X86WP.Tactic
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F11
open ConLecheX86.Prove.F7 hiding KAcc KArgs KAt KCells KGeom KImg KRep KView rmC inferC defeqC
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Leaf.ParamLevelsRK

variable [XHost] (T : ConLecheX86.F2.Prove.F11.TierI)

theorem ibC_of_ibWC_emp {α β : Type} {sig : ConLecheX86.Prove.F11.ISig α β} {m : α → EnvV → RM β} {d : Nat}
    {f : Int64}
    (h : (ConLecheX86.F2.Prove.F11.ibWC T sig (fun _ => emp) m (fun _ => True)).Meets d f) :
    (ConLecheX86.F2.Prove.F11.ibC T sig m).Meets d f := by
  refine Contract.Meets.refine h ?_
  intro y t _ R hargs hacc _
  refine ⟨y, emp, ?_, ⟨hargs, trivial⟩, hacc, fun s => ?_, fun _ h => h, fun _ _ h => h⟩
  · show ConLecheX86.F2.Prove.F7.KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗
        sig.xcells y.a ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢
      (ConLecheX86.F2.Prove.F7.KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗
        (sig.xcells y.a ∗ emp) ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ emp
    simp only [sepConj_emp]
    exact entails_refl _
  · rw [sepConj_emp]
    exact entails_refl _

/-- **`ib_param_levels` in the knot form at a read-only list**: `paramLevelsIC`'s signature (`G4.PlA.regs`,
`resLs`, `LpsRO lA lps`, `need = nd`) read as a knot signature, H2's `paramLevelsMkF2 lps`, rank `fuelTop`. -/
def paramLevelsRK (nd : Nat) : Contract (ConLecheX86.F2.Prove.F7.KArgs T.V ConLecheX86.Prove.F11.G4.PlA) :=
  ConLecheX86.F2.Prove.F7.rmC T.V
    { regs := ConLecheX86.Prove.F11.G4.PlA.regs, res := ConLecheX86.Prove.F11.G4.resLs,
      xcells := (fun x => LpsRO x.lA x.lps), xacc := (fun _ => True), need := nd }
    (fun x fe _ => (fun (x : ConLecheX86.Prove.F11.G4.PlA) (_ : EnvV) => @paramLevelsMkF2 RState T.I x.lps) x fe)
    fuelTop

/-- **The re-wrap**: `ib_param_levels` meeting `paramLevelsRK` meets the G4 callers' `paramLevelsIC`. -/
theorem paramLevelsIC_of_RK {nd : Nat} {l : Int64} (h : (paramLevelsRK T nd).Meets 0 l) :
    (ConLecheX86.F2.Prove.F11.G4.paramLevelsIC T nd).Meets 0 l :=
  ibC_of_ibWC_emp T (ConLecheX86.F2.Prove.F11.ibKW.toWC T
    (ConLecheX86.F2.Compose.Bridge.B70.ibKW_of_rmC_def T ConLecheX86.Prove.F11.G4.PlA.regs
      ConLecheX86.Prove.F11.G4.resLs (fun x => LpsRO x.lA x.lps) (fun _ => True) nd
      (fun x _ => @paramLevelsMkF2 RState T.I x.lps) (fun _ => True) h))

end ConLecheX86.F2.Prove.F11.Leaf.ParamLevelsRK
