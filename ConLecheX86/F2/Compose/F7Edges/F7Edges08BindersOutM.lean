import ConLecheX86.F2.Compose.FieldsF7
import ConLecheX86.F2.Compose.BridgeF7
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Prove.F7.Infer.GuardSig
import ConLecheX86.Prove.F5.Spine
import AsmRead
import ConLecheX86.F2.Prove.F7.PropIrrel
import ConLecheX86.F2.Prove.F7.G7aEtaSpec
import ConLecheX86.F2.Prove.F7.PropPwLsubSpec
import ConLecheX86.F2.Prove.F7.Infer.Entry
import ConLecheX86.F2.Prove.Kept.PmGet
import ConLecheX86.F2.Prove.F7.M2c.CtorView
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F7.Binders
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.OffCycle

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.F2.Compose.F7Edges08M

open ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop)
open ConLecheX86.F2.Compose (Views)

theorem binders_mkFVarC_of_mkFVarKM [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {V : Views} {nd : Nat}
    (hnd : nd ≤ Binders.calleeNeed)
    (h : (mkFVarK (KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) nd).Meets 0
      (Kraken.Labels.label! "st_mk_fvar")) :
    (Binders.mkFVarC (KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M V.WL)) fuelTop).Meets 0
      (Kraken.Labels.label! "st_mk_fvar") :=
  ConLecheX86.F2.Compose.BridgeF7.rmC_refine
    (fun x : Binders.FVA => ({ i := x.idx, h := x.ty } : ConLecheX86.Prove.F7.NH))
    (fun _ _ _ hh => hh) (fun _ => rfl) (fun _ _ => trivial) hnd
    (fun _ _ _ => rfl) (fun _ _ _ hh => hh) h

end ConLecheX86.F2.Compose.F7Edges08M
