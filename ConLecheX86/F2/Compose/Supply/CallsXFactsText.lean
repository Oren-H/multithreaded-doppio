import ConLecheX86.F2.Compose.Supply.CallsXFacts
import ConLecheX86.F2.Prove.Env.FactsOkText
import ConLecheX86.F2.Compose.ValueFamilyMText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Kept
open ConLecheX86.Prove.Store (StoreImg2 StoreImgOK2)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc EnvGeom tableOfK)
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St St.rs fvW Outer DG GrowsW NewAtW IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.Prove.F1.Decl (DeclCells DeclRd)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Prove.F9.Decl (Iface factsC StackCells)

namespace ConLecheX86.F2.Compose.Supply.CallsXFacts

section

variable [XHost]

theorem factsM_at_text (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (O : Outer L2)
    {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat}
    {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.env_facts_ok k) :
    (factsC (ConLecheX86.F2.Prove.F9.IfaceWholeM.ifaceWholeR M O L)).Meets 0
      (Kraken.Labels.label! "env_facts_ok") :=
  factsC_of_factsOkCM O M L (ConLecheX86.F2.Prove.Env.FactsOk.env_facts_ok_meets hk)
    (fun _ _ h => h.2.2.1.envDec) (fun _ _ h => h.2.2.2.1.wkOK)

variable {code ro : Program}

theorem facts_at_call [HostOf code ro]
    (hfacts : ConLecheX86.Text.F2.fn.env_facts_ok <:+: code) (a : CallArgs) :
    (factsC (ConLecheX86.F2.Compose.ValueM.IM a)).Meets 0 (Kraken.Labels.label! "env_facts_ok") := by
  obtain ⟨k, hk⟩ := HostOf.placed (ro := ro) hfacts
  rw [ConLecheX86.F2.Compose.ValueM.IM_eq a]
  exact factsM_at_text (ConLecheX86.F2.Compose.ValueM.mapAtOf a).M _ _ hk

end

end ConLecheX86.F2.Compose.Supply.CallsXFacts
