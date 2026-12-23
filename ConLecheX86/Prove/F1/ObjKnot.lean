import ConLecheX86Text.Version14
import ConLecheX86.Prove.F1.PiObj
import ConLecheX86.Prove.F1.PiObjlist
import ConLecheX86.Prove.F1.PiDesc
import ConLecheX86.Prove.F1.PgInd

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.F1.ObjKnot

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Obj ConLecheX86.Prove.F1.Desc

variable [XHost]

/-- **The knot**: `pi_obj`'s and `pi_objlist`'s contracts at every rank bound `r ≤ 2`. -/
theorem obj_knot {k1 k2 : Nat} (h1 : XInfixAt ConLecheX86.Text.Version14.fn.pi_obj k1)
    (h2 : XInfixAt ConLecheX86.Text.Version14.fn.pi_objlist k2)
    (hdesc : descC.Meets 0 (Kraken.Labels.label! "pi_desc"))
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (hkey : Key.keyC.Meets 0 (Kraken.Labels.label! "pi_key"))
    (hnat : PsNat.psNatC.Meets 0 (Kraken.Labels.label! "ps_nat"))
    (hbool : piBoolC.Meets 0 (Kraken.Labels.label! "pi_bool"))
    (hnl : NatList.natListC.Meets 32 (Kraken.Labels.label! "pi_natlist")) :
    ∀ r, r ≤ 2 → (objC r).Meets (dObj r) (Kraken.Labels.label! "pi_obj") ∧
      (objlistC r).Meets (dList r) (Kraken.Labels.label! "pi_objlist") := by
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
    intro hr
    have hobj := PiObj.pi_obj_meets h1 hr hdesc hws hkey hnat hbool hnl
      (fun r' hr' => (ih r' hr' (by omega)).2)
    exact ⟨hobj, ObjList.pi_objlist_meets h2 hr hobj hdesc hws⟩

end ConLecheX86.Prove.F1.ObjKnot
