import ConLecheX86.F2.Prove.F1.Gap.Obj.ObjMeets
import ConLecheX86.F2.Prove.F1.Gap.Obj.List
import ConLecheX86.F2.Prove.F1.Gap.Obj.Ind
import ConLecheX86.F2.Prove.F1.Gap.NatListId

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.F1.PlacedKnot

open ConLecheX86.Prove.F1 ConLecheX86.F2.Prove.F1.Gap

variable [XHost]

/-- **The knot**: the two contracts at every rank bound `r ≤ 2`. -/
theorem obj_knot {k1 k2 k3 : Nat} (h1 : XInfixAt PlacedObj.code k1) (h2 : XInfixAt ObjList.code k2) (h3 : XInfixAt NatListId.code k3)
    (hdesc : Desc.descC.Meets 0 (Kraken.Labels.label! "pi_desc")) (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (hkey : Key.keyC.Meets 0 (Kraken.Labels.label! "pi_key")) (hid : psIdOprC.Meets 40 (Kraken.Labels.label! "ps_id"))
    (hnat : PsNat.psNatC.Meets 0 (Kraken.Labels.label! "ps_nat")) (hbool : piBoolC.Meets 0 (Kraken.Labels.label! "pi_bool")) :
    ∀ r, r ≤ 2 → (PlacedObj.objC r).Meets (PlacedObj.dObj r) (Kraken.Labels.label! "pi_obj") ∧
      (PlacedObj.objlistC r).Meets (PlacedObj.dList r) (Kraken.Labels.label! "pi_objlist") := by
  have hop : opIdC.Meets 56 (Kraken.Labels.label! "ps_id") := (op_meets hid).mono_room (by decide) (by decide)
  have hnl := NatListId.natList_meets_code h3 hws hop
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
    intro hr
    have hobj := PlacedObj.obj_meets_code h1 hr hdesc hws hkey hop hnat hbool hnl (fun r' hr' => (ih r' hr' (by omega)).2)
    exact ⟨hobj, PlacedList.piObjlist_meets_code h2 hr hobj hdesc hws⟩

/-- **`pg_ind`** over the knot. -/
theorem pg_ind_closed {k0 k1 k2 k3 : Nat} (h0 : XInfixAt PgInd.code k0) (h1 : XInfixAt PlacedObj.code k1) (h2 : XInfixAt ObjList.code k2) (h3 : XInfixAt NatListId.code k3)
    (hdesc : Desc.descC.Meets 0 (Kraken.Labels.label! "pi_desc")) (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (hkey : Key.keyC.Meets 0 (Kraken.Labels.label! "pi_key")) (hid : psIdOprC.Meets 40 (Kraken.Labels.label! "ps_id"))
    (hnat : PsNat.psNatC.Meets 0 (Kraken.Labels.label! "ps_nat")) (hbool : piBoolC.Meets 0 (Kraken.Labels.label! "pi_bool")) :
    PlacedInd.pgIndC.Meets 344 (Kraken.Labels.label! "pg_ind") :=
  PlacedInd.pgInd_meets_code h0 (obj_knot h1 h2 h3 hdesc hws hkey hid hnat hbool 2 (Nat.le_refl _)).1 hws

end ConLecheX86.Prove.F1.PlacedKnot
