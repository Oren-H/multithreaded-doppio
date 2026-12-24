import ConLecheX86.F2.Prove.F1.Gap.Obj.Knot
import ConLecheX86.F2.Prove.F1.Gap.NatListIdText

open Kraken.X64

open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.F1.PlacedKnot

open ConLecheX86.Prove.F1 ConLecheX86.F2.Prove.F1.Gap

/-- The blocks are the reader's reading of `pi_obj.s`. -/
theorem code_eq_text : PlacedObj.code = ConLecheX86.Text.Version30.fn.pi_obj := by rfl

theorem ind_eq_text : PgInd.code = ConLecheX86.Text.Version30.fn.pg_ind := by rfl

theorem list_eq_text : ObjList.code = ConLecheX86.Text.Version30.fn.pi_objlist := by rfl

/-- **`pg_ind` meets its contract**: the code the reader reads from the files of `pg_ind`, `pi_obj`, `pi_objlist` and `pi_natlist`, placed anywhere in any host program, from the contracts of
`pi_desc`, `ps_skip_ws`, `pi_key`, `ps_id`, `ps_nat` and `pi_bool`. -/
theorem pg_ind_meets [XHost] {k0 k1 k2 k3 : Nat} (h0 : XInfixAt ConLecheX86.Text.Version30.fn.pg_ind k0) (h1 : XInfixAt ConLecheX86.Text.Version30.fn.pi_obj k1)
    (h2 : XInfixAt ConLecheX86.Text.Version30.fn.pi_objlist k2) (h3 : XInfixAt ConLecheX86.Text.Version30.fn.pi_natlist k3)
    (hdesc : Desc.descC.Meets 0 (Kraken.Labels.label! "pi_desc")) (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (hkey : Key.keyC.Meets 0 (Kraken.Labels.label! "pi_key")) (hid : psIdOprC.Meets 40 (Kraken.Labels.label! "ps_id"))
    (hnat : PsNat.psNatC.Meets 0 (Kraken.Labels.label! "ps_nat")) (hbool : piBoolC.Meets 0 (Kraken.Labels.label! "pi_bool")) :
    PlacedInd.pgIndC.Meets 344 (Kraken.Labels.label! "pg_ind") :=
  pg_ind_closed (ind_eq_text ▸ h0) (code_eq_text ▸ h1) (list_eq_text ▸ h2) (NatListId.code_eq_text ▸ h3) hdesc hws hkey hid hnat hbool

end ConLecheX86.Prove.F1.PlacedKnot
