import ConLecheX86Text.Version14
import ConLecheX86.Prove.F1.PiObjEntry
import ConLecheX86.Prove.F1.PiObjMember
import ConLecheX86.Prove.F1.PiObjVal
import ConLecheX86.Prove.F1.PiObjNl
import ConLecheX86.Prove.F1.PiObjAfter

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLeche ConLeche.Frontend

namespace ConLecheX86.Prove.F1.PiObj

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Obj ConLecheX86.Prove.F1.Desc

variable [XHost]

/-- **`pi_obj` meets its contract** for the hand-written blocks, placed anywhere in any host program, from the
contracts of its callees. -/
theorem obj_meets_code {kk : Nat} (hk : XInfixAt code kk) {r : Nat} (hr : r ≤ 2)
    (hdesc : descC.Meets 0 (Kraken.Labels.label! "pi_desc"))
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (hkey : Key.keyC.Meets 0 (Kraken.Labels.label! "pi_key"))
    (hnat : PsNat.psNatC.Meets 0 (Kraken.Labels.label! "ps_nat"))
    (hbool : piBoolC.Meets 0 (Kraken.Labels.label! "pi_bool"))
    (hnl : NatList.natListC.Meets 32 (Kraken.Labels.label! "pi_natlist"))
    (hol : ∀ r' < r, (objlistC r').Meets (dList r') (Kraken.Labels.label! "pi_objlist")) :
    (objC r).Meets (dObj r) (Kraken.Labels.label! "pi_obj") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by simp only [dObj]; omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts r x R ra t).runs_label (fun
      | .entry => r_entry hk r hr hdesc hws x R ra t
      | .member c kvs sn cc => r_member hk r hr hws hkey hol x R ra t c kvs sn cc
      | .nat c3 j key kvs sn cc => r_nat hk r hr hnat x R ra t c3 j key kvs sn cc
      | .bool c3 j key kvs sn cc => r_bool hk r hr hbool x R ra t c3 j key kvs sn cc
      | .natlist c3 j key kvs sn cc => r_natlist hk r hr hnl x R ra t c3 j key kvs sn cc
      | .after c4 kvs sn cc => r_after hk r hr hws x R ra t c4 kvs sn cc
      | .close c kvs sn cc => r_close hk r hr x R ra t c kvs sn cc)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

/-- **`pi_obj` meets its contract at the rank bound `r ≤ 2`**: the code the reader reads from the pinned text of
`pi_obj`, placed anywhere in any host program, for every input, placement and frame, from the contracts of its
callees (`pi_objlist`'s at every smaller rank bound). -/
theorem pi_obj_meets {kk : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pi_obj kk) {r : Nat} (hr : r ≤ 2)
    (hdesc : descC.Meets 0 (Kraken.Labels.label! "pi_desc"))
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (hkey : Key.keyC.Meets 0 (Kraken.Labels.label! "pi_key"))
    (hnat : PsNat.psNatC.Meets 0 (Kraken.Labels.label! "ps_nat"))
    (hbool : piBoolC.Meets 0 (Kraken.Labels.label! "pi_bool"))
    (hnl : NatList.natListC.Meets 32 (Kraken.Labels.label! "pi_natlist"))
    (hol : ∀ r' < r, (objlistC r').Meets (dList r') (Kraken.Labels.label! "pi_objlist")) :
    (objC r).Meets (dObj r) (Kraken.Labels.label! "pi_obj") :=
  obj_meets_code (code_eq_text ▸ hk) hr hdesc hws hkey hnat hbool hnl hol

end ConLecheX86.Prove.F1.PiObj
