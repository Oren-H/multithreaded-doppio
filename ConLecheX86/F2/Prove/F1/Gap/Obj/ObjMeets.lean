import ConLecheX86.F2.Prove.F1.Gap.Obj.Entry
import ConLecheX86.F2.Prove.F1.Gap.Obj.Member
import ConLecheX86.F2.Prove.F1.Gap.Obj.Val
import ConLecheX86.F2.Prove.F1.Gap.Obj.Nl
import ConLecheX86.F2.Prove.F1.Gap.Obj.After

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLeche ConLeche.Frontend

namespace ConLecheX86.Prove.F1.PlacedObj

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Obj ConLecheX86.Prove.F1.Desc ConLecheX86.Prove.F1.PiObj
open ConLecheX86.F2.Prove.F1.Gap (Rd Spans Pairs opIdC idListC)
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs)

attribute [local irreducible] ConLecheX86.F2.Prove.F1.Gap.Rd.cells

variable [XHost]

/-- **`pi_obj` meets its contract** for the hand-written blocks, placed anywhere in any host program, from the
contracts of its callees. -/
theorem obj_meets_code {kk : Nat} (hk : XInfixAt code kk) {r : Nat} (hr : r ≤ 2)
    (hdesc : descC.Meets 0 (Kraken.Labels.label! "pi_desc"))
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (hkey : Key.keyC.Meets 0 (Kraken.Labels.label! "pi_key"))
    (hid : opIdC.Meets 56 (Kraken.Labels.label! "ps_id"))
    (hnat : PsNat.psNatC.Meets 0 (Kraken.Labels.label! "ps_nat"))
    (hbool : piBoolC.Meets 0 (Kraken.Labels.label! "pi_bool"))
    (hnl : idListC.Meets 88 (Kraken.Labels.label! "pi_natlist"))
    (hol : ∀ r' < r, (objlistC r').Meets (dList r') (Kraken.Labels.label! "pi_objlist")) :
    (objC r).Meets (dObj r) (Kraken.Labels.label! "pi_obj") := by
  intro y R ra t hcall hargs hacc hstk
  obtain ⟨x, Q⟩ := y
  have hmem := sysv_call_heap (by simp only [dObj]; omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts r x Q R ra t).runs_label (fun
      | .entry => r_entry hk r hr hdesc hws x Q R ra t
      | .member c kvs sn cc => r_member hk r hr hws hkey hol x Q R ra t c kvs sn cc
      | .nat c3 j key kvs sn cc => r_nat hk r hr hid hnat x Q R ra t c3 j key kvs sn cc
      | .bool c3 j key kvs sn cc => r_bool hk r hr hbool x Q R ra t c3 j key kvs sn cc
      | .natlist c3 j key kvs sn cc => r_natlist hk r hr hnl x Q R ra t c3 j key kvs sn cc
      | .store c4 j kvs sn cc v => r_store hk r hr x Q R ra t c4 j kvs sn cc v
      | .after c4 kvs sn cc => r_after hk r hr hws x Q R ra t c4 kvs sn cc
      | .close c kvs sn cc => r_close hk r hr x Q R ra t c kvs sn cc)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

end ConLecheX86.Prove.F1.PlacedObj
