import ConLecheX86.Hand.F2.Prove.Kept.LpMark.Kids
import ConLecheX86.Hand.F2.Prove.Kept.LpMark.Stamp
import ConLecheX86.Hand.F2.Prove.Kept.LpMark.Kinds
import ConLecheX86.Hand.F2.Prove.Kept.LpMark.Items

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.F2.Prove.F9.Lp (LArgs LpCells)

namespace ConLecheX86.Hand.F2.Prove.Kept.LpMark

variable [XHost]

/-- **`lp_mark` meets its contract**, from its own code. -/
theorem lp_mark_meets_code {k : Nat} (hk : XInfixAt code k) (ans : Handle → Option Bool) : (lpMarkC ans).Meets 0 (Kraken.Labels.label! "lp_mark") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  rw [memRegion_zero, emp_sepConj] at hmem
  exact (cuts ans x R ra t).runs_label (fun i => match i with
    | .entry => r_entry hk ans x R ra t
    | .node g c => r_node hk ans x R ra t g c
    | .same g c => r_same hk ans x R ra t g c
    | .new g c => r_new hk ans x R ra t g c
    | .t g c v => r_t hk ans x R ra t g c v
    | .two g c a b => r_two hk ans x R ra t g c a b
    | .hi g c a => r_hi hk ans x R ra t g c a
    | .lo g c a => r_lo hk ans x R ra t g c a
    | .max g c a b => r_max hk ans x R ra t g c a b
    | .let g c a b d => r_let hk ans x R ra t g c a b d
    | .both g a b => r_both hk ans x R ra t g a b
    | .second g a b => r_second hk ans x R ra t g a b
    | .only g a => r_only hk ans x R ra t g a
    | .one g a => r_one hk ans x R ra t g a
    | .pop g => r_pop hk ans x R ra t g
    | .param g c n => r_param hk ans x R ra t g c n
    | .scan g c n i => r_scan hk ans x R ra t g c n i
    | .list g c ls => r_list hk ans x R ra t g c ls
    | .item g c ls i => r_item hk ans x R ra t g c ls i
    | .no g => r_no hk ans x R ra t g
    | .out => r_out hk ans x R ra t) .entry rfl ⟨rfl, hdf, hargs, hacc⟩ hmem

end ConLecheX86.Hand.F2.Prove.Kept.LpMark
