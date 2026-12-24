import ConLecheX86.F2.Prove.Store.GenVarHash2
import ConLecheX86.F2.Prove.Store.GenVarWalk2
import ConLecheX86.F2.Prove.Store.GenVarSlot2
import ConLecheX86.F2.Prove.Store.GenVarLong2
import ConLecheX86.F2.Prove.Store.GenVarMiss2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.GenVar
open_if_ns ConLecheX86.Prove.Store.GenVar ConLecheX86.Prove.Store ConLecheX86.Prove

set_option linter.unusedSectionVars false

variable [XHost]

/-- **`st_gen_var` meets its contract** on every host that holds its code, at every placement `k`: the composition
of the fourteen regions. -/
theorem st_gen_var_room_code {k : Nat} (hk : XInfixAt code k) :
    genVarRC.Meets 0 (Kraken.Labels.label! "st_gen_var") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t
         | .hash j => r_hash hk x R ra t j
         | .hash4 j => r_hash4 hk x R ra t j
         | .hashed => r_hashed hk x R ra t
         | .probe d => r_probe hk x R ra t d
         | .look d => r_look hk x R ra t d
         | .chk d => r_chk hk x R ra t d
         | .next d => r_next hk x R ra t d
         | .two d j => r_two hk x R ra t d j
         | .tag d => r_tag hk x R ra t d
         | .cmp d j => r_cmp hk x R ra t d j
         | .clong d j => r_clong hk x R ra t d j
         | .hit d => r_hit hk x R ra t d
         | .miss d => r_miss hk x R ra t d)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc,
      hstk.ret (by decide)⟩ hmem

/-- The first contract of `st_gen_var`, at every placement of its code. -/
theorem st_gen_var_meets_code {k : Nat} (hk : XInfixAt code k) :
    genVarC.Meets 0 (Kraken.Labels.label! "st_gen_var") :=
  meets_weaken (st_gen_var_room_code hk) fun _ _ _ => GenMadeRPost2.weaken

end ConLecheX86.F2.Prove.Store.GenVar
