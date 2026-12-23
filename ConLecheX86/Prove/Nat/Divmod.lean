import ConLecheX86.Prove.Nat.DivmodW
import ConLecheX86.Prove.Nat.DivmodCZ
import ConLecheX86.Prove.Nat.DivmodBit
import ConLecheX86.Prove.Nat.DivmodDbl
import ConLecheX86.Prove.Nat.DivmodCmp
import ConLecheX86.Prove.Nat.DivmodSub
import ConLecheX86.Prove.Nat.DivmodStrip

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86 ConLecheX86.Limbs
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.Nat.Divmod

open ConLecheX86.Prove.Nat

/-- **`nat_divmod` meets its contract** on every host that holds its code, at every placement `k`: the
composition of the twelve regions. -/
theorem nat_divmod_meets_code [XHost] {k : Nat} (hk : XInfixAt code k) :
    natDivC.Meets 0 (Kraken.Labels.label! "nat_divmod") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .sLoop => r_sLoop hk x R ra t | .wLoop => r_wLoop hk x R ra t
         | .cLoop => r_cLoop hk x R ra t | .qzLoop => r_qzLoop hk x R ra t
         | .tLoop => r_tLoop hk x R ra t
         | .bit Q R' => r_bit hk x R ra t Q R' | .dbl Q R' β => r_dbl hk x R ra t Q R' β
         | .cmp Q R' => r_cmp hk x R ra t Q R' | .sub Q R' => r_sub hk x R ra t Q R'
         | .stripR Q R' => r_stripR hk x R ra t Q R' | .stripQ Q R' => r_stripQ hk x R ra t Q R')
    .entry rfl ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hstk.ret (by decide)⟩,
      hargs, hacc⟩
    hmem

end ConLecheX86.Prove.Nat.Divmod
