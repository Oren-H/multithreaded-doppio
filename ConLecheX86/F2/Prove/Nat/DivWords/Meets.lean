import ConLecheX86.F2.Prove.Nat.DivWords.Digit
import ConLecheX86.F2.Prove.Nat.DivWords.Row
import ConLecheX86.F2.Prove.Nat.DivWords.Back
import ConLecheX86.F2.Prove.Nat.DivWords.Start
import ConLecheX86.F2.Prove.Nat.DivWords.Ends

open Kraken.X64

open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.Nat.DivWords

open ConLecheX86.Prove.Nat

/-- **`nat_divmod` by words meets its contract** on every host that holds its code, at every placement. -/
theorem nat_divmod_meets_code [XHost] {k : Nat} (hk : XInfixAt code k) : natDivC.Meets 8 (Kraken.Labels.label! "nat_divmod") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .sLoop => r_sLoop hk x R ra t | .wLoop => r_wLoop hk x R ra t | .cLoop => r_cLoop hk x R ra t
         | .digit j Q Rl => r_digit hk x R ra t j Q Rl | .guess j Q Rl => r_guess hk x R ra t j Q Rl
         | .sub4 j Q Rl k => r_sub4 hk x R ra t j Q Rl k | .sub j Q Rl k => r_sub hk x R ra t j Q Rl k | .top j Q Rl => r_top hk x R ra t j Q Rl
         | .add j Q Rl W u k => r_add hk x R ra t j Q Rl W u k | .right j Q Rl W => r_right hk x R ra t j Q Rl W
         | .rLoop Q W => r_rLoop hk x R ra t Q W | .dLoop Q W => r_dLoop hk x R ra t Q W
         | .stripR c q' r' => r_stripR hk x R ra t c q' r' | .stripQ c q' r' => r_stripQ hk x R ra t c q' r')
    .entry rfl ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hstk⟩, hargs, hacc⟩
    hmem

end ConLecheX86.F2.Prove.Nat.DivWords
