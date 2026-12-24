import ConLecheX86.F2.Prove.F9.PinEqText
import ConLecheX86.F2.Prove.F9.PinRO.EqeEntry2
import ConLecheX86.F2.Prove.F9.PinRO.EqeTwo2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Link X86WP.Heap X86WP.Mech X86WP.Loop ConLeche
open ConLecheX86.Prove.F9.Exh (exh meets_of_exh)
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F9.PinEq.RO.Eqe
open_if_ns ConLecheX86.Prove.F9.PinEq.RO.Eqe ConLecheX86.Prove.F9.PinEq.RO ConLecheX86.Prove.F9.PinEq ConLecheX86.Prove.F9 ConLecheX86.Prove

variable [XHost]

/-- **`pin_eqe` meets its X contract for pin handles below `n`**, for every `n` (strong induction on `n`: the
recursive call and the tail jumps go to children of the pin node, smaller handles), given the X contracts of
`pin_eql` and `pin_eqll`. -/
theorem eqe_below {k : Nat} (hk : XInfixAt code k)
    (hl : (exh eqlC).Meets 0 (Kraken.Labels.label! "pin_eql"))
    (hll : (exh eqllC).Meets 0 (Kraken.Labels.label! "pin_eqll")) :
    ∀ n, (EBX n).Meets 0 (Kraken.Labels.label! "pin_eqe") := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by omega) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts n x R ra t).runs_label
      (fun | .entry => r_entry hk n ih hl hll x R ra t | .two => r_two hk n ih x R ra t)
      .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, hal, hargs, hacc,
        by simpa using hstk.1⟩ hmem

/-- **`pin_eqe` meets `exh eqeC`** on every host that holds the blocks, at every placement `k`. -/
theorem pin_eqe_meets_exh_code {k : Nat} (hk : XInfixAt code k)
    (hl : (exh eqlC).Meets 0 (Kraken.Labels.label! "pin_eql"))
    (hll : (exh eqllC).Meets 0 (Kraken.Labels.label! "pin_eqll")) :
    (exh eqeC).Meets 0 (Kraken.Labels.label! "pin_eqe") :=
  fun x R ra t hcall hargs hacc hstk =>
    eqe_below hk hl hll (x.p + 1) x R ra t hcall ⟨hargs, Nat.lt_succ_self _⟩ hacc hstk

theorem pin_eqe_meets_exh {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pin_eq k)
    (hl : (exh eqlC).Meets 0 (Kraken.Labels.label! "pin_eql"))
    (hll : (exh eqllC).Meets 0 (Kraken.Labels.label! "pin_eqll")) :
    (exh eqeC).Meets 0 (Kraken.Labels.label! "pin_eqe") :=
  pin_eqe_meets_exh_code (code_eq_text ▸ hk) hl hll

/-- **The C form**, for a caller that destructures the plain give-up: `PinEqStated.pin_eqe_meets`'s conclusion,
from the X form in one line (`meets_of_exh`). -/
theorem pin_eqe_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.pin_eq k)
    (hl : (exh eqlC).Meets 0 (Kraken.Labels.label! "pin_eql"))
    (hll : (exh eqllC).Meets 0 (Kraken.Labels.label! "pin_eqll")) :
    eqeC.Meets 0 (Kraken.Labels.label! "pin_eqe") :=
  meets_of_exh (pin_eqe_meets_exh hk hl hll)

end ConLecheX86.F2.Prove.F9.PinEq.RO.Eqe
