import ConLecheX86.F2.Prove.F11.Nest.ContKeyMeets
import ConLecheX86.F2.Prove.F11.Nest.PosFileCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.ContKey

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest
open ConLecheX86.F2.Prove.F11.Nest.PosFileCode
open_if_ns ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.Prove.F11.NestSt (keyInC)
open ConLecheX86.F2.Prove.F11.NestSt (dsClosedC dsClosedKC)
variable [XHost] (T : TierI)

theorem ib_nest_cont_key_meets_fuel {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k) {nd ndN f : Nat} (hnd : 72 ≤ nd)
    (hndN : ndN + 80 ≤ cStackSlack)
    (hki : keyInC.Meets 0 (Kraken.Labels.label! "ib_key_in"))
    (hdc : (dsClosedKC T).Meets 0 (Kraken.Labels.label! "ib_nest_ds_closed"))
    (hcn : (ncnCf T ndN f).Meets 0 (Kraken.Labels.label! "ib_nest_cont_new")) :
    (nckCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_cont_key") := by
  obtain ⟨k2, h2⟩ := at_ib_nest_cont_key hk
  exact cont_key_meets_code_fuel T (keyCode_eq ▸ h2) hnd hndN hki hdc hcn

end ConLecheX86.F2.Prove.F11.Nest.ContKey
