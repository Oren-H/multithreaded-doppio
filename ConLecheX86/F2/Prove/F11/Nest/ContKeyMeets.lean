import ConLecheX86.F2.Prove.F11.Nest.ContKeyNew
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf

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

theorem cont_key_meets_code_res {k : Nat} (hk : XInfixAt keyCode k) {nd ndN : Nat} (hnd : 72 ≤ nd)
    (hndN : ndN + 80 ≤ cStackSlack)
    (hki : keyInC.Meets 0 (Kraken.Labels.label! "ib_key_in"))
    (hdc : (dsClosedKC T).Meets 0 (Kraken.Labels.label! "ib_nest_ds_closed"))
    {P : IArgs T NKA → Prop}
    (hcn : (restrictC (ncnC T ndN) P).Meets 0 (Kraken.Labels.label! "ib_nest_cont_new"))
    (hP : ∀ (x : IArgs T NKA), P x → ∀ (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64),
      P { x with σ := σ', x := x', φ := φ', rt := rt' }) :
    (restrictC (nckC T nd) P).Meets 0 (Kraken.Labels.label! "ib_nest_cont_key") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts2 T nd x R ra t).runs_label
    (fun
      | .entry => r_entry T hk hnd hndN hki hdc x R ra t
      | .new σ' x' φ' rt' w0 w1 w2 w3 =>
          r_new T hk hnd hndN P hcn x R ra t σ' x' φ' rt' w0 w1 w2 w3 (hP x hargs.2 σ' x' φ' rt')
      | .ret v σ' x' φ' rt' => r_ret T hk nd x R ra t v σ' x' φ' rt')
    .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs.1, hacc, hstk⟩ hmem

/-- **`ib_nest_cont_key` meets `nckCf T nd f`** - the contract at fuel at most `f` - from `ib_nest_cont_new`'s at
the same `f`, at every placement of its three blocks. -/
theorem cont_key_meets_code_fuel {k : Nat} (hk : XInfixAt keyCode k) {nd ndN f : Nat} (hnd : 72 ≤ nd)
    (hndN : ndN + 80 ≤ cStackSlack)
    (hki : keyInC.Meets 0 (Kraken.Labels.label! "ib_key_in"))
    (hdc : (dsClosedKC T).Meets 0 (Kraken.Labels.label! "ib_nest_ds_closed"))
    (hcn : (ncnCf T ndN f).Meets 0 (Kraken.Labels.label! "ib_nest_cont_new")) :
    (nckCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_cont_key") :=
  cont_key_meets_code_res T hk hnd hndN hki hdc hcn (fun _ h _ _ _ _ => h)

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
