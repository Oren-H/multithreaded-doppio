import ConLecheX86.F2.Prove.F11.Nest.ContNewEntry
import ConLecheX86.F2.Prove.F11.Nest.ContNewCell
import ConLecheX86.F2.Prove.F11.Nest.ContNewFrameR
import ConLecheX86.F2.Prove.F11.Nest.ContNewDone
import ConLecheX86.F2.Prove.F11.Nest.PosFileCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.ContNew
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.ContNew

open ConLecheX86.F2.Prove.F11.Nest.PosFileCode
open_if_ns ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.Prove.F11.NestSt (DCArgs WSArgs AGArgs resB01 walkStackSig dsClosedSig acceptSig)
open ConLecheX86.F2.Prove.F11.NestSt (dsClosedC walkStackC acceptC closedM dsClosedKC acceptKC)

variable (T : TierI) [XHost]

/-! ## The result -/

/-- **`ib_nest_cont_new` meets `ncnC T nd` restricted by a predicate on the fuel**, from `ib_nest_frame`'s
contract restricted by the same predicate. -/
theorem cont_new_meets_code_res {k : Nat} (hk : XInfixAt newCode k) (nd ndW ndM ndG ndF : Nat)
    (Q : Nat → Prop)
    (hws : (ConLecheX86.F2.Prove.F11.NestSt.walkStackKC T).Meets 0 (Kraken.Labels.label! "ib_nest_walk_stack"))
    (hfm : (frameMatesKC T ndM).Meets 0 (Kraken.Labels.label! "ib_nest_frame_mates"))
    (hgg : ∀ m, (growGroupKC T m ndG).Meets 0 (Kraken.Labels.label! "ib_nest_grow_group"))
    (hia : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hnf : (restrictC (nfC T ndF) (fun a => Q a.a.fuel)).Meets 0 (Kraken.Labels.label! "ib_nest_frame"))
    (hdc : (dsClosedKC T).Meets 0 (Kraken.Labels.label! "ib_nest_ds_closed"))
    (hag : (acceptKC T).Meets 0 (Kraken.Labels.label! "ib_nest_accept_group"))
    (hndM : ndM + 112 ≤ cStackSlack) (hndG : ndG + 112 ≤ cStackSlack)
    (hndF : ndF + 112 ≤ cStackSlack) :
    (restrictC (ncnC T nd) (fun a => Q a.a.fuel)).Meets 0 (Kraken.Labels.label! "ib_nest_cont_new") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts2 T nd x R ra t).runs_label
    (fun
      | .entry => r_entry T hk nd ndW ndM ndG x.a.mode hws hfm (hgg x.a.mode) hia x R ra t hndM hndG rfl
          hargs.1.1.2.2.1
      | .cell M j => r_cell T hk nd x R ra t M j
      | .frame M => r_frame T hk nd ndF Q hnf hdc hag hndF x R ra t M hargs.2
      | .done M v σ' x' φ' rt' => r_done T hk nd x R ra t M v σ' x' φ' rt')
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs.1, hacc, hstk,
      nkStore_of_regs T hargs.1.1.2.2.1⟩
    hmem

/-- **`ib_nest_cont_new` meets `ncnCf T nd f`** - the cycle's `hN` - from `ib_nest_frame`'s `nfCf T ndF f`, at
every placement of its five blocks. -/
theorem cont_new_meets_code_fuel {k : Nat} (hk : XInfixAt newCode k) (nd ndW ndM ndG ndF f : Nat)
    (hws : (ConLecheX86.F2.Prove.F11.NestSt.walkStackKC T).Meets 0 (Kraken.Labels.label! "ib_nest_walk_stack"))
    (hfm : (frameMatesKC T ndM).Meets 0 (Kraken.Labels.label! "ib_nest_frame_mates"))
    (hgg : ∀ m, (growGroupKC T m ndG).Meets 0 (Kraken.Labels.label! "ib_nest_grow_group"))
    (hia : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hnf : (nfCf T ndF f).Meets 0 (Kraken.Labels.label! "ib_nest_frame"))
    (hdc : (dsClosedKC T).Meets 0 (Kraken.Labels.label! "ib_nest_ds_closed"))
    (hag : (acceptKC T).Meets 0 (Kraken.Labels.label! "ib_nest_accept_group"))
    (hndM : ndM + 112 ≤ cStackSlack) (hndG : ndG + 112 ≤ cStackSlack)
    (hndF : ndF + 112 ≤ cStackSlack) :
    (ncnCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_cont_new") :=
  cont_new_meets_code_res T hk nd ndW ndM ndG ndF (fun g => g ≤ f) hws hfm hgg hia hnf hdc hag hndM hndG hndF

theorem ib_nest_cont_new_meets_fuel {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_pos k)
    (nd ndW ndM ndG ndF f : Nat)
    (hws : (ConLecheX86.F2.Prove.F11.NestSt.walkStackKC T).Meets 0 (Kraken.Labels.label! "ib_nest_walk_stack"))
    (hfm : (frameMatesKC T ndM).Meets 0 (Kraken.Labels.label! "ib_nest_frame_mates"))
    (hgg : ∀ m, (growGroupKC T m ndG).Meets 0 (Kraken.Labels.label! "ib_nest_grow_group"))
    (hia : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hnf : (nfCf T ndF f).Meets 0 (Kraken.Labels.label! "ib_nest_frame"))
    (hdc : (dsClosedKC T).Meets 0 (Kraken.Labels.label! "ib_nest_ds_closed"))
    (hag : (acceptKC T).Meets 0 (Kraken.Labels.label! "ib_nest_accept_group"))
    (hndM : ndM + 112 ≤ cStackSlack) (hndG : ndG + 112 ≤ cStackSlack)
    (hndF : ndF + 112 ≤ cStackSlack) :
    (ncnCf T nd f).Meets 0 (Kraken.Labels.label! "ib_nest_cont_new") := by
  obtain ⟨k2, h2⟩ := at_ib_nest_cont_new hk
  exact cont_new_meets_code_fuel T (newCode_eq ▸ h2) nd ndW ndM ndG ndF f hws hfm hgg hia hnf hdc hag
    hndM hndG hndF

end ConLecheX86.F2.Prove.F11.Nest.ContNew
