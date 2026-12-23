import ConLecheX86.F2.Prove.Walk.LiftGoEREntry
import ConLecheX86.F2.Prove.Walk.LiftGoERMiss
import ConLecheX86.F2.Prove.Walk.LiftGoERApp
import ConLecheX86.F2.Prove.Walk.LiftGoERLet
import ConLecheX86.F2.Prove.Walk.LiftGoERBin
import ConLecheX86.F2.Prove.Walk.LiftGoERLast
import ConLecheX86.F2.Prove.Walk.LiftGoEROut

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.LiftGoE
open ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftGo ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.LiftGo
open ConLecheX86.F2.Prove.Walk.LiftCode

variable [XHost]

/-- `lift_go_e` meets its contract at the reservation `dd`, given the walk below `dd`. -/
theorem liftGoE_meets_at {k : Nat} (hk : XInfixAt code k) {dd : Nat} (ih : Below dd) :
    (liftGoEC dd).Meets dd (Kraken.Labels.label! "lift_go_e") := by
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by omega) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    obtain ⟨hok, h32, hdec, hlen, hnw, hmemo, hst, hlim, hroom⟩ := id hargs
    have hx : Ctx dd x t := ⟨hok, h32, hdec, hnw, hlim, hroom, hal, hacc.1, hacc.2, hstk, hdd⟩
    have hw : WOK x x.ws := ⟨hlen, hmemo, hst, fun k _ _ => LiveKept.refl k x.gen x.ws⟩
    exact (cuts dd x R ra t).runs_label (fun
      | .entry => r_entry hk x R ra t hx hw
      | .bvar i => r_bvar hk x R ra t hx hw i
      | .miss => r_miss hk x R ra t hx hw
      | .app f a => r_app hk x R ra t hx hw ih f a
      | .appA f a ws => r_appA hk x R ra t hx f a ws
      | .bin ty => r_bin hk x R ra t hx hw ty
      | .lett ty v b => r_lett hk x R ra t hx hw ih ty v b
      | .letV ty v b ws => r_letV hk x R ra t hx ty v b ws
      | .proj sn i e => r_proj hk x R ra t hx hw sn i e
      | .last c ws => r_last hk x R ra t hx ih c ws
      | .out ws => r_out hk x R ra t hx ws) .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ hmem
  · exact Contract.Meets.of_large hdd _

/-- **`lift_go_e` meets `liftGoEC dd` at every reservation `dd`.** -/
theorem liftGoE_meets {k : Nat} (hk : XInfixAt code k) :
    ∀ dd, (liftGoEC dd).Meets dd (Kraken.Labels.label! "lift_go_e") := by
  intro dd
  induction dd using Nat.strongRecOn with
  | _ dd ih => exact liftGoE_meets_at hk ih

end ConLecheX86.F2.Prove.Walk.LiftGoE
