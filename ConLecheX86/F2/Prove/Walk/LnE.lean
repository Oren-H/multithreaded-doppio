import ConLecheX86.F2.Prove.Walk.LnEREntry
import ConLecheX86.F2.Prove.Walk.LnERMiss
import ConLecheX86.F2.Prove.Walk.LnERApp
import ConLecheX86.F2.Prove.Walk.LnERLet
import ConLecheX86.F2.Prove.Walk.LnERBin
import ConLecheX86.F2.Prove.Walk.LnERLast
import ConLecheX86.F2.Prove.Walk.LnEROut

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Ln.E
open ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftGo ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Ln
open ConLecheX86.F2.Prove.Walk.LnCode

variable [XHost]

theorem regions {k : Nat} (hk : XInfixAt code k) {dd : Nat} (ih : Below dd) (x : LnEArgs) (R : SepProp) (ra : Int64) (t : MachineData) (hx : Ctx dd x t) (hw : WOK x x.nst) :
    ∀ c, (cuts dd x R ra t).Region (LnEPost dd x R ra t) c
  | .bvar i => r_bvar hk x R ra t hx hw i
  | .miss => r_miss hk x R ra t hx hw
  | .app f a => r_app hk x R ra t hx hw ih f a
  | .appA f a nst => r_appA hk x R ra t hx f a nst
  | .bin ty => r_bin hk x R ra t hx hw ty
  | .lett ty v b => r_lett hk x R ra t hx hw ih ty v b
  | .letV ty v b nst => r_letV hk x R ra t hx ty v b nst
  | .proj sn i e => r_proj hk x R ra t hx hw sn i e
  | .last c nst => r_last hk x R ra t hx ih c nst
  | .out nst => r_out hk x R ra t hx nst

theorem lnGoE_meets_at {k : Nat} (hk : XInfixAt code k) (look : Wn.Key.KLookRuns) {dd : Nat} (ih : Below dd) :
    Whole.MeetsW (lnGoEC dd) (LnEWay dd) dd (Kraken.Labels.label! "lift_gn_e") := by
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    obtain ⟨hok, h32, hdec, hnw, hmemo, hlim, hroom, hdd32⟩ := id hargs
    have hx : Ctx dd x t := ⟨hok, h32, hdec, hnw, hlim, hroom, hdd32, hal, hacc.1, hacc.2, hstk, hdd⟩
    have hw : WOK x x.nst := ⟨hmemo⟩
    exact (fcuts dd x R ra t).runs_label (fun
      | .entry => r_entry hk x R ra t hx hw
          (fun i s m hp hm => (cuts dd x R ra t).runs_label (regions hk ih x R ra t hx hw) (.bvar i) rfl hp hm)
          (fun i hi s m hp hm => Runs.mono ((cuts dd (x.withPl i x.nst.wk) R ra t).runs_label (regions hk ih _ R ra t (hx.withPl hi _) ⟨hmemo⟩) .miss rfl hp hm) fun _ h => outcome_withPl rfl h)
      | .over => r_over hk look x R ra t hx hw
          (fun w i hmk hi hw' s m hp hm => Runs.mono ((cuts dd (x.withPl i w) R ra t).runs_label (regions hk ih _ R ra t (hx.withPl hi w) hw') .miss rfl hp hm) fun _ h => outcome_withPl hmk h)) .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ hmem
  · exact Whole.MeetsW.of_large hdd _

theorem lnGoE_meets {k : Nat} (hk : XInfixAt code k) (look : Wn.Key.KLookRuns) :
    ∀ dd, Whole.MeetsW (lnGoEC dd) (LnEWay dd) dd (Kraken.Labels.label! "lift_gn_e") := by
  intro dd
  induction dd using Nat.strongRecOn with
  | _ dd ih => exact lnGoE_meets_at hk look ih

end ConLecheX86.F2.Prove.Walk.Ln.E
