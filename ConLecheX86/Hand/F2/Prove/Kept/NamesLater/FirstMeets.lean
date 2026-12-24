import ConLecheX86.Hand.F2.Prove.Kept.NamesLater.FirstHead
import ConLecheX86.Hand.F2.Prove.Kept.NamesLater.FirstKeep
import ConLecheX86.Hand.F2.Prove.Kept.NamesLater.FirstTry
import ConLecheX86.Hand.F2.Prove.Kept.NamesLater.FirstGo
import ConLecheX86.Hand.F2.Prove.Kept.NamesLater.FirstLate
import ConLecheX86.Hand.F2.Prove.Kept.NamesLater.Replay

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Walk.Wrap (wrapC)
open ConLecheX86.Hand.Prove.Lpu (lpuSetC)
open ConLecheX86.Hand.Prove.Lpu2 (lpu2C)
open ConLecheX86.Hand.Prove.Lpu2.Top (firstC)

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesLater

variable [XHost]

/-- **`names_first` meets `firstC`** at every placement of its two routines' code. -/
theorem names_first_meets_code {k kr : Nat} (hk : XInfixAt firstCode k) (hkr : XInfixAt replayCode kr) (hw : wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (hlp : ∀ ans, (LpMark.lpMarkC ans).Meets 0 (Kraken.Labels.label! "lp_mark")) (hset : lpuSetC.Meets 0 (Kraken.Labels.label! "lpu_go_set"))
    (hsub : ConLecheX86.Hand.Prove.Lpu.Sub.lpuSubsetC.Meets 0 (Kraken.Labels.label! "lpu_subset")) (hgo2 : lpu2C.Meets 0 (Kraken.Labels.label! "lpu2_go")) :
    firstC.Meets 0 (Kraken.Labels.label! "names_first") := by
  have hrep := names_replay_meets hkr hset hgo2
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (fcuts x R ra t).runs_label (fun i => match i with
    | .entry => f_entry hk hsub x R ra t
    | .try => f_try hk hw x R ra t
    | .go g aws => f_go hk hlp x R ra t g aws
    | .keep g aws v => f_keep hk x R ra t g aws v
    | .late g aws v => f_late hk hrep x R ra t g aws v)
    .entry rfl ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hal, hstk.ret (by decide)⟩ hmem

end ConLecheX86.Hand.F2.Prove.Kept.NamesLater
