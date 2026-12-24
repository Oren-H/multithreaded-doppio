import ConLecheX86.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.Infer.Entry
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Model2.Memo3

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche

set_option maxRecDepth 1000000

namespace ConLecheX86.F2.Compose.F7Edges10

open ConLecheX86.Compose.Bridge.Kept (xProbe xSlot xprobe_zero xSlot_zero)

variable [XHost]

/-! ## 1. `whnf → kr_x_get` -/

theorem whnf_kept (e : Bool) : (Slot.whnf).kept e = true := rfl

theorem whnf_getC_of_xGetK {V : ConLecheX86.F2.Prove.F7.KView} {ng : Nat}
    (h : (ConLecheX86.F2.Prove.F7.Infer.Entry.xGetK V xProbe ng).Meets 0 (Kraken.Labels.label! "kr_x_get")) :
    (ConLecheX86.F2.Prove.F7.Whnf.getC V (fun fe e => probeU fe e .whnf) ng).Meets 0
      (Kraken.Labels.label! "kr_x_get") :=
  ConLecheX86.F2.Prove.F7.Infer.Entry.rmC.pull V
    (fun h => (⟨h, 0⟩ : ConLecheX86.Prove.F7.Infer.Entry.HF))
    (fun _ _ _ hh => And.intro hh (by show 0 < 4; decide)) (fun b fe e => (xprobe_zero fe e b).symm) (fun _ _ _ hh => hh)
    (fun _ => rfl) (fun _ hh => hh) (Nat.le_refl _) h

/-! ## 2. `whnf → kr_x_put` -/

theorem whnf_putC_of_xPutK {V : ConLecheX86.F2.Prove.F7.KView} {L : Lim2} {np : Nat}
    (h : (ConLecheX86.F2.Prove.F7.Infer.Entry.xPutK V
      (fun fe e f h v => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L fe e (xSlot e f) h v) np).Meets 0
        (Kraken.Labels.label! "kr_x_put")) :
    (ConLecheX86.F2.Prove.F7.Whnf.putC V (fun fe e => putUMF2 L fe e .whnf) np).Meets 0
      (Kraken.Labels.label! "kr_x_put") :=
  ConLecheX86.F2.Prove.F7.Infer.Entry.rmC.pull V
    (fun p => (⟨p.h, 0, p.v⟩ : ConLecheX86.Prove.F7.Infer.Entry.HFV))
    (fun _ _ _ hh => And.intro hh (by show 0 < 4; decide))
    (fun b fe e => by
      show putUMF2 L fe e .whnf b.h b.v =
        ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L fe e (xSlot e 0) b.h b.v
      rw [xSlot_zero, ConLecheX86.F2.Prove.F7.Infer.Entry.putKept_of_kept (whnf_kept e)])
    (fun _ _ _ _ => trivial) (fun _ => rfl) (fun _ hh => hh) (Nat.le_refl _) h

end ConLecheX86.F2.Compose.F7Edges10
