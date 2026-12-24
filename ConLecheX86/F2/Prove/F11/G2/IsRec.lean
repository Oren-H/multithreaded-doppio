import ConLecheX86.F2.Prove.F11.G2.IsRecR0
import ConLecheX86.F2.Prove.F11.G2.IsRecR1
import ConLecheX86.F2.Prove.F11.G2.IsRecR2
import ConLecheX86.F2.Prove.F11.G2.IsRecR3
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.G2.IsRecCutsText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G2.IsRec
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.G2.IsRec

open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Leaf

variable [XHost] (T : TierI)

/-- **`ib_is_rec` meets its contract** on every host that holds the file's code, at every placement `k`, whenever
the code at `ib_mentions_any` meets `mentionsAnyG T nd` with `nd + 8 ≤ cStackSlack`. -/
theorem isRec_meets_code {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : nd + 8 ≤ cStackSlack)
    (hma : (mentionsAnyG T nd).Meets 0 (Kraken.Labels.label! "ib_mentions_any")) :
    (isRecC T).Meets 0 (Kraken.Labels.label! "ib_is_rec") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T x R ra t).runs_label
    (fun
      | .entry => r_entry_pf T hk x R ra t
      | .fill g j => r_fill_pf T hk x R ra t g j
      | .mem g i => r_mem_pf T hk x R ra t g i
      | .ctor g i j e => r_ctor_pf T hk x R ra t g i j e
      | .pi g i j f n e => r_pi_pf T hk nd hnd hma x R ra t g i j f n e)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem ib_is_rec_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_is_rec k) (nd : Nat)
    (hnd : nd + 8 ≤ cStackSlack)
    (hma : (mentionsAnyG T nd).Meets 0 (Kraken.Labels.label! "ib_mentions_any")) :
    (isRecC T).Meets 0 (Kraken.Labels.label! "ib_is_rec") :=
  isRec_meets_code T (code_eq_text ▸ hk) nd hnd hma

end ConLecheX86.F2.Prove.F11.G2.IsRec
