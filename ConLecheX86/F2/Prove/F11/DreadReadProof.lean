import ConLecheX86.F2.Prove.F11.DreadReadREntry
import ConLecheX86.F2.Prove.F11.DreadReadRN
import ConLecheX86.F2.Prove.F11.DreadReadRLoop
import ConLecheX86.F2.Prove.F11.DreadReadRHd
import ConLecheX86.F2.Prove.F11.DreadReadRNone
import ConLecheX86.F2.Prove.F11.ClassOfMotiveVar
import ConLecheX86.F2.Prove.F11.Code.IbClassRead
import ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor
import ConLecheX86.F2.Prove.F11.DreadCallees
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.Code.IbClassReadText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Dread.ReadProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dread
open ConLecheX86.F2.Prove.F11.Code.IbClassRead (code code_eq_text)

variable (T : TierI) [XHost]

/-- **`ib_class_read`'s blocks meet `readC T nd`** at every placement `k`, relative to the four callees. -/
theorem read_meets_code {k : Nat} (hk : XInfixAt code k) {no ns nd : Nat} (hno : no + 112 ≤ nd)
    (hns : ns + 112 ≤ nd)
    (hop : (openPisC T no).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hsl : (slotsC T ns).Meets 0 (Kraken.Labels.label! "ib_class_read_slots"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hcv : ConLecheX86.Prove.F11.ClassOfMotiveVar.comvC.Meets 0
      (Kraken.Labels.label! "ib_class_of_motive_var")) :
    (readC T nd).Meets 0 (Kraken.Labels.label! "ib_class_read") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal', hdf, _⟩ := hcall
  exact (cuts T nd x R ra t).runs_label
    (fun
      | .entry => r_entry T hk hno hop x R ra t
      | .n rc0 rs σ1 x1 φ1 rt1 fvs body => r_n T hk hns hsl hal x R ra t rc0 rs σ1 x1 φ1 rt1 fvs body
      | .loop L cs σj xj φj rtj => r_loop T hk hno hop x R ra t L cs σj xj φj rtj
      | .hd L cs σj xj φj rtj h => r_hd T hk (by omega) hcv x R ra t L cs σj xj φj rtj h
      | .none σn xn φn rn => r_none T hk (by omega) x R ra t σn xn φn rn)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal', hargs, hacc, hargs⟩ hmem

/-- **`ib_class_read` meets its contract (THE RESULT; the type of `DreadStated.read_meets`).** The code the reader
reads from the pinned text `ib_class_read.s`, placed anywhere in any host program,
meets `readC T nd`: for every model state the bytes stand for (`KRep`) and every SHAPE header with its MS and RS
arrays as `ReadArgs.regs` reads them, the call returns with M4b's `classRead p fe p.nP p.recs` run from that state at
`T.I`, the RD's first 24 bytes and the room's new bytes as `readOut` says, or it ends at a give-up; relative to
`openPisC T no` at `ib_open_pis`, `slotsC T ns` at `ib_class_read_slots`, `ibAllocC` at `ib_alloc` and `comvC` at
`ib_class_of_motive_var`, with `no + 112 ≤ nd` and `ns + 112 ≤ nd`. -/
theorem ib_class_read_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_read k)
    {no ns nd : Nat} (hno : no + 112 ≤ nd) (hns : ns + 112 ≤ nd)
    (hop : (openPisC T no).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hsl : (slotsC T ns).Meets 0 (Kraken.Labels.label! "ib_class_read_slots"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hcv : ConLecheX86.Prove.F11.ClassOfMotiveVar.comvC.Meets 0
      (Kraken.Labels.label! "ib_class_of_motive_var")) :
    (readC T nd).Meets 0 (Kraken.Labels.label! "ib_class_read") :=
  read_meets_code T (code_eq_text ▸ hk) hno hns hop hsl hal hcv

end ConLecheX86.F2.Prove.F11.Dread.ReadProof
