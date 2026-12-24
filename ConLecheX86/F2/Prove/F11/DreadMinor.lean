import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.F11.DreadMinorL
import ConLecheX86.F2.Prove.F11.DreadMinorN
import ConLecheX86.F2.Prove.F11.ClassOfMotiveVar
import ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor
import ConLecheX86.F2.Prove.F11.Code.IbClassReadMinorText
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Store (StoreImg2 StoreImgOK2 ArenaOK2 pack HotCells StoreCells2 FieldsOK2)
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s ihWords SlotFits)

namespace ConLecheX86.F2.Prove.F11.Dread.MinorP
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dread
open ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor (code code_eq_text)
open ConLecheX86.Prove.F11.ClassOfMotiveVar (comvC optReg Untouched)

variable (T : TierI) [XHost]

/-- **`ib_class_read_minor` meets its contract** on every host that holds the file's code, at every placement
`k`, whenever `ib_open_pis` meets `openPisC T no` and `ib_alloc` meets `ibAllocC` (`no + 96 ≤ nd`). -/
theorem minor_meets_code {k : Nat} (hk : XInfixAt code k) {no nd : Nat} (hnd : no + 96 ≤ nd)
    (hop : (openPisC T no).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) :
    (minorC T nd).Meets 0 (Kraken.Labels.label! "ib_class_read_minor") := by
  have hnd' : 96 ≤ nd := by omega
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T nd x R ra t).runs_label
    (fun
      | .entry => r_entry T hk nd hnd' x R ra t
      | .cnt h kc => r_cnt T hk hnd hop x R ra t h kc
      | .hd1 g h => r_hd1 T hk nd hnd' x R ra t g h
      | .hd2 g c h => r_hd2 T hk nd hnd' hal0 x R ra t g c h
      | .ih g c cn kk => r_ih T hk nd hnd' x R ra t g c cn kk
      | .pr g c cn kk h => r_pr T hk nd hnd' x R ra t g c cn kk h
      | .h3 g c cn kk h => r_h3 T hk nd hnd' x R ra t g c cn kk h
      | .h4 g c cn kk h => r_h4 T hk nd hnd' x R ra t g c cn kk h
      | .none σ' x' φ' top => r_none T hk nd hnd' x R ra t σ' x' φ' top
      | .ret v σ' x' φ' rt' => r_ret T hk nd hnd' x R ra t v σ' x' φ' rt')
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, rfl, rfl, rfl, rfl, rfl, rfl,
      hargs, hacc⟩ hmem

/-- **`ib_class_read_minor` meets `minorC T nd` (THE RESULT).** The code the reader reads from the pinned text of
`ib_class_read_minor.s`, placed anywhere in any host program, meets `minorC T nd`
whenever `ib_open_pis` meets `openPisC T no` and `ib_alloc` meets `ibAllocC` (`no + 96 ≤ nd`): for every model state
the bytes stand for, the call returns with M4b's `classReadMinor nP motPos d dom` run from that state (on `some` the
SLOT at `r9` and the ih pairs in the room's new bytes), or ends at a give-up. -/
theorem minor_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.ib_class_read_minor k)
    {no nd : Nat} (hnd : no + 96 ≤ nd)
    (hop : (openPisC T no).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) :
    (minorC T nd).Meets 0 (Kraken.Labels.label! "ib_class_read_minor") :=
  minor_meets_code T (code_eq_text ▸ hk) hnd hop hal0

end ConLecheX86.F2.Prove.F11.Dread.MinorP
