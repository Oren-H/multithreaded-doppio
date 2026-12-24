import ConLecheX86.F2.Prove.F9.PinListOk
import ConLecheX86.Prove.F9.PinListSpecText
import ConLecheX86.Prove.F9.LpsNodupText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open_if_ns ConLecheX86.Model.Builtin
open ConLecheX86.Model.Parse ConLecheX86.Link
open ConLecheX86.Prove.Store (StoreImg2 StoreImgOK2 HotCells HotCellsApp2 ArenaOK2 StoreCells2 HotCellsLam2 HotCellsPi2)
open ConLecheX86.Prove.F9.Pin
open_if_ns ConLecheX86.Prove.F9.PinsB
open ConLecheX86.Prove.F1.Decl
open_if_ns ConLecheX86.F2.Prove.F9.PinsB
open ConLecheX86.Prove.F9.PinLinkOk (LAt HAt DispForm)
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F9.Exh (exh)

namespace ConLecheX86.F2.Prove.F9.PinList

open_if_ns ConLecheX86.Prove.F9.PinList
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinList
variable [XHost]

/-- **`pin_list_ok` meets the X form of `pinListC`**, from PASS 2's theorem
(`h2`), `pin_eqe`'s X form and `lps_nodup`'s text. -/
theorem pin_list_ok_meetsX_of {k k' : Nat} (hk : XInfixAt ConLecheX86.Text.F9A2.fn.pin_list_ok k)
    (hN : XInfixAt ConLecheX86.Text.F9A2.fn.lps_nodup k')
    (hE : (exh ConLecheX86.F2.Prove.F9.PinEq.eqeC).Meets 0 (Kraken.Labels.label! "pin_eqe"))
    (h2 : ∀ x R ra t, Pass2Runs x R ra t) (hrl : ∀ x R ra t, RlRuns x R ra t) :
    pinListX.Meets 0 (Kraken.Labels.label! "pin_list_ok") :=
  pin_list_ok_meetsX_code (X86WP.infix_append_left (code_in_text ▸ hk)) (LpsNodup.lps_nodup_meets hN) hE h2 hrl

end ConLecheX86.F2.Prove.F9.PinList
