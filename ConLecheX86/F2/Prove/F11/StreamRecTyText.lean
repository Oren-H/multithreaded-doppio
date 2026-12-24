import ConLecheX86.F2.Prove.F11.StreamRecTy
import ConLecheX86.F2.Prove.F11.StreamRecTyCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.StreamRecTy

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.StreamRecTyCode (code code_eq_text)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

section Result

variable [XHost] (T : TierI)

/-- **`ib_rec_ty_check` meets its contract (THE RESULT).** The code of `ib_rec_ty_check` read from the pinned text, placed anywhere in any host program, meets `recTyIC T nd` whenever the code at
`ib_stream_pre`, `infer`, `ensure_sort`, `ib_open_pis` and `defeq` meets those functions' contracts and `nd` covers
the stack the callees need below the frame (`hnd`): the call returns with M4b's `recTyCheck mode fe lps n s g` run
from the state the bytes stand for (the room's bytes from the entry's top to the new top given back as `memRegion`),
or ends at a give-up. -/
theorem ib_rec_ty_check_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.ib_rec_ty_check k)
    (np ne no nd : Nat)
    (hP : (streamPreIC T np).Meets 0 (Kraken.Labels.label! "ib_stream_pre"))
    (hI : (inferC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hE : (ensureSortKC T ne).Meets 0 (Kraken.Labels.label! "ensure_sort"))
    (hO : (openPisIC T no).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hD : (defeqC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "defeq"))
    (hnd : 64 + np ≤ nd ∧ 64 + ne ≤ nd ∧ 64 + no ≤ nd) :
    (recTyIC T nd).Meets 0 (Kraken.Labels.label! "ib_rec_ty_check") :=
  rec_ty_meets_code T (code_eq_text ▸ hk) np ne no nd hP hI hE hO hD hnd

end Result

end ConLecheX86.F2.Prove.F11.StreamRecTy
