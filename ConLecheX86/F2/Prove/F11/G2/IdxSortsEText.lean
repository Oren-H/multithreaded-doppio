import ConLecheX86.F2.Prove.F11.G2.IdxSortsE
import ConLecheX86.F2.Prove.F11.G2.IdxSortsText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G2.IdxSorts

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2
open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11.Leaf
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

section ProofE

variable [XHost] (T : TierI)

/-- **`ib_check_idx_sorts` meets `idxKC`.** The code the reader reads from the pinned text of `ib_check_idx_sorts`, placed anywhere in any host program, meets `idxKC T nd` (`idxC T nd` with the exit fact
`x'.env = a.x.env`) whenever the code at `ib_open_pis` meets `openPisEC T nd` and the code at `ib_field_sorts` meets
`fieldSortsG T nd`. -/
theorem ib_check_idx_sorts_meetsKC {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_idx_sorts k)
    (nd : Nat)
    (hop : (openPisEC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hfs : (fieldSortsG T nd).Meets 0 (Kraken.Labels.label! "ib_field_sorts")) :
    (idxKC T nd).Meets 0 (Kraken.Labels.label! "ib_check_idx_sorts") :=
  idx_meets_codeK T (code_eq_text ▸ hk) nd hop hfs

/-- **`ib_check_idx_sorts` meets `idxEC`.** The code the reader reads from the pinned text of
`ib_check_idx_sorts`, placed anywhere in any host program, meets `idxEC T L nd` (`idxC T nd` with the
exit fact `EnvPfxKeep (L.img a.x.env) (L.img x'.env)`) whenever the code at `ib_open_pis` meets `openPisEC T nd` and
the code at `ib_field_sorts` meets `fieldSortsG T nd`. -/
theorem ib_check_idx_sorts_meetsE {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_idx_sorts k)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat)
    (hop : (openPisEC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hfs : (fieldSortsG T nd).Meets 0 (Kraken.Labels.label! "ib_field_sorts")) :
    (idxEC T L nd).Meets 0 (Kraken.Labels.label! "ib_check_idx_sorts") :=
  idx_meetsE_of_KC T L nd (ib_check_idx_sorts_meetsKC T hk nd hop hfs)

end ProofE

end ConLecheX86.F2.Prove.F11.G2.IdxSorts
