import ConLecheX86.F2.Prove.F11.G4.P2IhParts
import ConLecheX86.F2.Prove.F11.G4.PiecesCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P2.IhParts

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P2
open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11.G4.P2
open ConLecheX86.F2.Prove.F11.G4.PiecesCode (code code_eq_text)
open ConLecheX86.F2.Prove.F5.Spine (spineLenC2 spineFillC2 SpArgs FillArgs)
variable [XHost] (T : TierI)

theorem ib_gen_ih_parts_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_gen_pieces k)
    (nd : Nat)
    (hop : (openPisIC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hsl : spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsf : spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill")) :
    (ihPartsIC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_ih_parts") :=
  ih_parts_meets_code T (code_eq_text ▸ hk) nd hop hsl hal0 hsf

end ConLecheX86.F2.Prove.F11.G4.P2.IhParts
