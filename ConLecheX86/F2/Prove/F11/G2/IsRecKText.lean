import ConLecheX86.F2.Prove.F11.G2.IsRecK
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

section JoinK

variable [XHost] (T : TierI)

theorem ib_is_rec_meetsK {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_is_rec k) (nd : Nat)
    (hnd : nd + 8 ≤ cStackSlack)
    (hma : (mentionsAnyG T nd).Meets 0 (Kraken.Labels.label! "ib_mentions_any")) :
    (ConLecheX86.F2.Prove.F11.G2.isRecKC T).Meets 0 (Kraken.Labels.label! "ib_is_rec") :=
  isRec_meets_codeK T (code_eq_text ▸ hk) nd hnd hma

end JoinK

end ConLecheX86.F2.Prove.F11.G2.IsRec
