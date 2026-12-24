import ConLecheX86.F2.Prove.F11.G4T.K53EErase
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53Text

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.G4T.K53Erase

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4T
open_if_ns ConLecheX86.Prove.F11.G4T.K53Erase
open ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53
variable (T : TierI) [XHost]

theorem ib_target_k53_erase_meetsE {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_target_k53 k)
    {nd ndr : Nat} (hnd : 80 + ndr ≤ nd)
    (ha : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hr : (replaceEraseK T ndr).Meets 0 (Kraken.Labels.label! "ib_replace_fvars")) :
    (eraseEC T nd).Meets 0 (Kraken.Labels.label! "ib_target_k53_erase") := by
  have h := code_eq_text ▸ hk
  rw [code_split] at h
  exact erase_meets_codeE T h.append_right.append_left hnd ha hr

end ConLecheX86.F2.Prove.F11.G4T.K53Erase
