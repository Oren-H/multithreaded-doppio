import ConLecheX86.F2.Prove.F9.PinsC.DmCertGuard
import ConLecheX86.F2.Prove.F9.PinsC.PinTermGuardText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (stack_split frame32 wpS_open1 giveUpAt_of)
open ConLecheX86.Prove.F9 (words32RO_splitB)

namespace ConLecheX86.F2.Prove.F9.PinsC.DmCertGuard

export ConLecheX86.Prove.F9.PinsC.DmCertGuard (b0 b1 b2 b3 b4 code addr_swap add44 ult32 dcHyps_length dcHyps_getD dcHyps_mem)

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC
open ConLecheX86.F2.Prove.F9.PinsC.DmBase
open_if_ns ConLecheX86.F2.Prove.F9.PinsC

/-- The blocks above are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.dm_cert_guard := by rfl

variable [XHost]

theorem dm_cert_guard_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.dm_cert_guard k) (T : Tables2)
    (htg : (termGuardC T).Meets 0 (Kraken.Labels.label! "pin_term_guard"))
    (hcr : (crC T).Meets 0 (Kraken.Labels.label! "consts_resolve")) :
    (dmCertGuardC T).Meets 0 (Kraken.Labels.label! "dm_cert_guard") :=
  dmCertGuard_meets_code (code_eq_text ▸ hk) T htg hcr

end ConLecheX86.F2.Prove.F9.PinsC.DmCertGuard
