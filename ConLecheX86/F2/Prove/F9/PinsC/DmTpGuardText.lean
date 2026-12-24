import ConLecheX86.F2.Prove.F9.PinsC.DmTpGuard
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (stack_split frame32 wpS_open1 giveUpAt_of)
open ConLecheX86.WordArrays (wordsRO_splitB)

namespace ConLecheX86.F2.Prove.F9.PinsC.DmTpGuard

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC
open ConLecheX86.F2.Prove.F9.PinsC.DmBase
open_if_ns ConLecheX86.F2.Prove.F9.PinsC
open ConLecheX86.Prove.F9.PinsC.PinTermGuard (hi_toNat b8_toNat hi_ne_sat hi_zero hi_ne_zero b8_zero b8_one)
open ConLecheX86.F2.Prove.F9.PinsC.PinTermGuard (hdr_fields lo_hdrAt)

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.dm_tp_guard := by rfl

variable [XHost]

theorem dm_tp_guard_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.dm_tp_guard k) (T : Tables2)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hcr : (crC T).Meets 0 (Kraken.Labels.label! "consts_resolve")) :
    (dmTpGuardC T).Meets 0 (Kraken.Labels.label! "dm_tp_guard") :=
  dmTpGuard_meets_code (code_eq_text ▸ hk) T hef hcr

end ConLecheX86.F2.Prove.F9.PinsC.DmTpGuard
