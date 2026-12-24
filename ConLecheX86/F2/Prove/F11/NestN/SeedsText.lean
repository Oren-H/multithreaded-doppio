import ConLecheX86.F2.Prove.F11.NestN.Seeds
import ConLecheX86.F2.Prove.F11.NestN.SeedsCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.NestN.Seeds

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.NestN
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Nest (NctxFix NsCells NsAcc nsOutR roomSpan_join roomSpan_of_mem KeyRO KeyPRO ProgRO HolesNRO)
open ConLecheX86.F2.Prove.F11.NestN.SeedsCode (code code_eq_text)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)
variable [XHost] (T : TierI)

theorem ib_nest_seeds_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_seeds k)
    (n1 n2 n3 : Nat) (hn1 : n1 + 64 ≤ cStackSlack) (hn2 : n2 + 64 ≤ cStackSlack) (hn3 : n3 + 64 ≤ cStackSlack)
    (hwf : (walkFuelK T n1).Meets 0 (Kraken.Labels.label! "ib_walk_fuel"))
    (hit : ∀ mode, (F2.Prove.F11.Nest.instTypeKC T mode n2).Meets 0 (Kraken.Labels.label! "ib_nest_inst_type"))
    (hck : (ConLecheX86.F2.Prove.F11.Nest.nckC T n3).Meets 0 (Kraken.Labels.label! "ib_nest_cont_key")) :
    (F2.Prove.F11.Nest.seedsKC T).Meets 0 (Kraken.Labels.label! "ib_nest_seeds") :=
  seeds_meets_code T (code_eq_text ▸ hk) n1 n2 n3 hn1 hn2 hn3 hwf hit hck

end ConLecheX86.F2.Prove.F11.NestN.Seeds
