import ConLecheX86.F2.Prove.Kept.FreshMeets
import ConLecheX86Text.Version26

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.Kept.Fresh (kfB0 freshStore freshStore_phase freshStore_bound split16 crGo_root viewE_of_decodeE nodes_of_viewE any_absorb wpS_open1)

namespace ConLecheX86.F2.Prove.Kept.Fresh

theorem kfCode_eq_f2 : kfCode = ConLecheX86.Text.Version26.fn.kr_fresh := by rfl

variable [XHost]

theorem kr_fresh_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.kr_fresh k)
    (hc : resWalkC.Meets 0 (Kraken.Labels.label! "res_walk")) :
    freshC.Meets 16 (Kraken.Labels.label! "kr_fresh") :=
  fresh_meets_code (kfCode_eq_f2 ▸ hk) hc

end ConLecheX86.F2.Prove.Kept.Fresh
