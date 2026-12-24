import ConLecheX86.F2.Prove.F11.NestState.AcceptKeep
import ConLecheX86.F2.Prove.F11.NestState.KeyIn

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.NestSt.Accept

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.NestSt ConLecheX86.Prove.F11.NestSt.Accept
open ConLecheX86.Prove.F11.Nest (KeyRO KChain NsCells NsAcc NfsChain GrpRO)
variable (T : TierI) [XHost]

theorem ib_nest_accept_group_meets_keep {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_state k)
    (hki : keyInC.Meets 0 (Kraken.Labels.label! "ib_key_in"))
    (hia : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) :
    (acceptKC T).Meets 0 (Kraken.Labels.label! "ib_nest_accept_group") := by
  replace hk : XInfixAt ConLecheX86.Prove.F11.NestState.Code.code k := ConLecheX86.F2.Prove.F11.NestSt.code_eq_f2 ▸ hk
  rw [code_split] at hk
  exact accept_meets_keep_code T hk.append_right.append_left hki hia

end ConLecheX86.F2.Prove.F11.NestSt.Accept
