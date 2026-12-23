import ConLecheX86.F2.Prove.F11.NestState.AcceptEntry
import ConLecheX86.Prove.F11.NestState.AcceptLemmas
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor
import ConLecheX86.F2.Prove.F11.RappsCode
import ConLecheX86.F2.Prove.F11.RfvCode
import ConLecheX86.F2.Prove.F11.NestState.KeyIn
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.NestSt.Accept
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.NestSt ConLecheX86.Prove.F11.NestSt.Accept

open ConLecheX86.Prove.F11.NestState.Code

/-- The blocks of the file before `ib_nest_accept_group` (`ib_key_in`, `ib_nest_ds_closed`,
`ib_nest_walk_stack`). -/
def preCode : Program :=
  b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12

/-- The blocks after it (`ib_nest_ctor_nf`, `ib_nest_tbl`). -/
def postCode : Program := b17 ++ b18 ++ b19 ++ b20 ++ b21 ++ b22

theorem code_split : code = preCode ++ (acceptCode ++ postCode) := by
  simp only [code, preCode, acceptCode, postCode, List.append_assoc]

variable (T : TierI) [XHost]

end ConLecheX86.F2.Prove.F11.NestSt.Accept
