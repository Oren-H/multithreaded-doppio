import ConLecheX86.Compose.HostOf
import ConLecheX86.Prove.Cap16.ZeroSide.Words
import ConLecheX86.F2.Prove.Walk.WkCode
import ConLecheX86.F2.Prove.Walk.WkDeepCode
import ConLecheX86.F2.Prove.Walk.WasCode
import ConLecheX86.F2.Prove.Walk.WkBackCode
import ConLecheX86.F2.Prove.Walk.SpineCode
import ConLecheX86.F2.Prove.Walk.WnCode
import ConLecheX86.F2.Prove.Walk.BwClear
import ConLecheX86.F2.Prove.Walk.AbsGnCode
import ConLecheX86.F2.Prove.Walk.AbsGnHCode
import ConLecheX86.F2.Prove.Walk.WalksBCode
import ConLecheX86.Compose.Placed3.Base
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Supply.ZeroWords

variable [XHost]

class ZeroOK : Prop where
  out : ConLecheX86.Prove.Cap16.ZeroSide.zwC.Meets 0 (Kraken.Labels.label! "cap_zero_words")
  keep : ∃ k, XInfixAt ConLecheX86.F2.Prove.Walk.WkCode.code_walk_keep k
  deep : ∃ k, XInfixAt ConLecheX86.F2.Prove.Walk.WkDeepCode.code_walk_deep k
  spine : ∃ k, XInfixAt ConLecheX86.F2.Prove.Walk.SpineCode.code_inst_rev_q k
  was : ∃ k, XInfixAt ConLecheX86.F2.Prove.Walk.WasCode.code_walk_was k
  back : ∃ k, XInfixAt ConLecheX86.F2.Prove.Walk.WkBackCode.code_wk_back k
  nclear : ∃ k, XInfixAt ConLecheX86.F2.Prove.Walk.WnCode.code_inst_rev_n_clear k
  bw : ∃ k, XInfixAt ConLecheX86.F2.Prove.Walk.Wn.Key.code_bw_clear k
  gn : ∃ k, XInfixAt ConLecheX86.F2.Prove.Walk.AbsGnCode.code_gn k
  gnh : ∃ k, XInfixAt ConLecheX86.F2.Prove.Walk.AbsGnHCode.code_gnh k
  walksB : ∃ k, XInfixAt ConLecheX86.F2.Prove.Walk.WalksBCode.code_walks_b k
  wrap : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")

end ConLecheX86.F2.Compose.Supply.ZeroWords
