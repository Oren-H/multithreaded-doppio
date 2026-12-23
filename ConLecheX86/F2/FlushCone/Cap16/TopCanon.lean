import ConLecheX86.FlushCone.Cap16.TopCanon
import ConLecheX86.F2.Flush.PromoteGo2
import ConLecheX86.F2.Store.Store2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Link

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.Cap16.TopCanon74

theorem promoted_canon {src st1 st1' st2 : Store} {sb h h1 h2 : Handle} {v : Node}
    (hwf0 : src.WF2) (hn : src.node? h = some v) (hx : Store.Ext st1 st1')
    (ha1 : ConLecheX86.Cap16.denoteAgree src st1 h h1)
    (hp : ConLecheX86.F2.Prove.Cap16.Promoted src st1' st2 sb h h2) : h1 = h2 :=
  ConLecheX86.Prove.Cap16.TopCanon74.agree_canon hwf0.toWF hn hp.wf.toWF (hx.trans hp.ext) ha1 hp.agree

end ConLecheX86.F2.Prove.Cap16.TopCanon74
