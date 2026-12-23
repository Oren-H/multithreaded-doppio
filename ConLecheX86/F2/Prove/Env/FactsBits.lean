import ConLecheX86.F2.Prove.Env.FactsLemmas
import ConLecheX86.Prove.Env.FactsBits

open Kraken.X64

open ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Env.FactsOk

/-- A name's name word (unit `h + 4`) lies in the arena units, over `Nat` so that `omega` reads it. -/
theorem name_word_lt' {st : ConLecheX86.Model.Store} {img : StoreImg2} {h : Nat} {v : ConLecheX86.Model.NodeN}
    (hok : StoreImgOK2 st img) (hn : st.node? h = some (.n v)) : h + 5 < img.us.length :=
  ConLecheX86.F2.Prove.Env.name_word_lt hok hn

end ConLecheX86.F2.Prove.Env.FactsOk
