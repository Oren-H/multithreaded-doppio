import ConLecheX86.Prove.F7.UnfoldDefC
import ConLecheX86.M3b.Runs

open Kraken.X64

open ConLeche
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link

namespace ConLecheX86.Prove.F7.UnfoldDef

variable {fe : EnvV}

theorem appFn_ok {x h : Handle} {σ : RState} (h1 : Red.appFnS σ.store x = some h) :
    Red.appFn x σ = .ok (h, σ) := by
  unfold Red.appFn Red.readS
  rm_simp [h1]

theorem appArgs_ok {x : Handle} {args : List Handle} {σ : RState} (h1 : Red.appArgsAccS σ.store x [] = some args) :
    Red.appArgs x σ = .ok (args, σ) := by
  unfold Red.appArgs Red.readS
  rm_simp [h1]

end ConLecheX86.Prove.F7.UnfoldDef
