import Lean

open Lean Elab Command

syntax (name := openIfNs) "open_if_ns" (ppSpace ident)+ : command

@[command_elab openIfNs] def elabOpenIfNs : CommandElab := fun stx => do
  for id in stx[1].getArgs do
    if (← getEnv).isNamespace id.getId then
      elabCommand (← `(open $(⟨id⟩):ident))
