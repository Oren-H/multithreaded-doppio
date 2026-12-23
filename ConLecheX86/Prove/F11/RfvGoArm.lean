import ConLecheX86.Prove.F11.RfvGoCuts
import ConLecheX86.Prove.Walk.LiftModel

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.F11.Rfv.GoM

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Replace ConLecheX86.Prove.F11.Rfv

/-- Close a branch whose taken condition (the last or the second last hypothesis) contradicts the tag fact. -/
macro "xtagno" hal:ident : tactic =>
  `(tactic| first
    | (rename_i hx; rw [$hal:ident] at hx; exact absurd hx (by decide))
    | (rename_i hx _; rw [$hal:ident] at hx; exact absurd hx (by decide)))

end ConLecheX86.Prove.F11.Rfv.GoM
