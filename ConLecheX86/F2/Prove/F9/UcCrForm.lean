import ConLecheX86.M4a.Names
import ConLecheX86.M4a.ResWalk
import Kraken.X64.Parser
import X86WP.Core
import AsmRead
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.F9.LpSpec
import ConLecheX86.Prove.Env.Contracts
import ConLecheX86.Prove.Walk.Memo
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store X86WP.Heap X86WP.Mech X86WP.Loop ConLecheX86.Prove.Walk
open ConLecheX86.Prove.Env
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F9.Uc.CrForm

open_if_ns ConLecheX86.Prove.F9.Uc.CrForm

export ConLecheX86.F2.Prove.F9.Cr (findB allF litN litS CArgs baseW FindCells NamesCells HNames HWk crNamesC
  TopCells crTopC crNamesX crTopX)

variable [XHost]

abbrev crTopXE : Contract CArgs := crTopX

end ConLecheX86.F2.Prove.F9.Uc.CrForm
