import ConLecheX86.Prove.Pins.ReadSpec
import Kraken.X64.Parser
import ConLecheX86Text.Pins1b
import ConLecheX86.Prove.Pins.StrSpec
import ConLecheX86.Prove.Pins.RefSpec
import ConLecheX86.Prove.Pins.MkWhole
import ConLecheX86.Prove.Store.MkApp

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Pins.Entry.ArmStr

open ConLecheX86.Prove.Pins ConLecheX86.Prove.F1 ConLecheX86.Prove.Pins.Entry

variable [XHost]

/-! ## The frame across a call -/

/-! ## WP helpers -/

/-! ## The line and the M6 reader -/

section
omit [XHost]

end

end ConLecheX86.Prove.Pins.Entry.ArmStr

namespace ConLecheX86.Prove.Pins.Entry

open ConLecheX86.Prove.Pins ConLecheX86.Prove.F1 ConLecheX86.Prove.Pins.Entry.ArmStr

variable [XHost]

/-! ## The lstr arm -/

/-! ## The ns arm -/

end ConLecheX86.Prove.Pins.Entry
