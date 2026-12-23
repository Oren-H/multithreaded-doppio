import ConLecheX86.Prove.F11.NestN.NctxPre

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open ConLecheX86.Prove.Exit (GiveUp GiveUpAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.Prove.F11.NestN.Nctx.Pf

open ConLecheX86.Prove.F11.Nest (NctxFix NsRO NsCells NsAcc)
open ConLecheX86.Prove.F11.G2 (ShapeIn ShapeLive ShapeHdr MsIn AlA allocIC FlA flagsAtG shMembers
  shCtors)
open ConLecheX86.Prove.F11.Leaf (LiveL LiveNm LiveLs PLvA paramLevelsG)
open ConLecheX86.Prove.F11.NestN.NctxCode (code b0 b1 b2)

variable [XHost]

set_option maxRecDepth 20000

local syntax "xdropRW " term : tactic
macro_rules
  | `(tactic| xdropRW $h) => `(tactic|
      (iterate 64 (first
        | done
        | with_reducible exact ConLecheX86.Prove.F7.any_frame $h
        | apply ConLecheX86.Prove.F7.any_absorb)); done)

local syntax "xdropBW " term : tactic
macro_rules
  | `(tactic| xdropBW $h) => `(tactic|
      (iterate 64 (first
        | done
        | exact ConLecheX86.Prove.F7.any_frame $h
        | apply ConLecheX86.Prove.F7.any_absorb)); done)

local syntax "xdropW " term : tactic
macro_rules
  | `(tactic| xdropW $h) => `(tactic| first | xdropRW $h | xdropBW $h)

section Regions

variable (T : TierI)

end Regions

end ConLecheX86.Prove.F11.NestN.Nctx.Pf
