import ConLecheX86.Prove.F10.HoistSpecC16

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.Prove.F1 (GiveUpAt)
open ConLecheX86.Prove.F10.Prep

namespace ConLecheX86.Prove.F10.PrepTwinC16

variable [XHost]

def hiKeep16 : HoistC16.HImg → HoistC16.HImg → Prop :=
  fun hi hi' => hi'.hb = hi.hb ∧ hi'.area.length = hi.area.length ∧ hi'.hx = hi.hx

end ConLecheX86.Prove.F10.PrepTwinC16
