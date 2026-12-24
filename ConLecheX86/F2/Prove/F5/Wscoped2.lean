import ConLecheX86Text.Version29
import ConLecheX86.F2.Prove.F5.Wscoped2RLoop
import ConLecheX86.F2.Prove.F5.Wscoped2RArms
import ConLecheX86.F2.Prove.F5.Wscoped2ROut
import ConLecheX86.F2.Prove.F5.Wscoped2Go
import ConLecheX86.F2.Prove.F5.Wscoped2Top
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F5.Wscoped
import ConLecheX86.F2.Prove.F5.Wscoped2C
import ConLecheX86.F2.Prove.F5.Wscoped2Code
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F5.Wscoped2CodeText
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F5.Wscoped2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5 ConLecheX86.Prove.F5.Wscoped2

variable [XHost]

/-- The two regions before the frame, for every bound. -/
theorem top_regions {k : Nat} (n : Nat) : TopRegions k n := by
  intro hk x R ra t i hi
  cases i with
  | entry => exact r_entry hk n x R ra t
  | loop c cur => exact r_loop hk n x R ra t c cur
  | _ => simp [Cut.isTop] at hi

/-- The seven regions after the miss, for every bound. -/
theorem other_regions {k : Nat} (n : Nat) : OtherRegions k n := by
  intro hk ih x R ra t i hi
  cases i with
  | miss c cur => exact r_miss hk n x R ra t c cur
  | two c cur f a ws1 => exact r_two hk n ih x R ra t c cur f a ws1
  | lett c cur ty v b ws1 => exact r_lett hk n ih x R ra t c cur ty v b ws1
  | letV c cur ty v b ws1 => exact r_letV hk n ih x R ra t c cur ty v b ws1
  | last c cur lc ws1 => exact r_last hk n ih x R ra t c cur lc ws1
  | out1 c cur ws1 => exact r_out1 hk n x R ra t c cur ws1
  | out0 c cur ws1 => exact r_out0 hk n x R ra t c cur ws1
  | _ => simp [Cut.isTop] at hi

/-- **`wscoped_go` meets `wscopedGoC`** at reservation 0, on the block form of the code. -/
theorem wscoped_go_meets_code {k : Nat} (hk : XInfixAt code k) :
    wscopedGoC.Meets 0 (Kraken.Labels.label! "wscoped_go") :=
  wscoped_go_meets_of hk top_regions other_regions

/-- **`wscoped` meets `wscoped2C`** at reservation 0, on the block form of the code, when `walk_wrap` meets
`wrapC` at 0. -/
theorem wscoped2_meets_code {k : Nat} (hk : XInfixAt code k)
    (hwrap : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    wscoped2C.Meets 0 (Kraken.Labels.label! "wscoped") :=
  wscoped2_meets_of hk (wscoped_go_meets_code hk) hwrap

/-- **`wscoped` on text set WSC2**, in the stated form: `walk_wrap`'s contract is the callee's, a hypothesis. -/
theorem wscoped2_meets_text {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.wscoped k)
    (hwr : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    wscoped2C.Meets 0 (Kraken.Labels.label! "wscoped") :=
  wscoped2_meets_code (code_eq_text ▸ hk) hwr

end ConLecheX86.F2.Prove.F5.Wscoped2
