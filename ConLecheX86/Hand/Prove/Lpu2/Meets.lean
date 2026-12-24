import ConLecheX86Text.Version37
import ConLecheX86.Hand.Prove.Lpu2.Ind
import ConLecheX86.Hand.Prove.Lpu2.Entry
import ConLecheX86.Hand.Prove.Lpu2.Miss
import ConLecheX86.Hand.Prove.Lpu2.Scan
import ConLecheX86.Hand.Prove.Lpu2.Arms
import ConLecheX86.Hand.Prove.Lpu2.Last
import ConLecheX86.Hand.Prove.Lpu2.Loop
import ConLecheX86.Hand.Prove.Lpu2.CodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Lp

namespace ConLecheX86.Hand.Prove.Lpu2

open ConLecheX86.Hand.Prove.Lpu2.Code

variable [XHost]

/-- **Every region of `u2cuts`**, for a ghost whose calls (on handles below `x.h`) meet `lpu2_go`'s contract below
`x.h`. -/
theorem lpu2_regions {k : Nat} (hk : XInfixAt codeGo k) : U2Regions := by
  intro x R ra t hb i
  match i with
  | .entry => exact r_entry hk x R ra t
  | .miss v => exact r_miss hk x R ra t v
  | .scan nm j => exact r_scan hk x R ra t nm j
  | .scan2 nm j => exact r_scan2 hk x R ra t nm j
  | .c3 v => exact r_c3 hk x hb R ra t v
  | .two v => exact r_two hk x hb R ra t v
  | .lett v => exact r_lett hk x hb R ra t v
  | .last v pre c D2 dw2 ws2 => exact r_last hk x hb R ra t v pre c D2 dw2 ws2
  | .lloop us j D2 dw2 ws2 w0 w1 => exact r_lloop hk x hb R ra t us j D2 dw2 ws2 w0 w1
  | .mark v D2 dw2 ws2 => exact r_mark hk x R ra t v D2 dw2 ws2

/-- `lpu2.s`'s code holds `lpu2_go`'s regions. -/
theorem codeGo_infix {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.lpu2 k) : XInfixAt codeGo k := by
  rw [code_eq_text] at hk
  exact hk.append_left

/-- **`lpu2_go` meets its contract.** -/
theorem lpu2_go_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.lpu2 k) :
    lpu2C.Meets 0 (Kraken.Labels.label! "lpu2_go") :=
  lpu2_go_of (lpu2_regions (codeGo_infix hk))

end ConLecheX86.Hand.Prove.Lpu2
