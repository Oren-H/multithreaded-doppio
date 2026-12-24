import ConLecheX86Text.Version30
import ConLecheX86.Hand.Prove.Lpu.Ind
import ConLecheX86.Hand.Prove.Lpu.Entry
import ConLecheX86.Hand.Prove.Lpu.Miss
import ConLecheX86.Hand.Prove.Lpu.Scan
import ConLecheX86.Hand.Prove.Lpu.Down
import ConLecheX86.Hand.Prove.Lpu.C3
import ConLecheX86.Hand.Prove.Lpu.Loop
import ConLecheX86.Hand.Prove.Lpu.Mark
import ConLecheX86.Hand.Prove.Lpu.CodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Hand.Lp

namespace ConLecheX86.Hand.Prove.Lpu

open ConLecheX86.Hand.Prove.Lpu.Code

variable [XHost]

/-- **Every region of `ucuts`**, for a ghost whose calls (on handles below `x.h`) meet `lpu_go`'s and
`lpu_go_m`'s contracts below `x.h`. -/
theorem lpu_regions {k : Nat} (hk : XInfixAt codeL k) : URegions := by
  intro x R ra t hb hbm i
  match i with
  | .entry => exact r_entry hk x R ra t
  | .eset => exact r_eset hk x R ra t
  | .em => exact r_em hk x R ra t
  | .t => exact r_t hk x R ra t
  | .miss v => exact r_miss hk x R ra t v
  | .scan nm j => exact r_scan hk x R ra t nm j
  | .w1h v => exact r_w1h hk x hb R ra t v
  | .down v => exact r_down hk x hb R ra t v
  | .w1l v => exact r_w1l hk x hb R ra t v
  | .two v => exact r_two hk x hb R ra t v
  | .lett v => exact r_lett hk x hb R ra t v
  | .c3 v => exact r_c3 hk x hbm R ra t v
  | .lloop us j D dw ws => exact r_lloop hk x hb R ra t us j D dw ws
  | .k1 v D dw ws => exact r_k1 hk x hbm R ra t v D dw ws
  | .put v D dw ws => exact r_put hk x R ra t v D dw ws
  | .mark v D dw ws => exact r_mark hk x R ra t v D dw ws

/-- `lpu.s`'s code holds the three entries' regions. -/
theorem codeL_infix {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.lpu k) : XInfixAt codeL k := by
  rw [code_eq_text] at hk
  exact hk.append_left.append_left

/-- **`lpu_go` meets its contract.** -/
theorem lpu_go_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.lpu k) :
    lpuC.Meets 0 (Kraken.Labels.label! "lpu_go") :=
  lpu_go_of (lpu_regions (codeL_infix hk))

/-- **`lpu_go_set` meets its contract.** -/
theorem lpu_go_set_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.lpu k) :
    lpuSetC.Meets 0 (Kraken.Labels.label! "lpu_go_set") :=
  lpu_go_set_of (lpu_regions (codeL_infix hk))

/-- **`lpu_go_m` meets its contract.** -/
theorem lpu_go_m_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version30.fn.lpu k) :
    lpuMC.Meets 0 (Kraken.Labels.label! "lpu_go_m") :=
  lpu_go_m_of (lpu_regions (codeL_infix hk))

end ConLecheX86.Hand.Prove.Lpu
