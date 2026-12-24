import ConLecheX86.F2.Prove.F11.Iota.AnnEq
import ConLecheX86Text.F2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm

namespace ConLecheX86.F2.Prove.F11.Iota.AnnEq

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota
variable [XHost] (V : ConLecheX86.F2.Prove.F7.KView)

theorem code_eq_text2 : ConLecheX86.F2.Prove.F11.Iota.AnnEq.code = ConLecheX86.Text.F2.fn.ib_ann_eq := by rfl

/-- **`ib_ann_eq` meets its contract.** The code the reader reads from the pinned text of `ib_ann_eq`, placed anywhere in any host program, meets `annEqC V nd n` (M4b's
`annEq fe F s c` at any instance `I` with `ILaw I`), given `ib_lvl_eq` meets `lvlEqC V n`, `ib_ann_ident` meets
`annIdentC V nd n`, and the four annotation names are store hits with their handles in the H slots 61..64
(`HNames V`). -/
theorem ib_ann_eq_meets [I : IndCtx RState] (hI : ILaw I) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_ann_eq k) (nd n : Nat) (hH : HNames V)
    (hlv : (lvlEqC V n).Meets 0 (Kraken.Labels.label! "ib_lvl_eq"))
    (hai : (annIdentC V nd n).Meets 0 (Kraken.Labels.label! "ib_ann_ident")) :
    (annEqC V nd n).Meets 0 (Kraken.Labels.label! "ib_ann_eq") :=
  annEq_meets_code V hI hH (code_eq_text2 ▸ hk) nd n hlv hai

end ConLecheX86.F2.Prove.F11.Iota.AnnEq
