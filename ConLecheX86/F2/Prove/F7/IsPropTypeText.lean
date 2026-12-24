import ConLecheX86.F2.Prove.F7.IsPropType
import ConLecheX86.F2.Prove.F7.G7aText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.IsPropType

open_if_ns ConLecheX86.Prove
variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-- **`is_prop_type` meets its contract.** The code the reader reads from the pinned text of `is_prop_type`, placed anywhere in any host program, meets `isPropC V K n` whenever the knot's entries meet theirs at rank `n`, `lvl_equiv` meets its contract and
`BI_LZERO` holds the handle of `Level.zero`: for every model state the bytes stand for (`KRep`), every live
expression handle `T` in `rdi` and depth `d` in `rsi`, the call returns `rax` = the value of
`isPropTypeH fe eager (K fe n eager) d T` with the new state's image in memory, or ends at a give-up. -/
theorem is_prop_type_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.is_prop_type k) (n : Nat)
    (hK : KnotMeets V K n) (hlv : (lvlEquivC V fuelTop).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (hLZ : LZeroSlot V) :
    (isPropC V K n).Meets 0 (Kraken.Labels.label! "is_prop_type") :=
  is_prop_type_meets_code V K (ConLecheX86.F2.Prove.F7.IsPropType.code_eq_text ▸ hk) n hK hlv hLZ

end ConLecheX86.F2.Prove.F7.IsPropType
