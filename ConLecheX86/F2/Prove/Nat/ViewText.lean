import ConLecheX86.F2.Prove.Nat.View
import ConLecheX86.F2.Prove.Nat.ViewCodeText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86 ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Nat.View (limbList_length natOfWords_limbList natOfWords_limbs canonical_limbs bit11_set
  bit11_clr)

namespace ConLecheX86.F2.Prove.Nat.View

variable [XHost]

/-- **`nat_view` meets `viewC`**: for the handle `h` of a live natural literal
`n` of a store whose image is in memory (`StoreImgOK2`, `PayloadOK2`), it returns with `rax = B + 4 i`, `rdx = k`
such that the `k` 64-bit words at units `i, i + 2, ...` are the canonical limbs of `n` (`ViewRes`), the System V
registers kept, the store's cells unchanged. -/
theorem nat_view_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.nat_view k) :
    viewC.Meets 0 (Kraken.Labels.label! "nat_view") :=
  view_meets_code (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Nat.View
