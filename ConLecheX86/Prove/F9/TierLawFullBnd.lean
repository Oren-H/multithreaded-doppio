import ConLecheX86.Prove.F9.ClCheckCapTierLaw
import ConLecheX86.Prove.F9.ClCheckCapLiveRetop

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.Prove.F9.Decl
open ConLecheX86.Prove.F9.IfaceWhole (St RecLiveW)
open ConLecheX86.Prove.Cap (outWords_full)

namespace ConLecheX86.Prove.F9.ClCheckCap

/-! ## 1. The handle bound from the store's invariant alone -/

section
variable {st : ConLecheX86.Model.Store}

/-- **Every handle of a record that decodes lies below the store's capacity**: `decl_below` gives it below the
top, `WF.top_le` carries it to the capacity. -/
theorem decl_lt_cap (hwf : st.WF) {r : DeclH} {D : _} (hd : st.decD r = some D) :
    ∀ x ∈ r.hs, x < st.cap :=
  fun x hx => Nat.lt_of_lt_of_le (decl_below hwf hd x hx) hwf.top_le

end

section
variable {σ : St}

end

section
variable [XHost]

end

end ConLecheX86.Prove.F9.ClCheckCap
