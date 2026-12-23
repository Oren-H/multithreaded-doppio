import ConLecheX86.FlushCone.Cap16.PromoteGo
import ConLecheX86.FlushCone.Cap16.PartSrcBelow

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Cap16 (denoteAgree)
open ConLecheX86.Prove.Store (LitResOK)

namespace ConLecheX86.Prove.Cap16.GoTwo

open ConLecheX86.Prove.Cap16
open ConLecheX86.Prove.Cap16.SrcBelow (decodeE_below decodeL_below SrcAgree.ext)

def KeepsBelowTop (st st' : Store) : Prop :=
  ∀ h : Handle, 1 ≤ h → h < st.top → st'.nodes[h]? = st.nodes[h]?

/-- `KeepsBelowTop` composes along a growing store. -/
theorem KeepsBelowTop.trans {st st1 st2 : Store} (h1 : KeepsBelowTop st st1) (x1 : Ext st st1)
    (h2 : KeepsBelowTop st1 st2) : KeepsBelowTop st st2 :=
  fun k hk1 hk2 => (h2 k hk1 (Nat.lt_of_lt_of_le hk2 x1.top)).trans (h1 k hk1 hk2)

/-! ## The six arms -/

variable {src st st1 st2 st3 : Store} {sb h r f a f' a' : Handle}

end ConLecheX86.Prove.Cap16.GoTwo
