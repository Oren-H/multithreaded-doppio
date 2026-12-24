import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.Prove.Kept.PutLemmas

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs NameOK)

namespace ConLecheX86.F2.Prove.Kept.TypePut

def FreshOK (x : FArgs) : Prop :=
  StoreImgOK2 x.st x.img ∧ (x.st.decodeE x.h).isSome ∧ (x.ovl = 0#64 ↔ x.V.ovl = []) ∧
    x.lit.getLsbD 0 = x.st.natRes ∧ (x.lit.getLsbD 1, x.lit.getLsbD 2) = x.st.strRes ∧ (x.V.ovl = [] → NameOK x.st x.V x.img.us) ∧
    x.lo.toNat + 16 ≤ x.lim.toNat

end ConLecheX86.F2.Prove.Kept.TypePut
