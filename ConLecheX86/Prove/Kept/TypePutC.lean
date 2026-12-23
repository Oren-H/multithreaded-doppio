import ConLecheX86.Prove.Kept.PutView
import ConLecheX86.Prove.Kept.PutLemmas
import ConLecheX86.Prove.Kept.Fresh

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Kept.Fresh (FArgs freshC fCells freshStore FreshWords NameOK)
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.Prove.Kept.TypePut

open ConLecheX86.Prove.Kept

def FreshOK (x : FArgs) : Prop :=
  StoreImgOK x.st x.img ∧ (x.st.decodeE x.h).isSome ∧ (x.ovl = 0#64 ↔ x.V.ovl = []) ∧
    x.lit.getLsbD 0 = x.st.natRes ∧ (x.lit.getLsbD 1, x.lit.getLsbD 2) = x.st.strRes ∧ (x.V.ovl = [] → NameOK x.st x.V x.img.ws) ∧
    x.lo.toNat + 16 ≤ x.lim.toNat

end ConLecheX86.Prove.Kept.TypePut
