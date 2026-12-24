import ConLecheX86.F2.Prove.F1.ApplyLN
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.Prove.F1.ApplyB
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F1.Apply
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Apply

variable [XHost]
variable {V : Tables2} {R : Type}

omit [XHost] in
/-- Two growths of the image are one. -/
theorem grow_trans {a b c : StoreImg2} (h1 : Grow2 a b) (h2 : Grow2 b c) : Grow2 a c :=
  Grow2.trans h1 h2

omit [XHost] in
theorem lt32_of_decodeS {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    (hd : (st.decodeS h).isSome) : h < 2 ^ 32 :=
  let ⟨_, hv⟩ := ConLecheX86.Prove.F1.Apply.live_of_decodeS hd; lt32_of_node hok hv

end ConLecheX86.F2.Prove.F1.Apply
