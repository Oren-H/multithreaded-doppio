import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.Prove.View.InitWhole

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept

namespace ConLecheX86.F2.Prove.View

variable [XHost]

/-- **The environment part at the entry, the premise**: the store `bi_init` leaves (the well-known names
decode, no declaration, every name's word 2, units `h + 4` / `h + 5`, its flags in the high half and 0 in the low
half) and the entry's environment image. -/
def EnvOKWEntry : Prop :=
  ∀ (wk : Wk) (st : Store) (img : StoreImg2) (e : ConLecheX86.Prove.Env.EnvImg),
    StoreImgOK2 st img → WkOK st wk → (∀ h, st.declOf h = 0) →
    (∀ h n, st.decodeN h = some n →
      u64At img.us (h + 4) = BitVec.ofNat 64 ((ConLecheX86.Link.flagOf n).toNat * 2 ^ 32)) →
    ConLecheX86.Prove.View.EnvEntryW e →
    ConLecheX86.F2.Prove.F7.EnvOKW (EnvV.ofT EnvT.empty wk) st img e

end ConLecheX86.F2.Prove.View
