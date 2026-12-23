import ConLecheX86.Prove.F11.NestN.NctxForms
import ConLecheX86.Prove.F11.G2.Ctors
import ConLecheX86.Prove.F11.StreamRO

import ConLecheX86.Prove.F11.RfvPolicy

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.NestN

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.G2.Ctors
open ConLecheX86.Prove.F11.Leaf (LiveNm LiveLs)

/-! ## The store facts over a growth -/

/-- **`CtorsLive` survives the store's growth.** -/
theorem ctorsLive_ext {st st' : Store} (hx : st.Ext st') {ctx : NestCtx} {cs : List (CValH × Nat)}
    (h : CtorsLive st ctx cs) : CtorsLive st' ctx cs :=
  ⟨fun c hc => ⟨F7.LiveE.ext hx (h.1 c hc).1, fun k hk => Ctors.LiveNm.ext hx ((h.1 c hc).2 k hk)⟩,
    Leaf.LiveLs.ext hx h.2⟩

/-! ## `round8` of a whole number of records -/

end ConLecheX86.Prove.F11.NestN
