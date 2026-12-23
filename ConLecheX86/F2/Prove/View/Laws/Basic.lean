import ConLecheX86.F2.Prove.View.Whole

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept

namespace ConLecheX86.F2.Prove.View

variable [XHost]

/-- **`payload`**: the payload units come with the store's other tables (`storeT2.ok`'s third component). -/
theorem law_payload {st : Store} {img : StoreImg2} {tv : StoreTImg} (h : wT.ok st img tv) :
    PayloadOK2 st img.us := h.2.2

omit [XHost] in
/-- **`env_step`**: a store step keeps the environment's view. -/
theorem law_env_step {fe : EnvV} {st st' : Store} {img img' : StoreImg2} {en : wEnv}
    (h : wEnvOK fe st img en) (hok : StoreImgOK2 st img) (hx : st.Ext st')
    (hs : ConLecheX86.F2.Prove.F7.StoreStep2 st st' img img') : wEnvOK fe st' img' en :=
  ConLecheX86.F2.Prove.F7.EnvOKW.of_step h hok hx hs

omit [XHost] in
/-- **`h_step`**: a store step keeps the H area's meaning (`hOKW_ext`: `WkOK.ext`, `PinsOK.ext`). -/
theorem law_h_step {fe : EnvV} {st st' : Store} {hcells : List (BitVec 32)}
    (h : ConLecheX86.Prove.View.hOKW fe st hcells) (hx : st.Ext st') : ConLecheX86.Prove.View.hOKW fe st' hcells :=
  ConLecheX86.Prove.View.hOKW_ext h hx

end ConLecheX86.F2.Prove.View
