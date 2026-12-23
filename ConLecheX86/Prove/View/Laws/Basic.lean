import ConLecheX86.Prove.View.Whole

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept

namespace ConLecheX86.Prove.View

variable [XHost]

/-- **`payload`**: the payload words come with the store's other tables (`storeT.ok`'s third component). -/
theorem law_payload {st : Store} {img : StoreImg} {tv : StoreTImg} (h : wT.ok st img tv) :
    PayloadOK st img.ws := h.2.2

/-- **`env_step`**: a store step keeps the environment's view. -/
theorem law_env_step {fe : EnvV} {st st' : Store} {img img' : StoreImg} {en : wEnv}
    (h : wEnvOK fe st img en) (hok : StoreImgOK st img) (hx : st.Ext st')
    (hs : ConLecheX86.Prove.F7.StoreStep st st' img img') : wEnvOK fe st' img' en :=
  ConLecheX86.Prove.F7.EnvOKW.of_step h hok hx hs

theorem law_h_step {fe : EnvV} {st st' : Store} {hcells : List (BitVec 32)}
    (h : hOKW fe st hcells) (hx : st.Ext st') : hOKW fe st' hcells :=
  hOKW_ext h hx

end ConLecheX86.Prove.View
