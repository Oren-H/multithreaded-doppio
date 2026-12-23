import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Store.Views2
import ConLecheX86.Prove.F1.ApplyLN
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F1.Apply
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Apply

/-- A live handle of a store in memory lies below `2^32`. -/
theorem lt32_of_node {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : Node}
    (hv : st.node? h = some v) : h < 2 ^ 32 := by
  obtain ⟨ent, hent, -⟩ := node?_eq_some hv
  have h1 : h < st.top := lt_top_of_nodes hok.wf hent
  have h2 := hok.wf.top_le
  have h3 := hok.wf.cap_le
  omega

theorem lt32_of_decodeL {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    (hd : (st.decodeL h).isSome) : h < 2 ^ 32 :=
  let ⟨_, hv⟩ := ConLecheX86.Prove.F1.Apply.live_of_decodeL hd; lt32_of_node hok hv

theorem lt32_of_decodeN {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    (hd : (st.decodeN h).isSome) : h < 2 ^ 32 :=
  let ⟨_, hv⟩ := ConLecheX86.Prove.F1.Apply.live_of_decodeN hd; lt32_of_node hok hv

end ConLecheX86.F2.Prove.F1.Apply
