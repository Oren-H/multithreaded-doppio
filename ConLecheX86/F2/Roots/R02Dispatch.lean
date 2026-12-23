import ConLecheX86.F2.Store.Facts2
import ConLecheX86.M1.LinkBase

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2

theorem Prove.F7.Infer.Body.dsp_tag {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Nat}
    {e : NodeE} (hv : st.viewE? h = some e) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD h 0#32)) = BitVec.ofNat 32 (tagOf (.e e)) := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, hn, he⟩ := hn
  have ht := (har.node h ent hn).1.tag
  rw [he] at ht
  have hlt : tagOf (.e e) < 256 := by cases e <;> simp [tagOf]
  exact tagXu ht hlt

end ConLecheX86.F2
