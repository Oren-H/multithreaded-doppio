import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.BinLemmas

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store

open ConLecheX86.F2.Prove.Store.MkApp (Args)

variable [XHost]

omit [XHost] in
/-- An occupied slot of the kind's table names a node whose units 0, 1, 2 lie inside the arena; an empty slot
(handle 0) too, once the arena holds 3 units. -/
theorem bin_slot_facts (bk : Bin) {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img)
    (hlen : 3 ≤ img.us.length) :
    ∀ i, i < (bk.tbl2 img).n → (bk.tbl2 img).slot i + 3 ≤ img.us.length := by
  intro i hi
  by_cases hs : (bk.tbl2 img).slot i = 0
  · rw [hs]; omega
  obtain ⟨v, hv, hk⟩ := bk.tblSound2 hok i hi hs
  obtain ⟨x, y, rfl⟩ := bk.key_isSome ((Bin.keyHome_isSome bk _ _).symm.trans hk)
  obtain ⟨ent, hent, hnode⟩ := node?_eq_some hv
  have h1 := hok.wf2.span _ ent hent
  have h2 := hok.wf2.top_le
  have h4 := hok.arena.len
  have hu : ent.node.units = 3 := by rw [hnode]; exact bk.units x y
  simp only [Handle] at h1
  omega

end ConLecheX86.F2.Prove.Store
