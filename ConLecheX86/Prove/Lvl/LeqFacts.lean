import ConLecheX86.Prove.Lvl.LCall
import ConLecheX86.Prove.F5c.Contracts
import ConLecheX86.Prove.Lvl.LeqModel
import ConLecheX86.Prove.Lvl.Zeroness
import ConLecheX86.M3a.LevelInstLink

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.F7 (StoreStep)

namespace ConLecheX86.Prove.Lvl.LvlC

/-- A level node of the grown store that was a node before is the same level node. -/
theorem IsL.back {st st' : Store} (hx : st.Ext st') {g : Nat} (hg : IsL st' g) {ent : Entry}
    (he : st.nodes[g]? = some ent) : IsL st g := by
  obtain ⟨ent', he', v, hv⟩ := hg.entry
  have e := hx.nodes g ent he
  rw [e] at he'
  cases he'
  refine ⟨v, ?_⟩
  unfold Store.viewL? Store.node?
  rw [he]
  simp only [Option.map_some, hv]

end ConLecheX86.Prove.Lvl.LvlC
