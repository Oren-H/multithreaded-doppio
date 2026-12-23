import ConLecheX86.F2.Store.StoreTables2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Store

variable [XHost]

theorem storeT2_cells (S : BitVec 64) (i : StoreTImg) :
    storeT2.cells S i = (BvarCells S i.bv ∗ GenCells S i.gen) := rfl

/-- **The hot makers keep the other tables**, second form. -/
theorem storeT2_keep : TablesKeep2 storeT2 where
  app := fun hmk hok _ hgr ⟨hb, hg, hp⟩ =>
    ⟨hb.of_mkApp2 hok.wf hmk, hg.of_intern2_nonGen hok.wf rfl hmk,
      PayloadOK2.of_intern_nonGen hp hok rfl hmk hgr⟩
  lam := fun hmk hok _ hgr ⟨hb, hg, hp⟩ =>
    ⟨hb.of_mkLam2 hok.wf hmk, hg.of_intern2_nonGen hok.wf rfl hmk,
      PayloadOK2.of_intern_nonGen hp hok rfl hmk hgr⟩
  pi := fun hmk hok _ hgr ⟨hb, hg, hp⟩ =>
    ⟨hb.of_mkForallE2 hok.wf hmk, hg.of_intern2_nonGen hok.wf rfl hmk,
      PayloadOK2.of_intern_nonGen hp hok rfl hmk hgr⟩

end ConLecheX86.Prove.Store
