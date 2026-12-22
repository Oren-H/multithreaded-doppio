module

public import ConLecheX86.M1.LinkRestrict
public import ConLecheX86.M2.ResOK

public section

namespace ConLecheX86.Link.Kept

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link

/-- **The arena fact the fold carries for the flush**: the nodes of `st` lie end to end from handle 1 to `PT`
(the promotion zone's top, `S_PROMO_TOP`). -/
@[expose] def _root_.ConLecheX86.Model.Store.TiledTo (st : Store) (PT : Nat) : Prop := st.Tiles 1 PT

/-- A store that grows keeps it (tiling reads only present nodes). -/
theorem TiledTo.of_ext {st st' : Store} {PT : Nat} (hx : Store.Ext st st') (hT : st.TiledTo PT) :
    st'.TiledTo PT :=
  tiles_mono hx.nodes hT

/-- Every model step between two boundaries keeps it (`Kept.Grows` is an `Ext`). -/
theorem TiledTo.of_grows {st st' : Store} {PT : Nat} (hg : Grows st st') (hT : st.TiledTo PT) :
    st'.TiledTo PT :=
  TiledTo.of_ext hg.ext hT

/-- At H2: a packed store is tiled up to its top. -/
theorem TiledTo.of_packed {st : Store} (hp : st.Packed) : st.TiledTo st.top := hp

/-- Under `WF`, no node below `PT` crosses `PT`. -/
theorem TiledTo.no_straddle {st : Store} {PT : Nat} (hwf : st.WF) (hT : st.TiledTo PT) :
    ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → h < PT → h + ent.node.words ≤ PT := by
  intro h ent he hlt
  have h1 := (hwf.span h ent he).1
  have ht := tiles_from_node hwf hT he h1 hlt
  cases ht with
  | refl => exact absurd hlt (Nat.lt_irrefl _)
  | step e₀ h₀ hrest =>
    rw [he] at h₀
    cases h₀
    exact tiles_le hrest

/-- **The cut at `PT`** (top `PT`, any limit `L`) of a store tiled up to `PT` is packed. -/
theorem TiledTo.restrict_packed {st : Store} {PT : Nat} (hwf : st.WF) (hT : st.TiledTo PT) (h1 : 1 ≤ PT)
    (L : Nat) : (st.restrict (fun h => decide (h < PT)) PT L).Packed :=
  restrict_lt_tiles (TiledTo.no_straddle hwf hT) hT h1 (Nat.le_refl PT)

/-- **The retop** of a packed well formed store, to any top `t`: tiled up to the old top. -/
theorem TiledTo.retop {st : Store} (hwf : st.WF) (hp : st.Packed) (t c : Nat) :
    (st.restrict (fun h => decide (h < st.top)) t c).TiledTo st.top :=
  retop_tiles hwf hp t c

/-- **ONE FLUSH**: tiled up to `PT` before; the cut at `PT`; a promotion `R2` that keeps `Packed` from the cut
(its interns, `intern_packed`) and is well formed; the retop to the scratch base `Z`: tiled up to `R2.top`, the
promotion's top, which is the next `PT`. -/
theorem TiledTo.flush {st R2 : Store} {PT : Nat} (hwf : st.WF) (hT : st.TiledTo PT) (h1 : 1 ≤ PT) (L : Nat)
    (hprom : (st.restrict (fun h => decide (h < PT)) PT L).Packed → R2.Packed) (hwf2 : R2.WF) (Z A : Nat) :
    (R2.restrict (fun h => decide (h < R2.top)) Z A).TiledTo R2.top :=
  TiledTo.retop hwf2 (hprom (TiledTo.restrict_packed hwf hT h1 L)) Z A

end ConLecheX86.Link.Kept
