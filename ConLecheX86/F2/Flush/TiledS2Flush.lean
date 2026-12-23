import ConLecheX86.F2.Store.TiledS2
import ConLecheX86.M1.LinkRestrict
import ConLecheX86.M2.ResOK

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Link

namespace ConLecheX86.Model.Store

/-- A store that keeps the nodes and has no new node at the units the tiling visits keeps it. -/
theorem TilesS2.mono {st st' : Store}
    (hx : ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → st'.nodes[h]? = some ent)
    {a b : Nat} (ht : TilesS2 st a b) (hn : ∀ h : Handle, h < b → st.nodes[h]? = none → st'.nodes[h]? = none) :
    TilesS2 st' a b := by
  revert hn
  induction ht with
  | refl a => intro _; exact .refl a
  | node a b ent he _ ih => intro hn; exact .node a b ent (hx _ _ he) (ih hn)
  | pad a b hodd hnone hrest ih =>
    intro hn
    have hab := hrest.le
    exact .pad a b hodd (hn a (Nat.lt_of_lt_of_le (Nat.lt_succ_self a) hab) hnone) (ih hn)

/-- **Between two flushes**: a store that grows, whose new nodes lie at or above the
old top, keeps the tiling up to any `PT` at or below the old top. -/
theorem TiledS2.of_ext {st st' : Store} {PT : Nat} (hx : Store.Ext st st')
    (hfresh : ∀ (h : Handle) (ent : Entry), st'.nodes[h]? = some ent → st.nodes[h]? = none → st.top ≤ h)
    (hPT : PT ≤ st.top) (hT : TiledS2 st PT) : TiledS2 st' PT :=
  TilesS2.mono hx.nodes hT (fun h hlt hnone => by
    cases h' : st'.nodes[h]? with
    | none => rfl
    | some e => have := hfresh h e h' hnone; simp only [Handle] at *; omega)

/-- From any node inside a tiled range, the rest of the range is tiled. -/
theorem TilesS2.from_node {st : Store} (hwf : st.WF2) {a b : Nat} (ht : TilesS2 st a b) {h : Handle}
    {ent : Entry} (he : st.nodes[h]? = some ent) (hah : a ≤ h) (hhb : h < b) : TilesS2 st h b := by
  revert hah hhb
  induction ht with
  | refl a => intro h1 h2; exact absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl a)
  | node a b e₀ h₀ hrest ih =>
    intro hah hhb
    by_cases hh : h = a
    · subst hh; exact .node h b e₀ h₀ hrest
    · have hlt : a < h := Nat.lt_of_le_of_ne hah (Ne.symm hh)
      have hap := hwf.apart a e₀ h ent h₀ he hlt
      exact ih hap hhb
  | pad a b hodd hnone hrest ih =>
    intro hah hhb
    have hne : h ≠ a := by intro hh; subst hh; rw [hnone] at he; cases he
    exact ih (Nat.lt_of_le_of_ne hah (Ne.symm hne)) hhb

/-- **Under `WF2`, no node below `PT` crosses `PT`**. -/
theorem TiledS2.no_straddle {st : Store} {PT : Nat} (hwf : st.WF2) (hT : TiledS2 st PT) :
    ∀ (h : Handle) (ent : Entry), st.nodes[h]? = some ent → h < PT → h + ent.node.units ≤ PT := by
  intro h ent he hlt
  have h2 := (hwf.span h ent he).1
  have ht := TilesS2.from_node hwf hT he h2 hlt
  cases ht with
  | refl => exact absurd hlt (Nat.lt_irrefl _)
  | node _ _ e₀ h₀ hrest =>
    rw [he] at h₀; cases h₀; exact hrest.le
  | pad _ _ _ hnone _ => rw [he] at hnone; cases hnone

end ConLecheX86.Model.Store
