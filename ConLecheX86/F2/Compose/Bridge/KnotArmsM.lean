import ConLecheX86.Compose.Bridge.KnotArms
import ConLecheX86.F2.Compose.Bridge.KnotArms
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Outer
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.M4a.IfaceWholeFacts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.IfaceWhole
import ConLecheX86.M5.RenumReader
import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.Prove.F9.ClTop
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.TopModelM3
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Core2
import ConLecheX86.F2.Store.Whole2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open_if_ns ConLecheX86.F2.Model
open ConLecheX86.F2.Prove.F9.IfaceWhole (CW St St.rs fvW Outer DG GrowsW)
open_if_ns ConLecheX86.F2.Prove.View
open_if_ns ConLecheX86.F2.Prove.F0.LayoutMap

namespace ConLecheX86.F2.Compose.Bridge.KnotArmsM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.KnotArmsM

section
variable [XHost] {L2 : Lim2} (O : Outer L2)

/-! ## 1. What the lift needs of the arms' view, over the map -/

structure KnotView (M : LMap) : Prop where
  rest : ∀ S B σ g, F2.Prove.F9.IfaceWholeM.RestW O M S B σ g =
    (ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗ O.cells S B σ g.o ∗
      ⌜F2.Prove.F9.IfaceWholeM.PureW O M S B σ g⌝)
  rep : ∀ {S B σ g}, F2.Prove.F9.IfaceWholeM.PureW O M S B σ g →
    ConLecheX86.F2.Prove.View.WholeM.WholeRep M L2 (fvW σ) g.w σ.rs
  acc : ∀ {S B σ g}, F2.Prove.F9.IfaceWholeM.PureW O M S B σ g →
    ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B → ConLecheX86.F2.Prove.View.WholeM.WholeAcc M S B g.w
  fuel : ∀ {S B σ g}, F2.Prove.F9.IfaceWholeM.PureW O M S B σ g →
    g.phi ≤ ConLecheX86.Prove.F7.fuelTop
  hb : ∀ {S B σ g}, F2.Prove.F9.IfaceWholeM.PureW O M S B σ g →
    8192 + 4 * g.w.hs.length ≤ M.endB
  zero : ∀ {S B σ g}, F2.Prove.F9.IfaceWholeM.PureW O M S B σ g →
    ConLecheX86.Prove.Store.TabsZeroOK2 g.w.img g.w.tv.gen
  closed : ∀ {S B σ g}, F2.Prove.F9.IfaceWholeM.PureW O M S B σ g → σ.rs.store.ctx = []
  mkP : ∀ {S B σ g}, ConLecheX86.F2.Prove.View.WholeM.WholeRep M L2 (fvW σ) g.w σ.rs →
    (ConLecheX86.Prove.F9.IfaceWholeM.AccW M.toLMap S B → ConLecheX86.F2.Prove.View.WholeM.WholeAcc M S B g.w) →
    g.phi ≤ ConLecheX86.Prove.F7.fuelTop → 8192 + 4 * g.w.hs.length ≤ M.endB →
    ConLecheX86.Prove.Store.TabsZeroOK2 g.w.img g.w.tv.gen → σ.rs.store.ctx = [] →
    F2.Prove.F9.IfaceWholeM.PureW O M S B σ g

/-! ## 2. The knot's view and the image helpers, over the map -/

/-- The knot's view at the whole view over the map, with the environment boundary. -/
abbrev KV (M : LMap) (WL : WholeLaws L2) : F2.Prove.F7.KView :=
  F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M WL)

/-- The whole image as the knot's image, over the map. -/
def toK (M : LMap) (WL : WholeLaws L2) (w : F2.Prove.View.WholeImg) : F2.Prove.F7.KImg (KV M WL) :=
  ⟨w.img, w.tv, w.env, w.kept, w.hs⟩

/-- The knot's image as the whole image, over the map. -/
def ofK (M : LMap) (WL : WholeLaws L2) (x : F2.Prove.F7.KImg (KV M WL)) : F2.Prove.View.WholeImg :=
  ⟨x.img, x.tv, x.env, x.kept, x.hs⟩

def stepS (σ : St L2) (c : RState) : St L2 := { σ with core := c }

/-- The layout after a knot call, over the map. -/
def lay (M : LMap) (WL : WholeLaws L2) (g : DG O) (x' : F2.Prove.F7.KImg (KV M WL)) (φ' : Nat)
    (o' : O.O) : DG O :=
  ⟨ofK M WL x', g.lim, φ', o'⟩

/-! ## 3. The layout grows and the pure part holds, over the map -/

theorem grows_pure (M : LMap) (WL : WholeLaws L2) (hV : KnotView O M) {S B : BitVec 64} {σ : St L2} {g : DG O}
    {σ1 : RState} {x' : F2.Prove.F7.KImg (KV M WL)} {φ' : Nat} {o' : O.O}
    (hP : F2.Prove.F9.IfaceWholeM.PureW O M S B σ g)
    (hrep' : F2.Prove.F7.KRep (KV M WL) (fvW σ) x' σ1)
    (hgeo : F2.Prove.F7.KGeom (KV M WL) (toK M WL g.w) x') (hext : σ.rs.store.Ext σ1.store)
    (hφ' : φ' ≤ g.phi) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept σ.rs.store σ1.store (toK M WL g.w).img x'.img) (hog : O.grows σ g.o (stepS σ σ1) o') :
    GrowsW O σ g (stepS σ σ1) (lay O M WL g x' φ' o') ∧
      F2.Prove.F9.IfaceWholeM.PureW O M S B (stepS σ σ1) (lay O M WL g x' φ' o') := by
  obtain ⟨hG, htg, hen, hhs, hkg⟩ := hgeo
  have hen' : x'.env = g.w.env := hen
  have hhs' : x'.hs = g.w.hs := hhs
  refine ⟨⟨hext, List.prefix_refl _, rfl, rfl, ?_, ?_, ?_, ?_, htg, hkg, hG.1, hhs', rfl, ?_, hog, hG.2.2,
        F2.Prove.F9.IfaceWhole.fireNewW_of_off_eq O
      (show x'.env.off = g.w.env.off from by rw [hen']), hext_pk⟩, ?_⟩
  · show ConLecheX86.Prove.Env.EnvGeom g.w.env x'.env
    rw [hen']
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · show g.w.env.et ≤ x'.env.et
    simp only [hen', Nat.le_refl]
  · intro j _
    show x'.env.ews.getD j 0#64 = g.w.env.ews.getD j 0#64
    rw [hen']
  · show g.w.env.off <+: x'.env.off
    simp only [hen', List.prefix_refl]
  · show (x'.env.off[g.w.env.off.length]?).getD x'.env.et = g.w.env.et
    rw [hen']
    simp
  · refine hV.mkP hrep' (fun hA' => ?_) (Nat.le_trans hφ' (hV.fuel hP)) ?_ ?_ (hext.ctx.trans (hV.closed hP))
    · obtain ⟨hsa, hta, hea, hka⟩ := hV.acc hP hA'
      refine ⟨ConLecheX86.Prove.Store.StoreAcc2.of_geom hsa hG.1 hG.2.2.1 hG.2.2.2, WL.tGeom_acc htg hta, ?_,
        ConLecheX86.F2.Prove.View.WholeM.keptGeom_accM M hkg hka⟩
      show ConLecheX86.Prove.Env.EnvAcc x'.env
      rw [hen']
      exact hea
    · show 8192 + 4 * x'.hs.length ≤ M.endB
      rw [hhs']
      exact hV.hb hP
    ·
      exact ConLecheX86.Prove.Store.TabsZeroOK2.of_geom (hV.zero hP) hG.2.2.1 htg.2.1 htg.2.2

end

end ConLecheX86.F2.Compose.Bridge.KnotArmsM

/-! Axiom guards: every theorem of this file on the three standard axioms. -/
